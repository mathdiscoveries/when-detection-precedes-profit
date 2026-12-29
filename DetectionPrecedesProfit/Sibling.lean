/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Irregular
public import DetectionPrecedesProfit.Step
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two walks that end at sibling words

Two words are siblings if they differ in their first sign only. This file estimates, averaged over
the table, the chance that two walks end at sibling words, weighted by the chance that their next
ticks agree. For two walks from the same uniform word the bound is from above, and for two walks from
independent uniform words it is from below. Both bounds are close to `1 / 2` after multiplication by
the number of words.
-/

@[expose] public section

namespace DetectionPrecedesProfit

variable {m : ℕ} {θ : ℝ}

/-! ## Two walks on one table -/

theorem tm_EW_dep (a : Word m → ℝ) (n : ℕ) (ψ : Table m → Str → ℝ) :
    (tableMean fun H : Table m => EW θ H a n (ψ H)) =
      SS (m + n) fun s => a (win m s 0) * tableMean fun H : Table m => wt θ H s 0 n * ψ H s := by
  simp only [EW, SS, tm_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← tm_mul_left]
  exact tm_congr fun H => by ring

theorem tm_mul_EW_dep (G : Table m → ℝ) (a : Word m → ℝ) (n : ℕ) (ψ : Table m → Str → ℝ) :
    (tableMean fun H : Table m => G H * EW θ H a n (ψ H)) =
      SS (m + n) fun s => a (win m s 0) * tableMean fun H : Table m => G H * (wt θ H s 0 n * ψ H s) := by
  simp only [EW, SS, Finset.mul_sum, tm_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← tm_mul_left]
  exact tm_congr fun H => by ring

theorem tm_EW_bound {a : Word m → ℝ} (ha : ∀ w, 0 ≤ a w) (n : ℕ) {ψ : Table m → Str → ℝ}
    {g : Str → ℝ} {C : ℝ} (h : ∀ s, (tableMean fun H : Table m => wt θ H s 0 n * ψ H s) ≤
      C * (g s * tableMean fun H : Table m => wt θ H s 0 n)) :
    (tableMean fun H : Table m => EW θ H a n (ψ H)) ≤ C * tableMean fun H : Table m => EW θ H a n g := by
  rw [tm_EW_dep, tm_EW, ← SS_mul_left]
  refine SS_mono fun s => (mul_le_mul_of_nonneg_left (h s) (ha _)).trans (le_of_eq (by ring))

theorem EW_comm (H : Table m) (a b : Word m → ℝ) (n n' : ℕ) (φ : Str → Str → ℝ) :
    (EW θ H a n fun s => EW θ H b n' fun s' => φ s s') =
      EW θ H b n' fun s' => EW θ H a n fun s => φ s s' := by
  simp only [EW, SS, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem sum_EW_single (H : Table m) (n : ℕ) (f : Str → ℝ) :
    ∑ x, EW θ H (single x) n f = 2 ^ m * EW θ H (unif m) n f := by
  simp only [EW, unif, ← SS_sum, ← SS_mul_left]
  refine SS_congr fun s => ?_
  simp only [single, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, mul_one_div_cancel two_ne_zero, one_pow, one_mul]

/-- The sum over sibling end words, as a sum over pairs of walks. -/
theorem sum_sib_eq (H : Table m) (a b : Word m → ℝ) (t d : ℕ) :
    ∑ w, Matrix.vecMul a (chain θ H ^ t) w * Matrix.vecMul b (chain θ H ^ d) (flip w) *
        sibP θ H w =
      EW θ H a t fun s => EW θ H b d fun s' =>
        ind (win m s' d = flip (win m s t)) * sibP θ H (win m s t) := by
  simp only [EW_mul_right, EW_ind_win]
  rw [EW_last H a t fun w => Matrix.vecMul b (chain θ H ^ d) (flip w) * sibP θ H w]
  exact Finset.sum_congr rfl fun w _ => by ring

/-- Prescribing a whole window leaves the sum over the signs before it. -/
theorem SS_win_eq (i : ℕ) {f : Str → ℝ} (hf : Loc i f) (y : Word m) :
    (SS (i + m) fun s => f s * ind (win m s i = y)) = SS i f := by
  have key : ∀ (φ : ℕ → Sign) (j : ℕ),
      (SS (i + j) fun s => f s * ind (∀ k < j, s (i + k) = φ k)) = SS i f := by
    intro φ j
    induction j with
    | zero => exact SS_congr fun s => by rw [ind_true (by simp), mul_one]
    | succ j ih =>
      rw [← add_assoc, SS_succ, ← ih]
      refine SS_congr fun s => ?_
      simp only [(hf.mono (Nat.le_add_right i j)).update, ← Finset.mul_sum]
      congr 1
      have h1 : ∀ e : Sign, ind (∀ k < j + 1, Function.update s (i + j) e (i + k) = φ k) =
          if e = φ j then ind (∀ k < j, s (i + k) = φ k) else 0 := by
        intro e
        have h2 : (∀ k < j + 1, Function.update s (i + j) e (i + k) = φ k) ↔
            (∀ k < j, s (i + k) = φ k) ∧ e = φ j := by
          rw [Nat.forall_lt_succ_right, Function.update_self]
          refine and_congr_left fun _ => forall_congr' fun k => imp_congr_right fun hk => ?_
          rw [Function.update_of_ne (by omega)]
        rw [h2]
        split_ifs with h
        · simp only [h, and_true]
        · exact ind_false fun h' => h h'.2
      simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← key (fun k => if h : k < m then y ⟨k, h⟩ else 1) m]
  refine SS_congr fun s => congrArg _ (congrArg ind (propext ⟨fun h k hk => ?_, fun h => ?_⟩))
  · rw [dite_eq_left hk, ← h, win]
  · funext k
    have := h k k.isLt
    rwa [dite_eq_left k.isLt] at this

/-! ## Contacts near the end of the two walks -/

section strings

variable {s s' : Str} {t d l h : ℕ} (hm : l + h + 1 = m)
  (hM : win m s' d = flip (win m s t))
include hm hM

omit hm in
theorem sib_tail {k : ℕ} (hk : k + 1 < m) : s' (d + 1 + k) = s (t + 1 + k) := by
  have := congrFun hM ⟨k + 1, hk⟩
  simp only [win, flip, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false] at this
  rwa [show d + 1 + k = d + (k + 1) by omega, show t + 1 + k = t + (k + 1) by omega]

theorem sib_head : s' d ≠ s t := by
  have := congrFun hM ⟨0, by omega⟩
  simp only [win, flip, ite_true, add_zero] at this
  rw [this]
  rcases Int.units_eq_one_or (s t) with h | h <;> rw [h] <;> decide

/-- A late contact of the second walk with the first forces a repeated block in the first. -/
theorem irr_of_contact {i j : ℕ} (hi : i ≤ d) (hd : d ≤ i + h) (hj : j ≤ t)
    (hc : win m s' i = win m s j) : Irr l (m + t) s := by
  have hc := win_eq_iff.1 hc
  have h1 : ∀ k < l, s (j + (d - i) + 1 + k) = s (t + 1 + k) := fun k hk => by
    rw [← sib_tail hM (by omega), show d + 1 + k = i + (d - i + 1 + k) by omega,
      hc _ (by omega)]
    exact congrArg s (by omega)
  rcases lt_trichotomy (j + (d - i)) t with h2 | h2 | h2
  · exact ⟨_, _, by omega, by omega, h1⟩
  · refine absurd ?_ (sib_head hm hM)
    rw [← h2, ← hc _ (by omega)]
    exact congrArg s' (by omega)
  · exact ⟨_, _, by omega, by omega, fun k hk => (h1 k hk).symm⟩

/-- A repeated word in a short second walk forces a repeated block in the first. -/
theorem irr_of_repeat {i j : ℕ} (hij : i < j) (hj : j ≤ d) (hd : d ≤ h)
    (hc : win m s' i = win m s' j) : Irr l (m + t) s := by
  have hc := win_eq_iff.1 hc
  refine ⟨t + 1, t + 1 + (j - i), by omega, by omega, fun k hk => ?_⟩
  rw [← sib_tail hM (by omega), show t + 1 + (j - i) + k = t + 1 + (j - i + k) by omega,
    ← sib_tail hM (by omega), show d + 1 + k = i + (d + 1 + k - i) by omega, hc _ (by omega)]
  exact congrArg s' (by omega)

/-- If the second walk visits the end word of the first late, the first has a repeated block. -/
theorem irr_of_end {i : ℕ} (hi : i < d) (hd : d ≤ i + h) (hc : win m s t = win m s' i) :
    Irr l (m + t) s := by
  have hc := win_eq_iff.1 hc
  refine ⟨t + 1, t + 1 + (d - i), by omega, by omega, fun k hk => ?_⟩
  rw [← sib_tail hM (by omega), show t + 1 + (d - i) + k = t + (d - i + 1 + k) by omega,
    hc _ (by omega)]
  exact congrArg s' (by omega)

omit hm in
theorem sib_symm : win m s t = flip (win m s' d) := by rw [hM, flip_flip]

end strings

/-- The step that takes fresh table entries out of the mean over the table. Each of the last `d - b`
ticks of the second walk gives a factor `1 / 2`. The weight `sibP`, which compares the entries of `w` and
of `flip w` for the end word `w` of the first walk, gives one more factor `1 / 2`. -/
theorem tm_fresh_pair (hm : 0 < m) {s s' : Str} {t d b : ℕ} (hb : b ≤ d)
    (h1 : ∀ i, b ≤ i → i < d → win m s' i ∉ used m s t ∧ ∀ j < i, win m s' j ≠ win m s' i)
    (h2 : win m s t ∉ used m s t) (h3 : win m s t ∉ used m s' d) :
    (tableMean fun H : Table m => wt θ H s 0 t * (wt θ H s' 0 d * sibP θ H (win m s t))) =
      (1 / 2) ^ (d - b + 1) * tableMean fun H : Table m => wt θ H s 0 t * wt θ H s' 0 b := by
  classical
  set w := win m s t with hw
  have e1 : ∀ H : Table m, wt θ H s 0 t * (wt θ H s' 0 d * sibP θ H w) =
      (1 / 2) * (wt θ H s 0 t * wt θ H s' 0 d) + (θ ^ 2 / 2) *
        ((wt θ H s 0 t * wt θ H s' 0 d) * signVal (H (flip w)) * signVal (H w)) := fun H => by
    rw [sibP, signVal_mul]; ring
  have dA := DependsOn.fmul (wt_dependsOn_used (m := m) θ s t) (wt_dependsOn_used θ s' d)
  have e2 : (tableMean fun H : Table m =>
      (wt θ H s 0 t * wt θ H s' 0 d) * signVal (H (flip w)) * signVal (H w)) = 0 := by
    rw [tm_mul_entry (DependsOn.fmul dA (dependsOn_entry (flip w) signVal)) (w := w) _ signVal,
      signVal_one, signVal_neg_one]
    · ring
    · rintro ((h | h) | h)
      · exact h2 (Finset.mem_coe.1 h)
      · exact h3 (Finset.mem_coe.1 h)
      · exact flip_ne hm w h.symm
  rw [tm_congr e1, tm_add, tm_mul_left, tm_mul_left, e2, mul_zero, add_zero]
  simp only [wt_split θ _ s' (Nat.zero_le b) hb, ← mul_assoc]
  rw [tm_mul_wt θ s' hb (DependsOn.fmul (wt_dependsOn_used θ s t) (wt_dependsOn_used θ s' b)),
    pow_succ]
  · ring
  · rintro i hi hi' (h | h)
    · exact (h1 i hi hi').1 (Finset.mem_coe.1 h)
    · obtain ⟨j, hj, h⟩ := mem_used.1 (Finset.mem_coe.1 h)
      exact (h1 i hi hi').2 j (by omega) h
  · exact fun i i' _ hii' hi' => (h1 i' (by omega) hi').2 i hii'

/-! ## The bound from above -/

theorem tm_sib_match_le (h0 : 0 < θ) (h1 : θ < 1) {R t : ℕ} (hR : qq θ ^ R ≤ 1 / 2)
    (ht : 2 * R * m ≤ t) (x : Word m) (P : Str → Prop) :
    (tableMean fun H : Table m => EW θ H (single x) t fun s => EW θ H (single x) t fun s' =>
        ind (P s) * ind (win m s' t = flip (win m s t))) ≤
      cFix R m t (t + 1) * (1 / 2) ^ m *
        tableMean fun H : Table m => EW θ H (single x) t fun s => ind (P s) := by
  classical
  refine tm_EW_bound (single_nonneg x) t fun s => ?_
  have h := tm_fix_le h0 h1 hR ht x (F := insert (flip (win m s t)) (used m s t)) (M := t + 1)
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (card_used s t) 1))
    (DependsOn.mono' (wt_dependsOn_used θ s t) (by simp)) fun H => wt_nonneg h0 h1 H s 0 t
  have h' : (tableMean fun H : Table m => wt θ H s 0 t *
      EW θ H (single x) t fun s' => ind (win m s' t = flip (win m s t))) ≤ _ :=
    (tm_mono fun H => mul_le_mul_of_nonneg_left (EW_mono H _ h0 h1 (single_nonneg x) fun s' =>
      ind_win_le_ct _ _ (Finset.mem_insert_self _ (used m s t)) s' t)
      (wt_nonneg h0 h1 H s 0 t)).trans h
  calc _ = ind (P s) * tableMean fun H : Table m => wt θ H s 0 t *
      EW θ H (single x) t fun s' => ind (win m s' t = flip (win m s t)) := by
        rw [← tm_mul_left]
        exact tm_congr fun H => by rw [EW_mul_left]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h' (ind_nonneg _)).trans (le_of_eq (by ring))

theorem cFix_mono {R m t t' M : ℕ} (h : t ≤ t') : cFix R m t M ≤ cFix R m t' M := by
  have h : (t : ℝ) ≤ t' := by exact_mod_cast h
  unfold cFix
  gcongr

/-- **Sibling words, from above.** Two walks from the same word, with all start words summed. -/
theorem tm_sib_upper (h0 : 0 < θ) (h1 : θ < 1) {R t l h : ℕ} (hR : qq θ ^ R ≤ 1 / 2)
    (ht : 2 * R * m + m ≤ t) (hm : l + h + 1 = m) (hl : 1 ≤ l) :
    (tableMean fun H : Table m => ∑ x, ∑ w, (chain θ H ^ t) x w * (chain θ H ^ t) x (flip w) *
        sibP θ H w) ≤
      1 / 2 + cFix R m t (t + 1) * (2 * irrB m l t + m * qq θ ^ h) := by
  classical
  have hq := (qq_pos h0).le
  have hq1 := (qq_lt_one h1).le
  have hc0 := cFix_nonneg R m t (t + 1)
  let FA : Str → Finset (Word m) := fun s => used m s (t + 1)
  let MM : Str → Str → Prop := fun s s' => win m s' t = flip (win m s t)
  let NN : Str → Str → Prop := fun s s' => MM s s' ∧ ¬Irr l (m + t) s ∧ ¬Irr l (m + t) s' ∧
    ∀ i ∈ Finset.Ico (t - m) t, ¬Ct (FA s) s' i
  -- the four cases
  have hpt : ∀ (H : Table m) (s s' : Str), ind (MM s s') * sibP θ H (win m s t) ≤
      ind (Irr l (m + t) s) * ind (MM s s') + ind (Irr l (m + t) s') * ind (MM s s') +
      ∑ i ∈ Finset.Ico (t - m) (t - h), ind (Ct (FA s) s' i) * ind (MM s s') +
      ind (NN s s') * sibP θ H (win m s t) := by
    intro H s s'
    have hs0 := sibP_nonneg h0 h1 H (win m s t)
    have hs1 := sibP_le_one h0 h1 H (win m s t)
    have hsum : 0 ≤ ∑ i ∈ Finset.Ico (t - m) (t - h), ind (Ct (FA s) s' i) * ind (MM s s') :=
      Finset.sum_nonneg fun i _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)
    by_cases hM : MM s s'
    swap
    · simp only [ind_false hM, zero_mul, mul_zero, zero_add, Finset.sum_const_zero]
      exact mul_nonneg (ind_nonneg _) hs0
    have hN0 : 0 ≤ ind (NN s s') * sibP θ H (win m s t) := mul_nonneg (ind_nonneg _) hs0
    have hi1 := ind_nonneg (Irr l (m + t) s)
    have hi2 := ind_nonneg (Irr l (m + t) s')
    simp only [ind_true hM, mul_one, one_mul] at hsum ⊢
    by_cases hA : Irr l (m + t) s
    · rw [ind_true hA]; linarith
    by_cases hB : Irr l (m + t) s'
    · rw [ind_true hB]; linarith
    by_cases hC : ∀ i ∈ Finset.Ico (t - m) t, ¬Ct (FA s) s' i
    · rw [ind_true (show NN s s' from ⟨hM, hA, hB, hC⟩)]; linarith
    · simp only [not_forall, not_not] at hC
      obtain ⟨i, hi, hC⟩ := hC
      have hi' := Finset.mem_Ico.1 hi
      have hlt : i < t - h := by
        by_contra hlt
        rcases hC with hC | ⟨j, hj, hC⟩
        · obtain ⟨j, hj, hC⟩ := mem_used.1 hC
          exact hA (irr_of_contact hm hM (by omega) (by omega) (by omega) hC.symm)
        · exact hB (Irr.of_win (by omega) hj (by omega) hC.symm)
      have := Finset.single_le_sum (f := fun i => ind (Ct (FA s) s' i))
        (fun i _ => ind_nonneg _) (Finset.mem_Ico.2 ⟨hi'.1, hlt⟩)
      simp only [ind_true hC] at this
      linarith
  -- the third case
  have hT3 : ∀ x, ∀ i ∈ Finset.Ico (t - m) (t - h), (tableMean fun H : Table m =>
      EW θ H (single x) t fun s => EW θ H (single x) t fun s' =>
        ind (Ct (FA s) s' i) * ind (MM s s')) ≤
      qq θ ^ h * cFix R m t (t + 1) * (1 / 2) ^ m *
        tableMean fun H : Table m => EW θ H (single x) t fun _ => 1 := by
    intro x i hi
    have hi := Finset.mem_Ico.1 hi
    refine tm_EW_bound (single_nonneg x) t fun s => ?_
    have h' := tm_fix_le h0 h1 hR (t := i) (by omega) x (F := FA s) (M := t + 1)
      (card_used s (t + 1)) (DependsOn.mono' (wt_dependsOn_used θ s t) (by
        intro w hw
        obtain ⟨j, hj, hw⟩ := mem_used.1 (Finset.mem_coe.1 hw)
        exact Finset.mem_coe.2 (mem_used.2 ⟨j, by omega, hw⟩)))
      fun H => wt_nonneg h0 h1 H s 0 t
    have hTn := tm_nonneg fun H : Table m => wt_nonneg h0 h1 H s 0 t
    rw [one_mul]
    calc _ ≤ tableMean fun H : Table m => qq θ ^ h * (wt θ H s 0 t *
          EW θ H (single x) i fun s' => ind (Ct (FA s) s' i)) := by
          refine tm_mono fun H => ?_
          have h2 := EW_prescribed_le h0 h1 H (single_nonneg x) (b := i) (t := t) (by omega)
            (by omega) (g := fun s' => ind (Ct (FA s) s' i)) (loc_ct _ (by omega)).ind
            (fun s' => ind_nonneg _) (flip (win m s t))
          have h3 : 0 ≤ EW θ H (single x) i fun s' => ind (Ct (FA s) s' i) :=
            EW_nonneg H _ h0 h1 (single_nonneg x) fun s' => ind_nonneg _
          have h4 : qq θ ^ (t - i) ≤ qq θ ^ h := pow_le_pow_of_le_one hq hq1 (by omega)
          have := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right h4 h3))
            (wt_nonneg h0 h1 H s 0 t)
          exact this.trans (le_of_eq (by ring))
      _ ≤ qq θ ^ h * (cFix R m i (t + 1) * (1 / 2) ^ m *
            tableMean fun H : Table m => wt θ H s 0 t) := by
          rw [tm_mul_left]
          exact mul_le_mul_of_nonneg_left h' (by positivity)
      _ ≤ qq θ ^ h * (cFix R m t (t + 1) * (1 / 2) ^ m *
            tableMean fun H : Table m => wt θ H s 0 t) := by
          have := cFix_mono (R := R) (m := m) (M := t + 1) (show i ≤ t by omega)
          gcongr
      _ = _ := by ring
  -- the fourth case
  have hT4 : ∀ x, (tableMean fun H : Table m => EW θ H (single x) t fun s =>
      EW θ H (single x) t fun s' => ind (NN s s') * sibP θ H (win m s t)) ≤
      (1 / 2) ^ (m + 1) * tableMean fun H : Table m => EW θ H (single x) t fun _ => 1 := by
    intro x
    refine tm_EW_bound (single_nonneg x) t fun s => ?_
    have hfr : ∀ s', NN s s' → (tableMean fun H : Table m =>
        wt θ H s 0 t * (wt θ H s' 0 t * sibP θ H (win m s t))) =
        (1 / 2) ^ (m + 1) * tableMean fun H : Table m => wt θ H s 0 t * wt θ H s' 0 (t - m) := by
      rintro s' ⟨hM, hA, hB, hC⟩
      have h := tm_fresh_pair (m := m) (θ := θ) (by omega) (s := s) (s' := s') (t := t) (d := t)
        (Nat.sub_le t m) (fun i hi hi' => ?_) (fun h => ?_) (fun h => ?_)
      · rwa [show t - (t - m) = m by omega] at h
      · have hC := hC i (Finset.mem_Ico.2 ⟨hi, hi'⟩)
        refine ⟨fun h => hC (Or.inl ?_), fun j hj h => hC (Or.inr ⟨j, hj, h.symm⟩)⟩
        obtain ⟨j, hj, h⟩ := mem_used.1 h
        exact mem_used.2 ⟨j, by omega, h⟩
      · obtain ⟨j, hj, h⟩ := mem_used.1 h
        exact hA (Irr.of_win (by omega) hj (by omega) h)
      · obtain ⟨j, hj, h⟩ := mem_used.1 h
        exact hB (irr_of_contact hm (sib_symm hM) le_rfl (by omega) hj.le h.symm)
    calc (tableMean fun H : Table m => wt θ H s 0 t *
          EW θ H (single x) t fun s' => ind (NN s s') * sibP θ H (win m s t))
        = SS (t + m) fun s' => single x (win m s' 0) * (ind (NN s s') * tableMean fun H : Table m =>
            wt θ H s 0 t * (wt θ H s' 0 t * sibP θ H (win m s t))) := by
          rw [tm_mul_EW_dep, add_comm m t]
          refine SS_congr fun s' => congrArg _ ?_
          rw [← tm_mul_left]
          exact tm_congr fun H => by ring
      _ ≤ SS (t + m) fun s' => (single x (win m s' 0) * ((1 / 2) ^ (m + 1) *
            tableMean fun H : Table m => wt θ H s 0 t * wt θ H s' 0 (t - m))) *
              ind (win m s' t = flip (win m s t)) := by
          refine SS_mono fun s' => ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (single_nonneg x _)
          have h5 : 0 ≤ tableMean fun H : Table m => wt θ H s 0 t * wt θ H s' 0 (t - m) :=
            tm_nonneg fun H => mul_nonneg (wt_nonneg h0 h1 H _ _ _) (wt_nonneg h0 h1 H _ _ _)
          by_cases hN : NN s s'
          · rw [ind_true hN, one_mul, hfr s' hN, ind_true hN.1, mul_one]
          · rw [ind_false hN, zero_mul]
            exact mul_nonneg (by positivity) (ind_nonneg _)
      _ = SS t fun s' => single x (win m s' 0) * ((1 / 2) ^ (m + 1) *
            tableMean fun H : Table m => wt θ H s 0 t * wt θ H s' 0 (t - m)) := by
          refine SS_win_eq t (((loc_win (by omega)).comp _).mul (Loc.comp (g := fun r => _ * r) ?_)) _
          intro s₁ s₂ hs
          exact tm_congr fun H => congrArg (wt θ H s 0 t * ·)
            (wt_loc θ H 0 (t - m) s₁ s₂ fun j hj => hs j (by omega))
      _ = (1 / 2) ^ (m + 1) * tableMean fun H : Table m => wt θ H s 0 t *
            EW θ H (single x) (t - m) fun _ => 1 := by
          rw [tm_mul_EW_dep, show m + (t - m) = t by omega, ← SS_mul_left]
          refine SS_congr fun s' => ?_
          simp only [mul_one]
          ring
      _ = _ := by simp only [EW_one, sum_single, mul_one, one_mul]
  -- the sum over the start word
  have hone : ∀ x : Word m, (tableMean fun H : Table m => EW θ H (single x) t fun _ => 1) = 1 :=
    fun x => by simp only [EW_one, sum_single, tm_const]
  have hq' : (0 : ℝ) ≤ qq θ ^ h := pow_nonneg hq h
  have hx : ∀ x, (tableMean fun H : Table m => ∑ w, (chain θ H ^ t) x w *
      (chain θ H ^ t) x (flip w) * sibP θ H w) ≤
      cFix R m t (t + 1) * (1 / 2) ^ m * (2 * tableMean fun H : Table m =>
        EW θ H (single x) t fun s => ind (Irr l (m + t) s)) +
      (m * (qq θ ^ h * cFix R m t (t + 1) * (1 / 2) ^ m) + (1 / 2) ^ (m + 1)) := by
    intro x
    have hP := tm_sib_match_le h0 h1 hR (by omega : 2 * R * m ≤ t) x (Irr l (m + t))
    have hP' : (tableMean fun H : Table m => EW θ H (single x) t fun s =>
        EW θ H (single x) t fun s' => ind (Irr l (m + t) s') * ind (MM s s')) ≤
        cFix R m t (t + 1) * (1 / 2) ^ m *
          tableMean fun H : Table m => EW θ H (single x) t fun s => ind (Irr l (m + t) s) := by
      refine le_trans (le_of_eq (tm_congr fun H => ?_)) hP
      rw [EW_comm]
      refine EW_congr H _ fun s => EW_congr H _ fun s' => ?_
      exact congrArg (fun P => ind (Irr l (m + t) s) * ind P)
        (propext ⟨fun hM => sib_symm hM, fun hM => sib_symm hM⟩)
    have hS : (∑ i ∈ Finset.Ico (t - m) (t - h), tableMean fun H : Table m =>
        EW θ H (single x) t fun s => EW θ H (single x) t fun s' =>
          ind (Ct (FA s) s' i) * ind (MM s s')) ≤
        m * (qq θ ^ h * cFix R m t (t + 1) * (1 / 2) ^ m) := by
      refine (Finset.sum_le_sum (hT3 x)).trans ?_
      rw [Finset.sum_const, Nat.card_Ico, hone, mul_one, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (by omega : t - h - (t - m) ≤ m)
    have h4 := hT4 x
    rw [hone, mul_one] at h4
    calc _ ≤ tableMean fun H : Table m =>
          (EW θ H (single x) t fun s => EW θ H (single x) t fun s' =>
            ind (Irr l (m + t) s) * ind (MM s s')) +
          (EW θ H (single x) t fun s => EW θ H (single x) t fun s' =>
            ind (Irr l (m + t) s') * ind (MM s s')) +
          (∑ i ∈ Finset.Ico (t - m) (t - h), EW θ H (single x) t fun s =>
            EW θ H (single x) t fun s' => ind (Ct (FA s) s' i) * ind (MM s s')) +
          EW θ H (single x) t fun s => EW θ H (single x) t fun s' =>
            ind (NN s s') * sibP θ H (win m s t) := by
          refine tm_mono fun H => ?_
          have e := sum_sib_eq (θ := θ) H (single x) (single x) t t
          simp only [vecMul_single] at e
          rw [e]
          simp only [← EW_add, ← EW_sum]
          exact EW_mono H _ h0 h1 (single_nonneg x) fun s =>
            EW_mono H _ h0 h1 (single_nonneg x) fun s' => hpt H s s'
      _ ≤ _ := by
          rw [tm_add, tm_add, tm_add, tm_sum]
          linarith
  rw [tm_sum]
  refine (Finset.sum_le_sum fun x _ => hx x).trans ?_
  have hirr := tm_irr_le (m := m) h0 h1 (n := t) hl
  have hsum : ∑ x, (tableMean fun H : Table m => EW θ H (single x) t fun s =>
      ind (Irr l (m + t) s)) ≤ 2 ^ m * irrB m l t := by
    rw [← tm_sum, tm_congr fun H => sum_EW_single H t _, tm_mul_left]
    exact mul_le_mul_of_nonneg_left hirr (by positivity)
  have hhalf : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by
    rw [← mul_pow, mul_one_div_cancel two_ne_zero, one_pow]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, card_strings, nsmul_eq_mul]
  push_cast
  calc _ ≤ cFix R m t (t + 1) * (1 / 2) ^ m * (2 * (2 ^ m * irrB m l t)) +
        2 ^ m * (m * (qq θ ^ h * cFix R m t (t + 1) * (1 / 2) ^ m) + (1 / 2) ^ (m + 1)) := by
        gcongr
    _ = (2 ^ m * (1 / 2) ^ m) * (1 / 2 + cFix R m t (t + 1) * (2 * irrB m l t + m * qq θ ^ h)) := by
        rw [pow_succ]; ring
    _ = _ := by rw [hhalf, one_mul]

/-! ## The bound from below -/

/-- **Sibling words, from below.** A walk from a uniform word and a short walk from an independent
uniform word. -/
theorem tm_sib_lower (h0 : 0 < θ) (h1 : θ < 1) {t d l h : ℕ} (hm : l + h + 1 = m) (hl : 1 ≤ l)
    (hd : d ≤ h) :
    1 / 2 * (1 - irrB m l t) ≤ tableMean fun H : Table m =>
      2 ^ m * ∑ w, wordLaw θ H t w * wordLaw θ H d (flip w) * sibP θ H w := by
  classical
  have hhalf : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by
    rw [← mul_pow, mul_one_div_cancel two_ne_zero, one_pow]
  have key : (1 / 2) ^ (m + 1) * (tableMean fun H : Table m => EW θ H (unif m) t fun s =>
      1 - ind (Irr l (m + t) s)) ≤ tableMean fun H : Table m => EW θ H (unif m) t fun s =>
        EW θ H (unif m) d fun s' => ind (win m s' d = flip (win m s t)) * sibP θ H (win m s t) := by
    rw [tm_EW, tm_EW_dep, ← SS_mul_left]
    refine SS_mono fun s => ?_
    have hE : 0 ≤ tableMean fun H : Table m => wt θ H s 0 t * EW θ H (unif m) d fun s' =>
        ind (win m s' d = flip (win m s t)) * sibP θ H (win m s t) :=
      tm_nonneg fun H => mul_nonneg (wt_nonneg h0 h1 H _ _ _) (EW_nonneg H _ h0 h1 unif_nonneg
        fun s' => mul_nonneg (ind_nonneg _) (sibP_nonneg h0 h1 H _))
    by_cases hA : Irr l (m + t) s
    · rw [ind_true hA, sub_self, mul_zero, zero_mul, mul_zero]
      exact mul_nonneg (unif_nonneg _) hE
    rw [ind_false hA, sub_zero, mul_one, mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (unif_nonneg _)
    rw [tm_mul_EW_dep]
    have hfr : ∀ s', win m s' d = flip (win m s t) → (tableMean fun H : Table m =>
        wt θ H s 0 t * (wt θ H s' 0 d * sibP θ H (win m s t))) =
        (1 / 2) ^ (d + 1) * tableMean fun H : Table m => wt θ H s 0 t := by
      intro s' hM
      have h := tm_fresh_pair (m := m) (θ := θ) (by omega) (s := s) (s' := s') (t := t) (d := d) (b := 0)
        (Nat.zero_le d) (fun i hi hi' => ⟨fun h => ?_, fun j hj h => ?_⟩) (fun h => ?_)
        (fun h => ?_)
      · simpa only [wt, Finset.Ico_self, Finset.prod_empty, mul_one, Nat.sub_zero] using h
      · obtain ⟨j, hj, h⟩ := mem_used.1 h
        exact hA (irr_of_contact hm hM hi'.le (by omega) hj.le h.symm)
      · exact hA (irr_of_repeat hm hM hj hi'.le hd h)
      · obtain ⟨j, hj, h⟩ := mem_used.1 h
        exact hA (Irr.of_win (by omega) hj (by omega) h)
      · obtain ⟨j, hj, h⟩ := mem_used.1 h
        exact hA (irr_of_end hm hM hj (by omega) h.symm)
    calc (1 / 2) ^ (m + 1) * (tableMean fun H : Table m => wt θ H s 0 t)
        = (1 / 2) ^ m * ((1 / 2) ^ (d + 1) * tableMean fun H : Table m => wt θ H s 0 t) *
            SS d fun _ => 1 := by
          rw [SS_const, mul_one, pow_succ, pow_succ]
          have : (1 / 2 : ℝ) ^ d * 2 ^ d = 1 := by
            rw [← mul_pow, one_div_mul_cancel two_ne_zero, one_pow]
          linear_combination (-(1 / 2) ^ m * (1 / 2) * tableMean fun H : Table m => wt θ H s 0 t) *
            this
      _ = SS (m + d) fun s' => (1 / 2) ^ m * ((1 / 2) ^ (d + 1) *
            tableMean fun H : Table m => wt θ H s 0 t) * ind (win m s' d = flip (win m s t)) := by
          rw [← SS_mul_left, ← SS_win_eq d (Loc.const _ _) (flip (win m s t)), add_comm d m]
          simp only [mul_one]
      _ = _ := by
          refine SS_congr fun s' => ?_
          rw [unif, mul_assoc]
          congr 1
          by_cases hM : win m s' d = flip (win m s t)
          · simp only [ind_true hM, one_mul, mul_one]
            exact (hfr s' hM).symm
          · simp only [ind_false hM, zero_mul, mul_zero, tm_const]
  have hirr := tm_irr_le (m := m) h0 h1 (n := t) hl
  have e1 : (tableMean fun H : Table m => EW θ H (unif m) t fun s => 1 - ind (Irr l (m + t) s)) =
      1 - tableMean fun H : Table m => EW θ H (unif m) t fun s => ind (Irr l (m + t) s) := by
    simp only [EW_sub, EW_one, sum_unif, tm_sub, tm_const]
  rw [e1] at key
  have e2 : (tableMean fun H : Table m =>
      2 ^ m * ∑ w, wordLaw θ H t w * wordLaw θ H d (flip w) * sibP θ H w) =
      2 ^ m * tableMean fun H : Table m => EW θ H (unif m) t fun s =>
        EW θ H (unif m) d fun s' => ind (win m s' d = flip (win m s t)) * sibP θ H (win m s t) := by
    rw [← tm_mul_left]
    exact tm_congr fun H => congrArg (2 ^ m * ·) (sum_sib_eq H (unif m) (unif m) t d)
  rw [e2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left key (by positivity))
  rw [pow_succ, ← mul_assoc, ← mul_assoc, hhalf]
  linarith

end DetectionPrecedesProfit
