/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Walk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contacts of a walk

A walk has a contact at time `i` with respect to a set `F` of words if its word at time `i` is in
`F` or is one of its earlier words. This file bounds the probability of a contact, averaged over the
table, when the entries in `F` are already used. `G` stands for a weight that uses only entries in
`F`, such as the weight of the walks that were exposed before.
-/

@[expose] public section

namespace DetectionPrecedesProfit

variable {m : ℕ}

/-! ## Indicators -/

open Classical in
/-- The indicator of a proposition. -/
noncomputable def ind (P : Prop) : ℝ := if P then 1 else 0

theorem ind_true {P : Prop} (h : P) : ind P = 1 := ite_eq_left h

theorem ind_false {P : Prop} (h : ¬P) : ind P = 0 := ite_eq_right h

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by
  by_cases h : P
  · rw [ind_true h]; exact zero_le_one
  · rw [ind_false h]

theorem ind_le_one (P : Prop) : ind P ≤ 1 := by
  by_cases h : P
  · rw [ind_true h]
  · rw [ind_false h]; exact zero_le_one

theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases hP : P
  · rw [ind_true hP, ind_true (h hP)]
  · rw [ind_false hP]; exact ind_nonneg Q

theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [ind, hP, hQ]

theorem ind_or_le (P Q : Prop) : ind (P ∨ Q) ≤ ind P + ind Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [ind, hP, hQ]

theorem ind_not (P : Prop) : ind (¬P) = 1 - ind P := by
  by_cases hP : P <;> simp [ind, hP]

theorem ind_exists_le {ι : Type*} (I : Finset ι) (P : ι → Prop) :
    ind (∃ i ∈ I, P i) ≤ ∑ i ∈ I, ind (P i) := by
  by_cases h : ∃ i ∈ I, P i
  · obtain ⟨i, hi, hP⟩ := h
    rw [ind_true ⟨i, hi, hP⟩, ← ind_true hP]
    exact Finset.single_le_sum (fun j _ => ind_nonneg (P j)) hi
  · rw [ind_false h]
    exact Finset.sum_nonneg fun j _ => ind_nonneg _

theorem Loc.ind {L : ℕ} {P : Str → Prop} (h : Loc L P) :
    Loc L fun s => DetectionPrecedesProfit.ind (P s) := h.comp _

/-! ## Contacts -/

/-- The word at time `i` is in `F` or is an earlier word. -/
def Ct (F : Finset (Word m)) (s : Str) (i : ℕ) : Prop :=
  win m s i ∈ F ∨ ∃ j < i, win m s i = win m s j

theorem loc_ct (F : Finset (Word m)) {i L : ℕ} (h : i + m ≤ L) : Loc L fun s => Ct F s i := by
  refine Loc.comp₂ (g := Or) ((loc_win h).comp (· ∈ F)) (Loc.exists fun j => ?_)
  by_cases hj : j < i
  · exact Loc.comp₂ (Loc.const L (j < i))
      ((loc_win (m := m) h).comp₂ (loc_win (m := m) (i := j) (by omega)) (· = ·)) And
  · exact fun s s' _ => propext ⟨fun h => absurd h.1 hj, fun h => absurd h.1 hj⟩

/-- A contact at time `i` prescribes `m` signs in at most `|F| + i` ways. -/
theorem SS_contact {c : ℝ} (hc : 0 ≤ c) (i : ℕ) (f : Str → ℝ) (hf : Loc i f) (hf0 : ∀ s, 0 ≤ f s)
    (w : ℕ → Str → ℝ) (hw : ∀ j, Loc (i + j + 1) (w j)) (hw0 : ∀ j s, 0 ≤ w j s)
    (hwc : ∀ j s, w j s ≤ c) (F : Finset (Word m)) :
    (SS (i + m) fun s => f s * (ind (Ct F s i) * ∏ j ∈ Finset.range m, w j s)) ≤
      (F.card + i) * c ^ m * SS i f := by
  have key : ∀ φ : ℕ → Str → Sign, (∀ j, Loc (i + j) (φ j)) →
      (SS (i + m) fun s => f s * ∏ j ∈ Finset.range m, if s (i + j) = φ j s then w j s else 0) ≤
        c ^ m * SS i f := fun φ hφ => SS_prescribed hc i f hf hf0 φ hφ w hw hw0 hwc m
  let φ₁ : Word m → ℕ → Str → Sign := fun v j _ => if h : j < m then v ⟨j, h⟩ else 1
  let φ₂ : ℕ → ℕ → Str → Sign := fun j' j s => if j' < i then s (j' + j) else 1
  have h₂ : ∀ j' j, Loc (i + j) (φ₂ j' j) := fun j' j => by
    by_cases h : j' < i
    · simp only [φ₂, h, ite_true]
      exact loc_sign (by omega)
    · simp only [φ₂, h, ite_false]
      exact Loc.const _ _
  have hprod : ∀ (s : Str) (φ : ℕ → Str → Sign), (∀ j < m, s (i + j) = φ j s) →
      ∏ j ∈ Finset.range m, w j s =
        ∏ j ∈ Finset.range m, if s (i + j) = φ j s then w j s else 0 := fun s φ h =>
    Finset.prod_congr rfl fun j hj => (ite_eq_left (h j (Finset.mem_range.1 hj))).symm
  have hn : ∀ (s : Str) (φ : ℕ → Str → Sign),
      0 ≤ ∏ j ∈ Finset.range m, if s (i + j) = φ j s then w j s else 0 := fun s φ =>
    Finset.prod_nonneg fun j _ => by split_ifs; exacts [hw0 j s, le_rfl]
  calc (SS (i + m) fun s => f s * (ind (Ct F s i) * ∏ j ∈ Finset.range m, w j s))
      ≤ SS (i + m) fun s => (∑ v ∈ F, f s * ∏ j ∈ Finset.range m,
            if s (i + j) = φ₁ v j s then w j s else 0) +
          ∑ j' ∈ Finset.range i, f s * ∏ j ∈ Finset.range m,
            if s (i + j) = φ₂ j' j s then w j s else 0 := by
        refine SS_mono fun s => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hf0 s)
        have a1 := Finset.sum_nonneg fun (v : Word m) (_ : v ∈ F) => hn s (φ₁ v)
        have a2 := Finset.sum_nonneg fun (j' : ℕ) (_ : j' ∈ Finset.range i) => hn s (φ₂ j')
        by_cases h : Ct F s i
        · rw [ind_true h, one_mul]
          rcases h with h | ⟨j', hj', h⟩
          · refine le_trans (le_of_eq ?_) (le_add_of_le_of_nonneg
              (Finset.single_le_sum (fun v _ => hn s (φ₁ v)) h) a2)
            refine hprod s _ fun j hj => ?_
            simp only [φ₁, hj, dite_true]
            rfl
          · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_of_le a1
              (Finset.single_le_sum (fun j' _ => hn s (φ₂ j')) (Finset.mem_range.2 hj')))
            refine hprod s _ fun j hj => ?_
            simp only [φ₂, hj', ite_true]
            exact congrFun h ⟨j, hj⟩
        · rw [ind_false h, zero_mul]
          exact add_nonneg a1 a2
    _ ≤ ∑ v ∈ F, c ^ m * SS i f + ∑ j' ∈ Finset.range i, c ^ m * SS i f := by
        rw [SS_add, SS_sum, SS_sum]
        exact add_le_add (Finset.sum_le_sum fun v _ => key _ fun j => Loc.const _ _)
          (Finset.sum_le_sum fun j' _ => key _ (h₂ j'))
    _ = (F.card + i) * c ^ m * SS i f := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
        ring

section quenched

variable {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (H : Table m) {a : Word m → ℝ} (ha : ∀ w, 0 ≤ a w)
include h0 h1 ha

omit h0 h1 ha in
/-- The weights of the last ticks before time `t`, in the form that `SS_contact` uses. -/
theorem EW_eq_SS_tail {t b : ℕ} (hb : b ≤ t) (f : Str → ℝ) :
    EW θ H a t f = SS (m + b + (t - b)) fun s => a (win m s 0) * wt θ H s 0 b *
      (f s * ∏ j ∈ Finset.range (t - b), pr θ (H (win m s (b + j)) * s (m + b + j))) := by
  rw [EW, show m + b + (t - b) = m + t by omega]
  refine SS_congr fun s => ?_
  rw [wt_split θ H s (Nat.zero_le b) hb,
    show wt θ H s b t = _ from Finset.prod_Ico_eq_prod_range _ b t]
  simp only [add_assoc]
  ring

/-- On every table, a contact at a time `t ≥ m` costs a factor `q ^ m` for each target. -/
theorem EW_contact_le (F : Finset (Word m)) {t : ℕ} (ht : m ≤ t) {g : Str → ℝ} (hg : Loc t g)
    (hg0 : ∀ s, 0 ≤ g s) :
    EW θ H a t (fun s => g s * ind (Ct F s t)) ≤
      (F.card + t) * qq θ ^ m * EW θ H a (t - m) g := by
  have h2 : m + (t - m) = t := by omega
  have h3 : t - (t - m) = m := by omega
  have key := SS_contact (qq_pos h0).le t (fun s => a (win m s 0) * wt θ H s 0 (t - m) * g s)
    (((loc_win (by omega)).comp a).mul ((wt_loc θ H 0 (t - m)).mono (by omega)) |>.mul hg)
    (fun s => mul_nonneg (mul_nonneg (ha _) (wt_nonneg h0 h1 H s _ _)) (hg0 s))
    (fun j s => pr θ (H (win m s (t - m + j)) * s (t + j)))
    (fun j => (loc_win (by omega)).comp₂ (loc_sign (by omega)) fun w e => pr θ (H w * e))
    (fun j s => (pr_pos h0 h1 _).le) (fun j s => pr_le h0 _) F
  rw [EW_eq_SS_tail H (Nat.sub_le t m), h2, h3, EW, h2]
  refine le_trans (le_of_eq (SS_congr fun s => ?_)) key
  ring

/-- On every table, prescribing the word at time `t` costs a factor `q` for each tick after time
`b`. -/
theorem EW_prescribed_le {b t : ℕ} (hbt : b ≤ t) (htb : t ≤ b + m) {g : Str → ℝ}
    (hg : Loc (m + b) g) (hg0 : ∀ s, 0 ≤ g s) (y : Word m) :
    EW θ H a t (fun s => g s * ind (win m s t = y)) ≤ qq θ ^ (t - b) * EW θ H a b g := by
  have key := SS_prescribed (qq_pos h0).le (m + b) (fun s => a (win m s 0) * wt θ H s 0 b * g s)
    (((loc_win (by omega)).comp a).mul (wt_loc θ H 0 b) |>.mul hg)
    (fun s => mul_nonneg (mul_nonneg (ha _) (wt_nonneg h0 h1 H s _ _)) (hg0 s))
    (fun j _ => if h : m + b + j - t < m then y ⟨m + b + j - t, h⟩ else 1)
    (fun j => Loc.const _ _) (fun j s => pr θ (H (win m s (b + j)) * s (m + b + j)))
    (fun j => (loc_win (by omega)).comp₂ (loc_sign (by omega)) fun w e => pr θ (H w * e))
    (fun j s => (pr_pos h0 h1 _).le) (fun j s => pr_le h0 _) (t - b)
  rw [EW_eq_SS_tail H hbt]
  refine le_trans (SS_mono fun s => ?_) key
  have hP : 0 ≤ a (win m s 0) * wt θ H s 0 b := mul_nonneg (ha _) (wt_nonneg h0 h1 H s _ _)
  rw [mul_assoc (g s), ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hP (hg0 s))
  by_cases h : win m s t = y
  · rw [ind_true h, one_mul]
    refine le_of_eq (Finset.prod_congr rfl fun j hj => (ite_eq_left ?_).symm)
    have hj := Finset.mem_range.1 hj
    rw [dite_eq_left (by omega), ← h, win]
    exact congrArg s (by simp only; omega)
  · rw [ind_false h, zero_mul]
    exact Finset.prod_nonneg fun j _ => by
      split_ifs <;> first | exact (pr_pos h0 h1 _).le | exact le_rfl

/-- In each of the first `r` time blocks `[(2 r' + 1) m, (2 r' + 2) m)` there is a contact. -/
def Blk (F : Finset (Word m)) (r : ℕ) (s : Str) : Prop :=
  ∀ r' < r, ∃ c ∈ Finset.Ico ((2 * r' + 1) * m) ((2 * r' + 2) * m), Ct F s c

omit h0 h1 ha in
theorem loc_blk (F : Finset (Word m)) (r : ℕ) : Loc ((2 * r + 1) * m) (Blk F r) := by
  refine Loc.forall fun r' => ?_
  by_cases hr : r' < r
  · refine Loc.comp (g := fun P => r' < r → P) (Loc.exists fun c => ?_)
    by_cases hc : c ∈ Finset.Ico ((2 * r' + 1) * m) ((2 * r' + 2) * m)
    · refine Loc.comp (g := fun P => c ∈ Finset.Ico ((2 * r' + 1) * m) ((2 * r' + 2) * m) ∧ P)
        (loc_ct F ?_)
      have h := (Finset.mem_Ico.1 hc).2
      have : (2 * r' + 3) * m ≤ (2 * r + 1) * m := Nat.mul_le_mul_right m (by omega)
      have e : (2 * r' + 3) * m = (2 * r' + 2) * m + m := by ring
      omega
    · exact fun s s' _ => propext ⟨fun h => absurd h.1 hc, fun h => absurd h.1 hc⟩
  · exact fun s s' _ => propext ⟨fun _ h => absurd h hr, fun _ h => absurd h hr⟩

theorem EW_blk_le (F : Finset (Word m)) (n r : ℕ) (hn : 2 * r * m ≤ n) :
    EW θ H a n (fun s => ind (Blk F r s)) ≤ (m * (F.card + n) * qq θ ^ m) ^ r * ∑ w, a w := by
  induction r with
  | zero =>
    rw [pow_zero, one_mul, ← EW_one (θ := θ) H a n]
    exact EW_mono H a h0 h1 ha fun s => ind_le_one _
  | succ r ih =>
    have hr : 2 * r * m ≤ n := le_trans (Nat.mul_le_mul_right m (by omega)) hn
    have hM : (2 * r + 2) * m ≤ n := le_trans (le_of_eq (by ring)) hn
    have hq := pow_nonneg (qq_pos h0).le m
    have h0B : 0 ≤ EW θ H a n (fun s => ind (Blk F r s)) :=
      EW_nonneg H a h0 h1 ha fun s => ind_nonneg _
    calc EW θ H a n (fun s => ind (Blk F (r + 1) s))
        ≤ EW θ H a n fun s => ∑ c ∈ Finset.Ico ((2 * r + 1) * m) ((2 * r + 2) * m),
            ind (Blk F r s) * ind (Ct F s c) := by
          refine EW_mono H a h0 h1 ha fun s => ?_
          rw [← Finset.mul_sum]
          refine le_trans (ind_mono (Q := Blk F r s ∧ ∃ c ∈ Finset.Ico ((2 * r + 1) * m)
            ((2 * r + 2) * m), Ct F s c) fun h => ⟨fun r' hr' => h r' (by omega),
              h r (Nat.lt_succ_self r)⟩) ?_
          rw [ind_and]
          exact mul_le_mul_of_nonneg_left (ind_exists_le _ _) (ind_nonneg _)
      _ ≤ ∑ c ∈ Finset.Ico ((2 * r + 1) * m) ((2 * r + 2) * m),
            (F.card + n) * qq θ ^ m * EW θ H a n (fun s => ind (Blk F r s)) := by
          rw [EW_sum]
          refine Finset.sum_le_sum fun c hc => ?_
          obtain ⟨hc1, hc2⟩ := Finset.mem_Ico.1 hc
          have hmc : m ≤ c := le_trans (Nat.le_mul_of_pos_left m (by omega)) hc1
          have e1 : (2 * r + 1) * m = 2 * r * m + m := by ring
          rw [EW_loc H a (n := c) (by omega) (((loc_blk F r).mono (by omega)).ind.mul
            (loc_ct F (by omega)).ind)]
          refine le_trans (EW_contact_le h0 h1 H ha F hmc ((loc_blk F r).mono hc1).ind
            fun s => ind_nonneg _) ?_
          rw [EW_loc H a (n := c - m) (n' := n) (by omega) ((loc_blk F r).mono (by omega)).ind]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hq)
            (EW_nonneg H a h0 h1 ha fun s => ind_nonneg _)
          have : (c : ℝ) ≤ n := by exact_mod_cast (by omega : c ≤ n)
          linarith
      _ = (m * (F.card + n) * qq θ ^ m) * EW θ H a n (fun s => ind (Blk F r s)) := by
          rw [Finset.sum_const, Nat.card_Ico, show (2 * r + 2) * m - (2 * r + 1) * m = m by
            rw [← Nat.sub_mul]; simp, nsmul_eq_mul]
          ring
      _ ≤ (m * (F.card + n) * qq θ ^ m) * ((m * (F.card + n) * qq θ ^ m) ^ r * ∑ w, a w) :=
          mul_le_mul_of_nonneg_left (ih hr) (by positivity)
      _ = _ := by rw [pow_succ]; ring

end quenched

section annealed

variable {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) {a : Word m → ℝ} (ha : ∀ w, 0 ≤ a w)
  {F : Finset (Word m)} {G : Table m → ℝ} (hG : DependsOn G (F : Set (Word m)))
  (hG0 : ∀ H, 0 ≤ G H)

/-- Exchange the mean over the table with the sum over walks. -/
theorem tm_mul_EW (G : Table m → ℝ) (a : Word m → ℝ) (n : ℕ) (f : Str → ℝ) :
    (tableMean fun H => G H * EW θ H a n f) =
      SS (m + n) fun s => a (win m s 0) * f s * tableMean fun H => G H * wt θ H s 0 n := by
  simp only [EW, SS, Finset.mul_sum, tm_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← tm_mul_left]
  exact tm_congr fun H => by ring

theorem tm_EW (a : Word m → ℝ) (n : ℕ) (f : Str → ℝ) :
    (tableMean fun H : Table m => EW θ H a n f) =
      SS (m + n) fun s => a (win m s 0) * f s * tableMean fun H : Table m => wt θ H s 0 n := by
  have := tm_mul_EW (θ := θ) (fun _ => 1) a n f
  simpa only [one_mul] using this

include h0 h1 ha hG hG0

/-- After `m` times without contact, a contact costs `2 ^ (-m)` for each target. -/
theorem tm_clean_contact_le {i : ℕ} (hi : m ≤ i) :
    (tableMean fun H => G H * EW θ H a i fun s =>
        ind ((∀ t, i - m ≤ t → t < i → ¬Ct F s t) ∧ Ct F s i)) ≤
      (F.card + i) * (1 / 2) ^ m * (tableMean G * ∑ w, a w) := by
  have e : m + (i - m) = i := by omega
  have hTG : ∀ s, 0 ≤ tableMean fun H => G H * wt θ H s 0 (i - m) := fun s =>
    tm_nonneg fun H => mul_nonneg (hG0 H) (wt_nonneg h0 h1 H s _ _)
  have key := SS_contact (c := 1 / 2) (by norm_num) i
    (fun s => a (win m s 0) * tableMean fun H => G H * wt θ H s 0 (i - m))
    (((loc_win (by omega)).comp a).mul fun s s' hs => tm_congr fun H =>
      congrArg (G H * ·) (wt_loc θ H 0 (i - m) s s' fun j hj => hs j (by omega)))
    (fun s => mul_nonneg (ha _) (hTG s)) (fun _ _ => 1 / 2) (fun _ => Loc.const _ _)
    (fun _ _ => by norm_num) (fun _ _ => le_rfl) F
  have hR : (SS i fun s => a (win m s 0) * tableMean fun H => G H * wt θ H s 0 (i - m)) =
      tableMean G * ∑ w, a w := by
    have h := tm_mul_EW (θ := θ) G a (i - m) fun _ => 1
    simp only [EW_one, tm_mul_right, mul_one, e] at h
    exact h.symm
  rw [hR] at key
  rw [tm_mul_EW, add_comm m i]
  refine le_trans (SS_mono fun s => ?_) key
  rw [Finset.prod_const, Finset.card_range, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (ha _)
  by_cases h : (∀ t, i - m ≤ t → t < i → ¬Ct F s t) ∧ Ct F s i
  · obtain ⟨hc, hi'⟩ := h
    rw [ind_true ⟨hc, hi'⟩, ind_true hi', one_mul, one_mul]
    refine le_of_eq ?_
    simp only [wt_split θ _ s (Nat.zero_le (i - m)) (Nat.sub_le i m), ← mul_assoc]
    rw [tm_mul_wt θ s (Nat.sub_le i m) (DependsOn.fmul hG (wt_dependsOn θ s 0 (i - m))),
      show i - (i - m) = m by omega]
    · rintro t h1 h2 (h | ⟨t', ht', h⟩)
      · exact hc t h1 h2 (Or.inl h)
      · exact hc t h1 h2 (Or.inr ⟨t', lt_of_lt_of_le ht'.2 h1, h.symm⟩)
    · exact fun t t' h1 h2 h3 h => hc t' (by omega) h3 (Or.inr ⟨t, h2, h.symm⟩)
  · rw [ind_false h, zero_mul]
    exact mul_nonneg (hTG s) (mul_nonneg (ind_nonneg _) (by positivity))

/-- **A walk from any start.** This is the bound (1) of the written proof, with an explicit factor. -/
theorem tm_contact_le {R n : ℕ} (hR : qq θ ^ R ≤ 1 / 2) (hn : 2 * R * m ≤ n) :
    (tableMean fun H => G H * EW θ H a n fun s => ind (Ct F s n)) ≤
      ((n + 1) * (F.card + n) + (m * (F.card + n)) ^ R) * (1 / 2) ^ m *
        (tableMean G * ∑ w, a w) := by
  have hA : 0 ≤ ∑ w, a w := Finset.sum_nonneg fun w _ => ha w
  have hGA : 0 ≤ tableMean G * ∑ w, a w := mul_nonneg (tm_nonneg hG0) hA
  have hcase : ∀ s, ind (Ct F s n) ≤ (∑ i ∈ Finset.range (n + 1), if m ≤ i then
      ind ((∀ t, i - m ≤ t → t < i → ¬Ct F s t) ∧ Ct F s i) else 0) + ind (Blk F R s) := by
    intro s
    have hS : 0 ≤ ∑ i ∈ Finset.range (n + 1), (if m ≤ i then
        ind ((∀ t, i - m ≤ t → t < i → ¬Ct F s t) ∧ Ct F s i) else 0) :=
      Finset.sum_nonneg fun i _ => by split_ifs; exacts [ind_nonneg _, le_rfl]
    by_cases hct : Ct F s n
    swap
    · rw [ind_false hct]; exact add_nonneg hS (ind_nonneg _)
    by_cases hB : Blk F R s
    · rw [ind_true hB]
      linarith [ind_le_one (Ct F s n)]
    · simp only [Blk, not_forall, not_exists, not_and] at hB
      obtain ⟨r, hr, hB⟩ := hB
      have hle : (2 * r + 2) * m ≤ n :=
        le_trans (Nat.mul_le_mul_right m (by omega : 2 * r + 2 ≤ 2 * R)) hn
      have e1 : (2 * r + 2) * m = (2 * r + 1) * m + m := by ring
      have hex : ∃ i, (2 * r + 2) * m ≤ i ∧ Ct F s i := ⟨n, hle, hct⟩
      classical
      set i := Nat.find hex with hi
      obtain ⟨hi1, hi2⟩ := Nat.find_spec hex
      have hin : i ≤ n := Nat.find_min' hex ⟨hle, hct⟩
      have hP : (∀ t, i - m ≤ t → t < i → ¬Ct F s t) ∧ Ct F s i := by
        refine ⟨fun t ht1 ht2 ht => ?_, hi2⟩
        by_cases h : (2 * r + 2) * m ≤ t
        · exact Nat.find_min hex ht2 ⟨h, ht⟩
        · exact hB t (Finset.mem_Ico.2 ⟨by omega, by omega⟩) ht
      have h1 := Finset.single_le_sum (f := fun i => if m ≤ i then
        ind ((∀ t, i - m ≤ t → t < i → ¬Ct F s t) ∧ Ct F s i) else 0)
        (fun i _ => by split_ifs; exacts [ind_nonneg _, le_rfl])
        (Finset.mem_range.2 (Nat.lt_succ_of_le hin))
      rw [ite_eq_left (by omega : m ≤ i), ind_true hP] at h1
      linarith [ind_le_one (Ct F s n), ind_nonneg (Blk F R s)]
  have hq0 := (qq_pos h0).le
  calc (tableMean fun H => G H * EW θ H a n fun s => ind (Ct F s n))
      ≤ tableMean fun H => (∑ i ∈ Finset.range (n + 1), if m ≤ i then G H * EW θ H a i (fun s =>
          ind ((∀ t, i - m ≤ t → t < i → ¬Ct F s t) ∧ Ct F s i)) else 0) +
          G H * ((m * (F.card + n) * qq θ ^ m) ^ R * ∑ w, a w) := by
        refine tm_mono fun H => ?_
        have h2 := EW_mono H a h0 h1 ha (n := n) hcase
        rw [EW_add, EW_sum] at h2
        have h3 := EW_blk_le h0 h1 H ha F n R hn
        have h4 : ∀ i ∈ Finset.range (n + 1), EW θ H a n (fun s => if m ≤ i then
            ind ((∀ t, i - m ≤ t → t < i → ¬Ct F s t) ∧ Ct F s i) else 0) =
            if m ≤ i then EW θ H a i (fun s =>
              ind ((∀ t, i - m ≤ t → t < i → ¬Ct F s t) ∧ Ct F s i)) else 0 := by
          intro i hi
          have hi := Finset.mem_range.1 hi
          split_ifs
          · refine EW_loc H a (by omega) (Loc.ind (Loc.comp₂ (g := And) (Loc.forall fun t => ?_)
              (loc_ct F (by omega))))
            by_cases ht : t < i
            · exact Loc.comp (g := fun P => i - m ≤ t → t < i → ¬P) (loc_ct F (by omega))
            · exact fun s s' _ => propext ⟨fun _ _ h => absurd h ht, fun _ _ h => absurd h ht⟩
          · have := EW_mul_left (θ := θ) H a n 0 fun _ => 0
            simpa using this
        rw [Finset.sum_congr rfl h4] at h2
        have h5 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right h3 _)) (hG0 H)
        refine h5.trans (le_of_eq ?_)
        rw [mul_add, Finset.mul_sum]
        simp only [mul_ite, mul_zero]
    _ ≤ (∑ _i ∈ Finset.range (n + 1), (F.card + n) * (1 / 2) ^ m * (tableMean G * ∑ w, a w)) +
          (m * (F.card + n)) ^ R * (1 / 2) ^ m * (tableMean G * ∑ w, a w) := by
        rw [tm_add, tm_sum]
        refine add_le_add (Finset.sum_le_sum fun i hi => ?_) ?_
        · have hi : (i : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          split_ifs with h
          · refine (tm_clean_contact_le h0 h1 ha hG hG0 h).trans ?_
            gcongr
          · rw [tm_const]; positivity
        · rw [tm_mul_right, mul_pow, ← pow_mul, mul_comm m R, pow_mul]
          have : (qq θ ^ R) ^ m ≤ (1 / 2) ^ m := pow_le_pow_left₀ (by positivity) hR m
          have h6 : (m * (F.card + n) : ℝ) ^ R * (qq θ ^ R) ^ m ≤
              (m * (F.card + n)) ^ R * (1 / 2) ^ m :=
            mul_le_mul_of_nonneg_left this (by positivity)
          calc tableMean G * ((m * (F.card + n) : ℝ) ^ R * (qq θ ^ R) ^ m * ∑ w, a w)
              = (m * (F.card + n) : ℝ) ^ R * (qq θ ^ R) ^ m * (tableMean G * ∑ w, a w) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h6 hGA
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

omit ha in
/-- **A walk from a uniform word.** Before its first contact it is a fair string. This is the version
of (1) for a uniform start. -/
theorem tm_unif_contact_le (n : ℕ) :
    (tableMean fun H => G H * EW θ H (unif m) n fun s => ind (∃ i ∈ Finset.range (n + 1), Ct F s i))
      ≤ (n + 1) * (F.card + n) * (1 / 2) ^ m * tableMean G := by
  have hG' := tm_nonneg hG0
  have key : ∀ i : ℕ, (tableMean fun H => G H * EW θ H (unif m) i fun s =>
      ind ((∀ t < i, ¬Ct F s t) ∧ Ct F s i)) ≤ (F.card + i) * (1 / 2) ^ m * tableMean G := by
    intro i
    have h := SS_contact (c := 1 / 2) (by norm_num) i (fun _ => (1 / 2) ^ i * tableMean G)
      (Loc.const _ _) (fun _ => by positivity) (fun _ _ => 1 / 2) (fun _ => Loc.const _ _)
      (fun _ _ => by norm_num) (fun _ _ => le_rfl) F
    rw [SS_const, ← mul_assoc ((2 : ℝ) ^ i), ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      one_pow, one_mul] at h
    rw [tm_mul_EW, add_comm m i]
    refine le_trans (SS_mono fun s => ?_) h
    rw [Finset.prod_const, Finset.card_range, unif]
    by_cases hc : (∀ t < i, ¬Ct F s t) ∧ Ct F s i
    · rw [ind_true hc, ind_true hc.2, tm_mul_wt θ s (Nat.zero_le i) hG, Nat.sub_zero]
      · exact le_of_eq (by ring)
      · exact fun t _ ht h => hc.1 t ht (Or.inl h)
      · exact fun t t' _ h2 h3 h => hc.1 t' h3 (Or.inr ⟨t, h2, h.symm⟩)
    · rw [ind_false hc, mul_zero, zero_mul]
      exact mul_nonneg (by positivity) (mul_nonneg (ind_nonneg _) (by positivity))
  calc (tableMean fun H => G H * EW θ H (unif m) n fun s =>
        ind (∃ i ∈ Finset.range (n + 1), Ct F s i))
      ≤ tableMean fun H => ∑ i ∈ Finset.range (n + 1), G H * EW θ H (unif m) i fun s =>
          ind ((∀ t < i, ¬Ct F s t) ∧ Ct F s i) := by
        refine tm_mono fun H => ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (hG0 H)
        have h4 : ∀ i ∈ Finset.range (n + 1), EW θ H (unif m) i (fun s =>
            ind ((∀ t < i, ¬Ct F s t) ∧ Ct F s i)) = EW θ H (unif m) n fun s =>
            ind ((∀ t < i, ¬Ct F s t) ∧ Ct F s i) := by
          intro i hi
          have hi := Finset.mem_range.1 hi
          refine (EW_loc H _ (by omega) (Loc.ind (Loc.comp₂ (g := And) (Loc.forall fun t => ?_)
            (loc_ct F (by omega))))).symm
          by_cases ht : t < i
          · exact Loc.comp (g := fun P => t < i → ¬P) (loc_ct F (by omega))
          · exact fun s s' _ => propext ⟨fun _ h => absurd h ht, fun _ h => absurd h ht⟩
        rw [Finset.sum_congr rfl h4, ← EW_sum]
        refine EW_mono H _ h0 h1 unif_nonneg fun s => ?_
        refine le_trans (ind_mono ?_) (ind_exists_le _ _)
        rintro ⟨i, hi, hc⟩
        classical
        have hex : ∃ i, Ct F s i := ⟨i, hc⟩
        refine ⟨Nat.find hex, Finset.mem_range.2 (lt_of_le_of_lt (Nat.find_min' hex hc)
          (Finset.mem_range.1 hi)), fun t ht => Nat.find_min hex ht, Nat.find_spec hex⟩
    _ ≤ ∑ _i ∈ Finset.range (n + 1), (F.card + n) * (1 / 2) ^ m * tableMean G := by
        rw [tm_sum]
        refine Finset.sum_le_sum fun i hi => (key i).trans ?_
        have hi : (i : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        gcongr
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

end annealed

end DetectionPrecedesProfit
