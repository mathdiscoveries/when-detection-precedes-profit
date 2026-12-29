/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Contact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moments of transition probabilities

The bound for one walk from `Contact` gives, by exposing walks one after another, a bound for every
moment of the transition probabilities.
-/

@[expose] public section

namespace DetectionPrecedesProfit

variable {m : ℕ} {θ : ℝ}

/-- The words of a string at the times before `t`. -/
def used (m : ℕ) (s : Str) (t : ℕ) : Finset (Word m) := (Finset.range t).image (win m s)

theorem card_used (s : Str) (t : ℕ) : (used m s t).card ≤ t :=
  Finset.card_image_le.trans_eq (Finset.card_range t)

theorem mem_used {s : Str} {t : ℕ} {w : Word m} : w ∈ used m s t ↔ ∃ i < t, win m s i = w := by
  simp [used]

theorem DependsOn.mono' {A B : Set (Word m)} {F : Table m → ℝ} (h : DependsOn F A) (hAB : A ⊆ B) :
    DependsOn F B := fun _ _ hx => h fun i hi => hx i (hAB hi)

theorem wt_dependsOn_used (θ : ℝ) (s : Str) (t : ℕ) :
    DependsOn (fun H : Table m => wt θ H s 0 t) (used m s t : Set (Word m)) :=
  DependsOn.mono' (wt_dependsOn θ s 0 t) (by
    rintro _ ⟨i, hi, rfl⟩
    exact Finset.mem_coe.2 (mem_used.2 ⟨i, hi.2, rfl⟩))

/-- The step of the written proof that exposes several walks one after the other. It passes from a
bound for the table mean of the walk mean `EW θ H a t f` to bounds for the table means of its powers. -/
theorem tm_mul_pow_le (h0 : 0 < θ) (h1 : θ < 1) {a : Word m → ℝ} (ha : ∀ w, 0 ≤ a w) {t : ℕ}
    {f : Str → ℝ} (hf : ∀ s, 0 ≤ f s) {c : ℝ} (hc : 0 ≤ c) {M : ℕ}
    (hM : ∀ (F : Finset (Word m)) (G : Table m → ℝ), F.card ≤ M → DependsOn G (F : Set (Word m)) →
      (∀ H, 0 ≤ G H) → (tableMean fun H => G H * EW θ H a t f) ≤ c * tableMean G) (r : ℕ) :
    ∀ (F : Finset (Word m)) (G : Table m → ℝ), F.card + r * t ≤ M →
      DependsOn G (F : Set (Word m)) → (∀ H, 0 ≤ G H) →
      (tableMean fun H => G H * EW θ H a t f ^ r) ≤ c ^ r * tableMean G := by
  classical
  induction r with
  | zero => intro F G _ _ _; simp
  | succ r ih =>
    intro F G hF hG hG0
    rw [Nat.succ_mul] at hF
    calc (tableMean fun H => G H * EW θ H a t f ^ (r + 1))
        = tableMean fun H => (G H * EW θ H a t f ^ r) * EW θ H a t f :=
          tm_congr fun H => by rw [pow_succ]; ring
      _ = SS (m + t) fun s => a (win m s 0) * f s *
            tableMean fun H => (G H * wt θ H s 0 t) * EW θ H a t f ^ r := by
          rw [tm_mul_EW]
          exact SS_congr fun s => congrArg _ (tm_congr fun H => by ring)
      _ ≤ SS (m + t) fun s => a (win m s 0) * f s *
            (c ^ r * tableMean fun H => G H * wt θ H s 0 t) := by
          refine SS_mono fun s => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (ha _) (hf s))
          refine ih (F ∪ used m s t) _ ?_ ?_ fun H =>
            mul_nonneg (hG0 H) (wt_nonneg h0 h1 H s _ _)
          · have := (Finset.card_union_le F (used m s t)).trans
              (Nat.add_le_add_left (card_used s t) _)
            omega
          · rw [Finset.coe_union]
            exact DependsOn.fmul hG (wt_dependsOn_used θ s t)
      _ = c ^ r * tableMean fun H => G H * EW θ H a t f := by
          rw [tm_mul_EW, ← SS_mul_left]
          exact SS_congr fun s => by ring
      _ ≤ c ^ r * (c * tableMean G) :=
          mul_le_mul_of_nonneg_left (hM F G (by omega) hG hG0) (pow_nonneg hc r)
      _ = _ := by rw [pow_succ]; ring

theorem EW_ind_win (H : Table m) (a : Word m → ℝ) (t : ℕ) (y : Word m) :
    EW θ H a t (fun s => ind (win m s t = y)) = Matrix.vecMul a (chain θ H ^ t) y := by
  rw [EW_last H a t fun w => ind (w = y)]
  simp [ind]

theorem vecMul_single (x : Word m) (M : Matrix (Word m) (Word m) ℝ) (y : Word m) :
    Matrix.vecMul (single x) M y = M x y := by
  simp [Matrix.vecMul, dotProduct, single]

theorem chain_pow_eq_EW (H : Table m) (t : ℕ) (x y : Word m) :
    (chain θ H ^ t) x y = EW θ H (single x) t fun s => ind (win m s t = y) := by
  rw [EW_ind_win, vecMul_single]

theorem wordLaw_eq_EW (H : Table m) (t : ℕ) (y : Word m) :
    wordLaw θ H t y = EW θ H (unif m) t fun s => ind (win m s t = y) := by
  rw [EW_ind_win]; rfl

/-- The factor in the bound for a contact of a walk from a fixed word, with `M` used entries. -/
noncomputable def cFix (R m t M : ℕ) : ℝ :=
  (t + 1) * (M + t) + (m * (M + t)) ^ R

/-- The factor in the bound for a contact of a walk from a uniform word, with `M` used entries. -/
noncomputable def cUni (t M : ℕ) : ℝ := (t + 1) * (M + t)

theorem cFix_nonneg (R m t M : ℕ) : 0 ≤ cFix R m t M := by unfold cFix; positivity

theorem cUni_nonneg (t M : ℕ) : 0 ≤ cUni t M := by unfold cUni; positivity

theorem tm_fix_le (h0 : 0 < θ) (h1 : θ < 1) {R t M : ℕ} (hR : qq θ ^ R ≤ 1 / 2)
    (ht : 2 * R * m ≤ t) (x : Word m) {F : Finset (Word m)} (hF : F.card ≤ M) {G : Table m → ℝ}
    (hG : DependsOn G (F : Set (Word m))) (hG0 : ∀ H, 0 ≤ G H) :
    (tableMean fun H => G H * EW θ H (single x) t fun s => ind (Ct F s t)) ≤
      cFix R m t M * (1 / 2) ^ m * tableMean G := by
  refine (tm_contact_le h0 h1 (single_nonneg x) hG hG0 hR ht).trans ?_
  rw [sum_single, mul_one, cFix]
  have := tm_nonneg hG0
  have hF : (F.card : ℝ) ≤ M := by exact_mod_cast hF
  gcongr

theorem tm_uni_le (h0 : 0 < θ) (h1 : θ < 1) {t M : ℕ} {F : Finset (Word m)} (hF : F.card ≤ M)
    {G : Table m → ℝ} (hG : DependsOn G (F : Set (Word m))) (hG0 : ∀ H, 0 ≤ G H) :
    (tableMean fun H => G H * EW θ H (unif m) t fun s => ind (∃ i ∈ Finset.range (t + 1), Ct F s i))
      ≤ cUni t M * (1 / 2) ^ m * tableMean G := by
  refine (tm_unif_contact_le h0 h1 hG hG0 t).trans ?_
  rw [cUni]
  have := tm_nonneg hG0
  have hF : (F.card : ℝ) ≤ M := by exact_mod_cast hF
  gcongr

theorem ind_win_le_ct (F : Finset (Word m)) (y : Word m) (hy : y ∈ F) (s : Str) (t : ℕ) :
    ind (win m s t = y) ≤ ind (Ct F s t) := ind_mono fun h => Or.inl (h ▸ hy)

/-- Moments of the transition probabilities from a fixed word. -/
theorem tm_chain_pow_le (h0 : 0 < θ) (h1 : θ < 1) {R t : ℕ} (hR : qq θ ^ R ≤ 1 / 2)
    (ht : 2 * R * m ≤ t) (x y : Word m) (r : ℕ) :
    (tableMean fun H : Table m => (chain θ H ^ t) x y ^ r) ≤
      (cFix R m t (r * t + 1) * (1 / 2) ^ m) ^ r := by
  classical
  have h := tm_mul_pow_le (θ := θ) h0 h1 (single_nonneg x) (t := t)
    (f := fun s => ind (win m s t = y)) (fun s => ind_nonneg _)
    (c := cFix R m t (r * t + 1) * (1 / 2) ^ m)
    (mul_nonneg (cFix_nonneg R m t (r * t + 1)) (by positivity)) (M := r * t) (fun F G hF hG hG0 => ?_)
    r ∅ (fun _ => 1) (by simp) (fun _ _ _ => rfl) fun _ => zero_le_one
  · simpa only [one_mul, tm_const, mul_one, ← chain_pow_eq_EW] using h
  · refine le_trans (tm_mono fun H => mul_le_mul_of_nonneg_left ?_ (hG0 H))
      (tm_fix_le h0 h1 hR ht x (F := insert y F) (M := r * t + 1)
        ((Finset.card_insert_le _ _).trans (by omega)) (DependsOn.mono' hG (by simp)) hG0)
    exact EW_mono H _ h0 h1 (single_nonneg x) fun s =>
      ind_win_le_ct _ y (Finset.mem_insert_self y F) s t

/-- Moments of the law of the word at time `t` from a uniform word. -/
theorem tm_wordLaw_pow_le (h0 : 0 < θ) (h1 : θ < 1) (t : ℕ) (y : Word m) (r : ℕ) :
    (tableMean fun H : Table m => wordLaw θ H t y ^ r) ≤
      (cUni t (r * t + 1) * (1 / 2) ^ m) ^ r := by
  classical
  have h := tm_mul_pow_le (θ := θ) h0 h1 (unif_nonneg (m := m)) (t := t)
    (f := fun s => ind (win m s t = y)) (fun s => ind_nonneg _)
    (c := cUni t (r * t + 1) * (1 / 2) ^ m)
    (mul_nonneg (cUni_nonneg t (r * t + 1)) (by positivity)) (M := r * t) (fun F G hF hG hG0 => ?_)
    r ∅ (fun _ => 1) (by simp) (fun _ _ _ => rfl) fun _ => zero_le_one
  · simpa only [one_mul, tm_const, mul_one, ← wordLaw_eq_EW] using h
  · refine le_trans (tm_mono fun H => mul_le_mul_of_nonneg_left ?_ (hG0 H))
      (tm_uni_le h0 h1 (F := insert y F) (M := r * t + 1)
        ((Finset.card_insert_le _ _).trans (by omega)) (DependsOn.mono' hG (by simp)) hG0)
    exact EW_mono H _ h0 h1 unif_nonneg fun s => ind_mono fun h =>
      ⟨t, Finset.self_mem_range_succ t, Or.inl (h ▸ Finset.mem_insert_self y F)⟩

theorem sum_chain_diag_eq (H : Table m) (d : ℕ) :
    ∑ y, (chain θ H ^ d) y y =
      2 ^ m * EW θ H (unif m) d fun s => ind (win m s d = win m s 0) := by
  simp only [chain_pow_eq_EW]
  simp only [EW, unif, ← SS_sum, ← SS_mul_left]
  refine SS_congr fun s => ?_
  simp only [single, ite_mul, one_mul, zero_mul, eq_comm (a := win m s 0), Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [mul_assoc, ← mul_assoc, ← mul_pow, mul_one_div_cancel two_ne_zero, one_pow, one_mul]

/-- The expected number of short returns, summed over all words. -/
theorem tm_sum_diag_le (h0 : 0 < θ) (h1 : θ < 1) {d : ℕ} (hd : 1 ≤ d) :
    (tableMean fun H : Table m => ∑ y, (chain θ H ^ d) y y) ≤ cUni d 0 := by
  simp only [sum_chain_diag_eq, tm_mul_left]
  have h := tm_uni_le (m := m) (θ := θ) (t := d) (F := ∅) (M := 0) h0 h1 (by simp)
    (G := fun _ => 1) (fun _ _ _ => rfl) fun _ => zero_le_one
  simp only [one_mul, tm_const, mul_one] at h
  have h' : (tableMean fun H : Table m => EW θ H (unif m) d fun s => ind (win m s d = win m s 0)) ≤
      cUni d 0 * (1 / 2) ^ m := le_trans (tm_mono fun H => EW_mono H _ h0 h1 unif_nonneg fun s =>
        ind_mono fun h => ⟨d, Finset.self_mem_range_succ d, Or.inr ⟨0, hd, h⟩⟩) h
  calc (2 : ℝ) ^ m * _ ≤ 2 ^ m * (cUni d 0 * (1 / 2) ^ m) :=
        mul_le_mul_of_nonneg_left h' (by positivity)
    _ = cUni d 0 * (2 * (1 / 2)) ^ m := by rw [mul_pow]; ring
    _ = _ := by rw [mul_one_div_cancel two_ne_zero, one_pow, mul_one]

end DetectionPrecedesProfit
