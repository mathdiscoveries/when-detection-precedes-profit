/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.ChainBasic
public import DetectionPrecedesProfit.Defs
public import Mathlib.Logic.Function.DependsOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Means over a uniform table

`tableMean` is linear and monotone, and functions of disjoint sets of table entries are independent.
`pr θ (H w * e)` is the probability that the sign `e` follows the word `w`.
-/

@[expose] public section

namespace DetectionPrecedesProfit

variable {m : ℕ}

theorem card_table_pos : (0 : ℝ) < (Fintype.card (Table m) : ℝ) := by
  exact_mod_cast Fintype.card_pos

theorem tm_congr {F G : Table m → ℝ} (h : ∀ H, F H = G H) : tableMean F = tableMean G := by
  rw [funext h]

theorem tm_add (F G : Table m → ℝ) :
    (tableMean fun H => F H + G H) = tableMean F + tableMean G := by
  simp only [tableMean, Finset.sum_add_distrib, add_div]

theorem tm_sub (F G : Table m → ℝ) :
    (tableMean fun H => F H - G H) = tableMean F - tableMean G := by
  simp only [tableMean, Finset.sum_sub_distrib, sub_div]

theorem tm_mul_left (a : ℝ) (F : Table m → ℝ) :
    (tableMean fun H => a * F H) = a * tableMean F := by
  simp only [tableMean, ← Finset.mul_sum, mul_div_assoc]

theorem tm_mul_right (a : ℝ) (F : Table m → ℝ) :
    (tableMean fun H => F H * a) = tableMean F * a := by
  simp only [mul_comm _ a, tm_mul_left]

theorem tm_const (a : ℝ) : (tableMean fun _ : Table m => a) = a := by
  rw [tableMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ card_table_pos.ne']

theorem tm_sum {ι : Type*} (I : Finset ι) (F : ι → Table m → ℝ) :
    (tableMean fun H => ∑ i ∈ I, F i H) = ∑ i ∈ I, tableMean (F i) := by
  simp only [tableMean]
  rw [Finset.sum_comm, Finset.sum_div]

theorem tm_mono {F G : Table m → ℝ} (h : ∀ H, F H ≤ G H) : tableMean F ≤ tableMean G :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun H _ => h H) card_table_pos.le

theorem tm_nonneg {F : Table m → ℝ} (h : ∀ H, 0 ≤ F H) : 0 ≤ tableMean F :=
  div_nonneg (Finset.sum_nonneg fun H _ => h H) card_table_pos.le

/-- The Cauchy–Schwarz inequality for table means. -/
theorem tm_mul_sq_le (F G : Table m → ℝ) :
    (tableMean fun H => F H * G H) ^ 2 ≤
      (tableMean fun H => F H ^ 2) * tableMean fun H => G H ^ 2 := by
  simp only [tableMean]
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

/-- Exchange the entries in `B` between two tables. -/
def swapOn (B : Set (Word m)) [DecidablePred (· ∈ B)] : Table m × Table m ≃ Table m × Table m where
  toFun P := (fun w => if w ∈ B then P.2 w else P.1 w, fun w => if w ∈ B then P.1 w else P.2 w)
  invFun P := (fun w => if w ∈ B then P.2 w else P.1 w, fun w => if w ∈ B then P.1 w else P.2 w)
  left_inv P := by
    refine Prod.ext (funext fun w => ?_) (funext fun w => ?_) <;> by_cases h : w ∈ B <;> simp [h]
  right_inv P := by
    refine Prod.ext (funext fun w => ?_) (funext fun w => ?_) <;> by_cases h : w ∈ B <;> simp [h]

/-- Functions of disjoint sets of entries are independent. -/
theorem tm_mul_of_disjoint {A B : Set (Word m)} (hAB : Disjoint A B) {F G : Table m → ℝ}
    (hF : DependsOn F A) (hG : DependsOn G B) :
    (tableMean fun H => F H * G H) = tableMean F * tableMean G := by
  classical
  have h1 : (∑ H : Table m, F H) * ∑ H : Table m, G H =
      ∑ P : Table m × Table m, F P.1 * G P.2 := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  have h2 : ∑ P : Table m × Table m, F P.1 * G P.2 =
      ∑ P : Table m × Table m, F P.1 * G P.1 := by
    refine Fintype.sum_equiv (swapOn B) _ _ fun P => ?_
    congr 1
    · refine hF fun w hw => ?_
      have : w ∉ B := fun hB => Set.disjoint_left.1 hAB hw hB
      simp [swapOn, this]
    · refine hG fun w hw => ?_
      simp [swapOn, hw]
  have h3 : ∑ P : Table m × Table m, F P.1 * G P.1 =
      (Fintype.card (Table m) : ℝ) * ∑ H : Table m, F H * G H := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  have hc := (card_table_pos (m := m)).ne'
  rw [tableMean, tableMean, tableMean, div_mul_div_comm, h1, h2, h3]
  field_simp

/-- One entry of a uniform table is a fair sign. -/
theorem tm_entry (w : Word m) (g : Sign → ℝ) :
    (tableMean fun H : Table m => g (H w)) = (g 1 + g (-1)) / 2 := by
  have h1 : ∑ H : Table m, g (-H w) = ∑ H : Table m, g (H w) :=
    Fintype.sum_equiv (Equiv.neg (Table m)) _ _ fun H => by simp
  have h2 : ∑ H : Table m, (g (H w) + g (-H w)) = ∑ _H : Table m, (g 1 + g (-1)) := by
    refine Finset.sum_congr rfl fun H _ => ?_
    rcases Int.units_eq_one_or (H w) with h | h <;> rw [h]
    rw [neg_neg, add_comm]
  rw [Finset.sum_add_distrib, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  rw [tableMean, div_eq_div_iff card_table_pos.ne' two_ne_zero]
  linarith

theorem dependsOn_entry (w : Word m) (g : Sign → ℝ) :
    DependsOn (fun H : Table m => g (H w)) {w} := fun _ _ h => congrArg g (h w rfl)

theorem DependsOn.fmul {A B : Set (Word m)} {F G : Table m → ℝ} (hF : DependsOn F A)
    (hG : DependsOn G B) : DependsOn (fun H => F H * G H) (A ∪ B) := fun x y h => by
  dsimp only
  rw [hF fun i hi => h i (Or.inl hi), hG fun i hi => h i (Or.inr hi)]

/-- An entry outside `A` is independent of a function of the entries in `A`. -/
theorem tm_mul_entry {A : Set (Word m)} {F : Table m → ℝ} (hF : DependsOn F A) {w : Word m}
    (hw : w ∉ A) (g : Sign → ℝ) :
    (tableMean fun H => F H * g (H w)) = tableMean F * ((g 1 + g (-1)) / 2) := by
  rw [tm_mul_of_disjoint (Set.disjoint_singleton_right.2 hw) hF (dependsOn_entry w g), tm_entry]

/-! ## The probability of one tick -/

/-- `pr θ a = (1 + θ * a) / 2`. The sign `e` follows the word `w` with probability
`pr θ (H w * e)`. -/
noncomputable def pr (θ : ℝ) (a : Sign) : ℝ := (1 + θ * signVal a) / 2

/-- The larger probability `q = (1 + θ) / 2` of a tick. -/
noncomputable def qq (θ : ℝ) : ℝ := (1 + θ) / 2

theorem signVal_one : signVal 1 = 1 := by simp [signVal]

theorem signVal_neg_one : signVal (-1) = -1 := by simp [signVal]

theorem signVal_mul (a b : Sign) : signVal (a * b) = signVal a * signVal b := by simp [signVal]

theorem signVal_sq (a : Sign) : signVal a * signVal a = 1 := by
  rcases Int.units_eq_one_or a with h | h <;> simp [signVal, h]

theorem pr_one (θ : ℝ) : pr θ 1 = qq θ := by rw [pr, signVal_one, mul_one, qq]

theorem pr_neg_one (θ : ℝ) : pr θ (-1) = 1 - qq θ := by rw [pr, signVal_neg_one, qq]; ring

theorem pr_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (a : Sign) : 0 < pr θ a := by
  rcases Int.units_eq_one_or a with h | h <;> simp only [h, pr_one, pr_neg_one, qq] <;> linarith

theorem pr_le {θ : ℝ} (h0 : 0 < θ) (a : Sign) : pr θ a ≤ qq θ := by
  rcases Int.units_eq_one_or a with h | h <;> simp only [h, pr_one, pr_neg_one, qq] <;> linarith

theorem qq_pos {θ : ℝ} (h0 : 0 < θ) : 0 < qq θ := by rw [qq]; linarith

theorem qq_lt_one {θ : ℝ} (h1 : θ < 1) : qq θ < 1 := by rw [qq]; linarith

theorem half_lt_qq {θ : ℝ} (h0 : 0 < θ) : 1 / 2 < qq θ := by rw [qq]; linarith

theorem sum_pr (θ : ℝ) (a : Sign) : ∑ e : Sign, pr θ (a * e) = 1 := sum_step θ a

theorem half_sum_pr (θ : ℝ) (e : Sign) : (pr θ (1 * e) + pr θ (-1 * e)) / 2 = 1 / 2 := by
  rcases Int.units_eq_one_or e with h | h <;> simp [h, pr_one, pr_neg_one]

/-- A tick from a word whose entry is not yet used is fair. -/
theorem tm_mul_pr (θ : ℝ) {A : Set (Word m)} {F : Table m → ℝ} (hF : DependsOn F A) {w : Word m}
    (hw : w ∉ A) (e : Sign) :
    (tableMean fun H => F H * pr θ (H w * e)) = tableMean F * (1 / 2) := by
  rw [tm_mul_entry hF hw fun a => pr θ (a * e), half_sum_pr]

end DetectionPrecedesProfit
