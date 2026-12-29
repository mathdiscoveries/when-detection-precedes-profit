/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Power
public import DetectionPrecedesProfit.Constants
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One step of the chain

For `m ≥ 1` each word has two predecessors, which differ in their first sign only. This gives an exact
formula for the inner product of two laws after one more step.
-/

@[expose] public section

namespace DetectionPrecedesProfit

variable {m : ℕ} {θ : ℝ}

/-- The word that comes before `y` and starts with the sign `e`. -/
def pre (e : Sign) (y : Word m) : Word m :=
  fun i => if i.val = 0 then e else y ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩

/-- The word `w` with its first sign changed. -/
def flip (w : Word m) : Word m := fun i => if i.val = 0 then -w i else w i

/-- The first sign of a word. -/
def fstS (hm : 0 < m) (w : Word m) : Sign := w ⟨0, hm⟩

/-- The last sign of a word. -/
def lstS (hm : 0 < m) (w : Word m) : Sign := w ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩

/-- `ρ = q ^ 2 + (1 - q) ^ 2`, the probability that two independent ticks from one word agree. -/
noncomputable def rr (θ : ℝ) : ℝ := qq θ ^ 2 + (1 - qq θ) ^ 2

/-- The probability that the ticks from `w` and from `flip w` agree. -/
noncomputable def sibP (θ : ℝ) (H : Table m) (w : Word m) : ℝ :=
  (1 + θ ^ 2 * signVal (H w * H (flip w))) / 2

theorem shift_pre (hm : 0 < m) (e : Sign) (y : Word m) : shift (pre e y) (lstS hm y) = y := by
  funext i
  have hi := i.isLt
  rw [shift]
  split_ifs with h
  · rw [pre, ite_eq_right (by simp)]
    exact congrArg y (Fin.ext (by simp))
  · exact congrArg y (Fin.ext (by simp only; omega))

theorem pre_shift (hm : 0 < m) (w : Word m) (z : Sign) : pre (fstS hm w) (shift w z) = w := by
  funext i
  have hi := i.isLt
  rw [pre]
  split_ifs with h
  · exact congrArg w (Fin.ext h.symm)
  · rw [shift, dite_eq_left (by simp only; omega)]
    exact congrArg w (Fin.ext (by simp only; omega))

theorem fstS_pre (hm : 0 < m) (e : Sign) (y : Word m) : fstS hm (pre e y) = e := by
  simp [fstS, pre]

theorem lstS_shift (hm : 0 < m) (w : Word m) (z : Sign) : lstS hm (shift w z) = z := by
  rw [lstS, shift, dite_eq_right (by simp only; omega)]

theorem flip_pre (e : Sign) (y : Word m) : flip (pre e y) = pre (-e) y := by
  funext i
  simp only [flip, pre]
  split_ifs <;> rfl

theorem flip_flip (w : Word m) : flip (flip w) = w := by
  funext i
  simp only [flip]
  split_ifs <;> simp

theorem flip_ne (hm : 0 < m) (w : Word m) : flip w ≠ w := fun h => by
  have := congrFun h ⟨0, hm⟩
  simp only [flip, ite_true] at this
  rcases Int.units_eq_one_or (w ⟨0, hm⟩) with h | h <;> rw [h] at this <;> exact absurd this (by decide)

/-- Words with a next sign correspond to words with a sign before them. -/
def stepEquiv (hm : 0 < m) : Word m × Sign ≃ Word m × Sign where
  toFun P := (pre P.2 P.1, lstS hm P.1)
  invFun P := (shift P.1 P.2, fstS hm P.1)
  left_inv P := by simp only [shift_pre, fstS_pre]
  right_inv P := by simp only [pre_shift, lstS_shift]

theorem sum_pre (hm : 0 < m) (F : Word m → Sign → ℝ) :
    ∑ y, ∑ e, F (pre e y) (lstS hm y) = ∑ w, ∑ z, F w z := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact (stepEquiv hm).sum_comp fun P => F P.1 P.2

/-- The entries of `a K` in terms of the two predecessors. -/
theorem vecMul_chain (hm : 0 < m) (H : Table m) (a : Word m → ℝ) (y : Word m) :
    Matrix.vecMul a (chain θ H) y = ∑ e, a (pre e y) * pr θ (H (pre e y) * lstS hm y) := by
  have h : ∀ w, chain θ H w y = ∑ e, if w = pre e y then pr θ (H w * lstS hm y) else 0 := by
    intro w
    rw [chain, Matrix.of_apply]
    by_cases hw : w = pre (fstS hm w) y
    · rw [Finset.sum_eq_single (lstS hm y), Finset.sum_eq_single (fstS hm w), ite_eq_left hw,
        ite_eq_left (by rw [hw, shift_pre]), pr]
      · intro e _ he
        rw [ite_eq_right fun h => he (by rw [h, fstS_pre])]
      · exact fun h => absurd (Finset.mem_univ _) h
      · intro z _ hz
        rw [ite_eq_right fun h => hz (by rw [h, lstS_shift])]
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro e _
        rw [ite_eq_right fun h => hw (by rw [h, fstS_pre])]
      · intro z _
        rw [ite_eq_right fun h => hw (by rw [h, pre_shift])]
  simp only [Matrix.vecMul, dotProduct, h, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

theorem sum_pr_sq (a : Sign) : ∑ z : Sign, pr θ (a * z) * pr θ (a * z) = rr θ := by
  rw [sum_signs, rr]
  rcases Int.units_eq_one_or a with h | h <;> simp [h, pr_one, pr_neg_one] <;> ring

theorem sum_pr_mul (a b : Sign) :
    ∑ z : Sign, pr θ (a * z) * pr θ (b * z) = (1 + θ ^ 2 * signVal (a * b)) / 2 := by
  rw [sum_signs]
  rcases Int.units_eq_one_or a with h | h <;> rcases Int.units_eq_one_or b with h' | h' <;>
    simp [h, h', pr, signVal_one, signVal_neg_one] <;> ring

/-- **One step.** The inner product of two laws after one step of the chain. -/
theorem sum_step_mul (hm : 0 < m) (H : Table m) (a b : Word m → ℝ) :
    ∑ y, Matrix.vecMul a (chain θ H) y * Matrix.vecMul b (chain θ H) y =
      rr θ * ∑ w, a w * b w + ∑ w, a w * b (flip w) * sibP θ H w := by
  have h1 : ∀ y, Matrix.vecMul a (chain θ H) y * Matrix.vecMul b (chain θ H) y =
      ∑ e, (a (pre e y) * b (pre e y) *
          (pr θ (H (pre e y) * lstS hm y) * pr θ (H (pre e y) * lstS hm y)) +
        a (pre e y) * b (flip (pre e y)) *
          (pr θ (H (pre e y) * lstS hm y) * pr θ (H (flip (pre e y)) * lstS hm y))) := by
    intro y
    rw [vecMul_chain hm, vecMul_chain hm]
    simp only [flip_pre, sum_signs, neg_neg]
    ring
  simp only [h1]
  rw [sum_pre hm fun w z => a w * b w * (pr θ (H w * z) * pr θ (H w * z)) +
    a w * b (flip w) * (pr θ (H w * z) * pr θ (H (flip w) * z))]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_pr_sq, sum_pr_mul, ← Finset.sum_mul]
  rw [mul_comm]
  rfl

theorem rr_eq (θ : ℝ) : rr θ = 2 * halfAgree θ 2 := by
  rw [rr, qq, halfAgree, agreeProb]; ring

theorem rr_pos (θ : ℝ) : 0 < rr θ := by rw [rr, qq]; nlinarith [sq_nonneg θ]

theorem rr_lt_one (h0 : 0 < θ) (h1 : θ < 1) : rr θ < 1 := by rw [rr, qq]; nlinarith

theorem limitMoment_two (θ : ℝ) : limitMoment θ 2 = 1 / 2 / (1 - rr θ) := by
  rw [limitMoment_rec θ le_rfl, rr_eq]
  have h : Finset.Ico 1 2 = {1} := rfl
  have h' : halfAgree θ 1 = 1 / 2 := by rw [halfAgree, agreeProb]; ring
  rw [h, Finset.sum_singleton, limitMoment_one, h']
  norm_num

theorem sibP_nonneg (h0 : 0 < θ) (h1 : θ < 1) (H : Table m) (w : Word m) : 0 ≤ sibP θ H w := by
  rw [sibP]
  have := (abs_le.1 (signVal_abs (H w * H (flip w))).le).1
  nlinarith

theorem sibP_le_one (h0 : 0 < θ) (h1 : θ < 1) (H : Table m) (w : Word m) : sibP θ H w ≤ 1 := by
  rw [sibP]
  have := (abs_le.1 (signVal_abs (H w * H (flip w))).le).2
  nlinarith

end DetectionPrecedesProfit
