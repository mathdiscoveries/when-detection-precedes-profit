/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The chain of contexts is a Markov chain

The rows of the powers of `chain θ H` have sum `1`. For `0 < θ < 1` the entries of these powers are in
`[0, 1]`, and `wordLaw θ H t` is a probability distribution on words.
-/

@[expose] public section

namespace DetectionPrecedesProfit

theorem signVal_abs (z : Sign) : |signVal z| = 1 := by
  rcases Int.units_eq_one_or z with h | h <;> simp [signVal, h]

theorem step_nonneg {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (z : Sign) :
    0 ≤ (1 + θ * signVal z) / 2 := by
  have h : signVal z = 1 ∨ signVal z = -1 := eq_or_eq_neg_of_abs_eq (signVal_abs z)
  rcases h with h | h <;> rw [h] <;> linarith

theorem sum_step (θ : ℝ) (s : Sign) : ∑ z : Sign, (1 + θ * signVal (s * z)) / 2 = 1 := by
  rw [show (Finset.univ : Finset Sign) = {1, -1} by decide, Finset.sum_pair (by decide)]
  rcases Int.units_eq_one_or s with h | h <;> simp [signVal, h] <;> ring

theorem chain_nonneg {m : ℕ} {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (H : Table m) (w y : Word m) :
    0 ≤ chain θ H w y := by
  rw [chain, Matrix.of_apply]
  refine Finset.sum_nonneg fun z _ => ?_
  split_ifs
  · exact step_nonneg h0 h1 _
  · exact le_rfl

theorem chain_row_sum {m : ℕ} (θ : ℝ) (H : Table m) (w : Word m) : ∑ y, chain θ H w y = 1 := by
  simp only [chain, Matrix.of_apply]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact sum_step θ (H w)

theorem chain_pow_nonneg {m : ℕ} {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (H : Table m) (t : ℕ) :
    ∀ w y : Word m, 0 ≤ (chain θ H ^ t) w y := by
  induction t with
  | zero =>
    intro w y
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ t ih =>
    intro w y
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (ih w z) (chain_nonneg h0 h1 H z y)

theorem chain_pow_row_sum {m : ℕ} (θ : ℝ) (H : Table m) (t : ℕ) (w : Word m) :
    ∑ y, (chain θ H ^ t) w y = 1 := by
  induction t with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    simp only [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, chain_row_sum, mul_one, ih]

theorem chain_pow_mem {m : ℕ} {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (H : Table m) (t : ℕ)
    (w y : Word m) : 0 ≤ (chain θ H ^ t) w y ∧ (chain θ H ^ t) w y ≤ 1 := by
  refine ⟨chain_pow_nonneg h0 h1 H t w y, ?_⟩
  rw [← chain_pow_row_sum θ H t w]
  exact Finset.single_le_sum (fun z _ => chain_pow_nonneg h0 h1 H t w z) (Finset.mem_univ y)

theorem wordLaw_eq {m : ℕ} (θ : ℝ) (H : Table m) (t : ℕ) (y : Word m) :
    wordLaw θ H t y = ∑ w, (1 / 2) ^ m * (chain θ H ^ t) w y := rfl

theorem wordLaw_sum {m : ℕ} (θ : ℝ) (H : Table m) (t : ℕ) : ∑ y, wordLaw θ H t y = 1 := by
  simp only [wordLaw_eq]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, chain_pow_row_sum, mul_one]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, show Fintype.card Sign = 2 by decide,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [← mul_pow]
  norm_num

theorem wordLaw_mem {m : ℕ} {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (H : Table m) (t : ℕ) (y : Word m) :
    0 ≤ wordLaw θ H t y ∧ wordLaw θ H t y ≤ 1 := by
  have h : ∀ y, 0 ≤ wordLaw θ H t y := fun y => by
    rw [wordLaw_eq]
    exact Finset.sum_nonneg fun w _ => mul_nonneg (by positivity) (chain_pow_nonneg h0 h1 H t w y)
  refine ⟨h y, ?_⟩
  rw [← wordLaw_sum θ H t]
  exact Finset.single_le_sum (fun z _ => h z) (Finset.mem_univ y)

end DetectionPrecedesProfit
