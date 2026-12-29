/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Short
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Records and strings

A record of `m + n` signs is a string of length `m + n`. This file expresses the means under the
hidden-table law as sums over walks, and proves `model_spec`.
-/

@[expose] public section

namespace DetectionPrecedesProfit

open MeasureTheory Filter Topology

variable {m n : ℕ} {θ : ℝ}

/-- The record that consists of the first `m + n` signs of a string. -/
def rst (m n : ℕ) (s : Str) : Record m n := fun i => s i.val

theorem rst_ext (x : Record m n) : rst m n (ext x) = x := by
  funext i
  rw [rst, ext, dite_eq_left i.isLt]

theorem ext_rst (s : Str) {i : ℕ} (hi : i < m + n) : ext (rst m n s) i = s i := by
  rw [ext, dite_eq_left hi]; rfl

theorem context_eq (x : Record m n) (t : Fin n) : context x t = win m (ext x) t := by
  funext i
  rw [win, ext, dite_eq_left (by omega)]; rfl

theorem tick_eq (x : Record m n) (t : Fin n) : tick x t = ext x (m + t) := by
  rw [ext, dite_eq_left (by omega)]; rfl

theorem start_eq (x : Record m n) : start x = win m (ext x) 0 := by
  funext i
  rw [win, ext, dite_eq_left (by omega)]
  exact congrArg x (Fin.ext (by simp))

theorem tableProb_eq (H : Table m) (x : Record m n) :
    tableProb θ H x = unif m (win m (ext x) 0) * wt θ H (ext x) 0 n := by
  rw [tableProb, unif, wt, ← Finset.range_eq_Ico,
    ← Fin.prod_univ_eq_prod_range fun t => pr θ (H (win m (ext x) t) * ext x (m + t))]
  congr 1
  exact Finset.prod_congr rfl fun t _ => by rw [context_eq, tick_eq, pr]

theorem mean_table (H : Table m) (f : Str → ℝ) :
    mean (tableProb θ H) (fun x : Record m n => f (ext x)) = EW θ H (unif m) n f := by
  simp only [mean, tableProb_eq]; rfl

theorem mean_hidden_eq (F : Record m n → ℝ) :
    mean (hiddenProb θ m n) F = tableMean fun H : Table m => mean (tableProb θ H) F := by
  simp only [mean, hiddenProb, tm_sum, tm_mul_right]

/-- A mean under `P_θ` is a sum over walks, averaged over the table. -/
theorem mean_hidden (f : Str → ℝ) :
    mean (hiddenProb θ m n) (fun x : Record m n => f (ext x)) =
      tableMean fun H : Table m => EW θ H (unif m) n f := by
  rw [mean_hidden_eq]
  exact tm_congr fun H => mean_table H f

theorem prob_eq_mean (P : Record m n → ℝ) (A : Set (Record m n)) :
    prob P A = mean P fun x => ind (x ∈ A) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  beta_reduce
  by_cases h : x ∈ A
  · rw [Set.indicator_of_mem h, ind_true h, mul_one]
  · rw [Set.indicator_of_notMem h, ind_false h, mul_zero]

theorem mean_mono {P F G : Record m n → ℝ} (hP : ∀ x, 0 ≤ P x) (h : ∀ x, F x ≤ G x) :
    mean P F ≤ mean P G := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hP x)

theorem mean_nonneg {P F : Record m n → ℝ} (hP : ∀ x, 0 ≤ P x) (h : ∀ x, 0 ≤ F x) :
    0 ≤ mean P F := Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (h x)

theorem mean_add (P F G : Record m n → ℝ) :
    mean P (fun x => F x + G x) = mean P F + mean P G := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_sub (P F G : Record m n → ℝ) :
    mean P (fun x => F x - G x) = mean P F - mean P G := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_mul_left (P F : Record m n → ℝ) (a : ℝ) :
    mean P (fun x => a * F x) = a * mean P F := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem tableProb_nonneg (h0 : 0 < θ) (h1 : θ < 1) (H : Table m) (x : Record m n) :
    0 ≤ tableProb θ H x := by
  rw [tableProb_eq]
  exact mul_nonneg (unif_nonneg _) (wt_nonneg h0 h1 H _ _ _)

theorem hiddenProb_nonneg (h0 : 0 < θ) (h1 : θ < 1) (x : Record m n) : 0 ≤ hiddenProb θ m n x :=
  tm_nonneg fun H => tableProb_nonneg h0 h1 H x

theorem tm_pos {F : Table m → ℝ} (h : ∀ H, 0 < F H) : 0 < tableMean F :=
  div_pos (Finset.sum_pos (fun H _ => h H) ⟨fun _ => 1, Finset.mem_univ _⟩) card_table_pos

theorem hiddenProb_pos (h0 : 0 < θ) (h1 : θ < 1) (x : Record m n) : 0 < hiddenProb θ m n x := by
  refine tm_pos fun H => ?_
  rw [tableProb_eq, unif]
  exact mul_pos (by positivity) (Finset.prod_pos fun _ _ => pr_pos h0 h1 _)

theorem mean_hidden_const (a : ℝ) : mean (hiddenProb θ m n) (fun _ => a) = a := by
  have h := mean_hidden (θ := θ) (m := m) (n := n) fun _ => a * 1
  rw [tm_congr fun H => EW_mul_left H (unif m) n a fun _ => 1] at h
  simpa only [EW_one, sum_unif, mul_one, tm_const] using h

theorem mean_const_one (P : Record m n → ℝ) : mean P (fun _ => 1) = ∑ x, P x := by
  simp only [mean, mul_one]

theorem sum_hiddenProb : ∑ x, hiddenProb θ m n x = 1 := by
  rw [← mean_const_one, mean_hidden_const]

theorem fairProb_nonneg (x : Record m n) : 0 ≤ fairProb m n x := by rw [fairProb]; positivity

theorem sum_fairProb : ∑ x, fairProb m n x = 1 := by
  simp only [fairProb, Finset.sum_const, Finset.card_univ, card_strings, nsmul_eq_mul]
  push_cast
  rw [mul_comm, half_pow_mul]

/-- The noises of a walk are independent, for a given table and first word. -/
theorem EW_noise (H : Table m) (w : Word m) (e : ℕ → Sign) (n : ℕ) :
    EW θ H (unif m) n (fun s => ind (win m s 0 = w ∧ ∀ t < n, H (win m s t) * s (m + t) = e t)) =
      (1 / 2) ^ m * ∏ t ∈ Finset.range n, pr θ (e t) := by
  induction n with
  | zero =>
    have : ∀ s : Str, ind (win m s 0 = w ∧ ∀ t < 0, H (win m s t) * s (m + t) = e t) =
        ind (win m s 0 = w) := fun s => congrArg ind (propext (by simp))
    simp only [this, EW_ind_win, pow_zero, Matrix.vecMul_one, unif, Finset.range_zero,
      Finset.prod_empty, mul_one]
  | succ n ih =>
    rw [EW_succ, Finset.prod_range_succ, ← mul_assoc, ← ih, ← EW_mul_right]
    refine EW_congr H _ fun s => ?_
    have h1 : ∀ z : Sign, ind (win m (Function.update s (m + n) z) 0 = w ∧ ∀ t < n + 1,
        H (win m (Function.update s (m + n) z) t) * Function.update s (m + n) z (m + t) = e t) =
        ind (win m s 0 = w ∧ ∀ t < n, H (win m s t) * s (m + t) = e t) *
          if z = H (win m s n) * e n then 1 else 0 := by
      intro z
      have h2 : (H (win m s n) * z = e n) ↔ z = H (win m s n) * e n := by
        rcases Int.units_eq_one_or (H (win m s n)) with h | h <;> rw [h] <;> simp [neg_eq_iff_eq_neg]
      have h3 : (win m (Function.update s (m + n) z) 0 = w ∧ ∀ t < n + 1,
          H (win m (Function.update s (m + n) z) t) * Function.update s (m + n) z (m + t) = e t) ↔
          (win m s 0 = w ∧ ∀ t < n, H (win m s t) * s (m + t) = e t) ∧
            z = H (win m s n) * e n := by
        rw [Nat.forall_lt_succ_right, win_update (by omega), win_update (by omega),
          Function.update_self, h2, and_assoc]
        refine and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun t =>
          imp_congr_right fun ht => ?_
        rw [win_update (by omega), Function.update_of_ne (by omega)]
      rw [h3, ind_and]
      congr 1
      split_ifs with h4
      · exact ind_true h4
      · exact ind_false h4
    simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← mul_assoc, Int.units_mul_self, one_mul, mul_comm]

/-- **The model.** Let `0 < θ < 1`.
1. Given the table `H`, the initial word and the noises `H (context x t) * tick x t` have the joint
   law of `m` fair signs and `n` signs of mean `θ`, all independent. This law does not depend on
   `H`, so the initial word and the noises are independent of the table.
2. The laws `P_0` and `P_θ` are probability distributions on records. -/
theorem model_spec (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (m n : ℕ) :
    (∀ (H : Table m) (w : Word m) (e : Fin n → Sign),
      prob (tableProb θ H)
          {x : Record m n | start x = w ∧ ∀ t, H (context x t) * tick x t = e t} =
        (1 / 2) ^ m * ∏ t : Fin n, (1 + θ * signVal (e t)) / 2) ∧
    ((∀ x, 0 ≤ fairProb m n x) ∧ ∑ x, fairProb m n x = 1) ∧
    ((∀ x, 0 ≤ hiddenProb θ m n x) ∧ ∑ x, hiddenProb θ m n x = 1) := by
  refine ⟨fun H w e => ?_, ⟨fairProb_nonneg, sum_fairProb⟩, ⟨hiddenProb_nonneg h0 h1,
    sum_hiddenProb⟩⟩
  have h := EW_noise (θ := θ) H w (fun t => if h : t < n then e ⟨t, h⟩ else 1) n
  rw [← Fin.prod_univ_eq_prod_range fun t => pr θ (if h : t < n then e ⟨t, h⟩ else 1)] at h
  rw [prob_eq_mean]
  refine Eq.trans ?_ (h.trans (congrArg _ (Finset.prod_congr rfl fun t _ => by
    rw [dite_eq_left t.isLt, pr])))
  rw [← mean_table]
  refine Finset.sum_congr rfl fun x _ => congrArg _ (congrArg ind (propext ?_))
  rw [Set.mem_ofPred_eq, start_eq]
  refine and_congr_right fun _ => ⟨fun h t ht => ?_, fun h t => ?_⟩
  · rw [dite_eq_left ht, ← h ⟨t, ht⟩, context_eq, tick_eq]
  · have := h t t.isLt
    rwa [dite_eq_left t.isLt, ← tick_eq, ← context_eq] at this

end DetectionPrecedesProfit
