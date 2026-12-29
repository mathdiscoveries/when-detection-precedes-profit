/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The constants

The closed form of `g_j`, the existence of `k`, the recursion for `M_r`, and the relation between
`load` and `profitScale`.
-/

@[expose] public section

namespace DetectionPrecedesProfit

open Filter Topology

/-! ## The gains `g_j` and the threshold `k` -/

theorem edge_eq {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (j : ℕ) :
    edge θ j = θ * (((1 + θ) ^ j - (1 - θ) ^ j) / ((1 + θ) ^ j + (1 - θ) ^ j)) := by
  have hp : 0 < 1 + θ := by linarith
  have hm : 0 < 1 - θ := by linarith
  have hE : 0 < Real.exp ((j : ℝ) * Real.artanh θ) := Real.exp_pos _
  have hsq : Real.exp ((j : ℝ) * Real.artanh θ) ^ 2 * (1 - θ) ^ j = (1 + θ) ^ j := by
    rw [Real.exp_nat_mul, Real.exp_artanh ⟨by linarith, h1⟩, ← pow_mul, mul_comm j 2, pow_mul,
      Real.sq_sqrt (by positivity), div_pow, div_mul_cancel₀ _ (by positivity)]
  have hA : 0 < (1 + θ) ^ j := by positivity
  have hB : 0 < (1 - θ) ^ j := by positivity
  rw [edge, Real.tanh_eq, Real.exp_neg]
  congr 1
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  linear_combination 2 * hsq

theorem edge_one {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : edge θ 1 = θ ^ 2 := by
  rw [edge_eq h0 h1]
  field_simp
  ring

/-- With `x = (1 - θ) / (1 + θ) < 1` the closed form is `θ (1 - x ^ j) / (1 + x ^ j)`. -/
theorem tendsto_edge {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : Tendsto (edge θ) atTop (𝓝 θ) := by
  have hp : 0 < 1 + θ := by linarith
  have hm : 0 < 1 - θ := by linarith
  have hx : Tendsto (fun j : ℕ => ((1 - θ) / (1 + θ)) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by rw [div_lt_one hp]; linarith)
  have h : Tendsto (fun j : ℕ => θ * ((1 - ((1 - θ) / (1 + θ)) ^ j) /
      (1 + ((1 - θ) / (1 + θ)) ^ j))) atTop (𝓝 (θ * ((1 - 0) / (1 + 0)))) :=
    ((tendsto_const_nhds.sub hx).div (tendsto_const_nhds.add hx) (by norm_num)).const_mul θ
  rw [show θ * ((1 - 0) / (1 + 0)) = θ by norm_num] at h
  refine h.congr fun j => ?_
  rw [edge_eq h0 h1, div_pow]
  have hA : 0 < (1 + θ) ^ j := by positivity
  have hB : 0 < (1 - θ) ^ j := by positivity
  congr 1
  field_simp

theorem threshold_isLeast {θ c : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hc : c < θ) :
    IsLeast {j : ℕ | 1 ≤ j ∧ c < edge θ j} (threshold θ c) := by
  have hne : {j : ℕ | 1 ≤ j ∧ c < edge θ j}.Nonempty := by
    obtain ⟨j, hj⟩ :=
      ((eventually_ge_atTop 1).and ((tendsto_edge h0 h1).eventually_const_lt hc)).exists
    exact ⟨j, hj⟩
  exact ⟨Nat.sInf_mem hne, fun j hj => Nat.sInf_le hj⟩

/-! ## The moments `M_r` -/

theorem agreeProb_lt_one {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) {r : ℕ} (hr : 2 ≤ r) :
    agreeProb θ r < 1 := by
  have a : ((1 + θ) / 2) ^ r < (1 + θ) / 2 :=
    pow_lt_self_of_lt_one₀ (by linarith) (by linarith) (by omega)
  have b : ((1 - θ) / 2) ^ r < (1 - θ) / 2 :=
    pow_lt_self_of_lt_one₀ (by linarith) (by linarith) (by omega)
  rw [agreeProb, add_div, ← div_pow, ← div_pow]
  linarith

/-- The recursion does not depend on the number of steps once that number is at least `r`. -/
theorem momentStep_eq (θ : ℝ) (r : ℕ) : ∀ s, r ≤ s → momentStep θ s r = limitMoment θ r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro s hs
    rcases Nat.lt_or_ge r 2 with h | h
    · have hle : r ≤ 1 := by omega
      have e : ∀ s, momentStep θ s r = 1 := by
        intro s
        cases s with
        | zero => rfl
        | succ s => rw [momentStep, ite_eq_left hle]
      rw [limitMoment, e, e]
    · obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
      rw [limitMoment, momentStep, momentStep, ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      rw [ih j hj.2 s (by omega), ih j hj.2 q (by omega), ih (q + 1 - j) (by omega) s (by omega),
        ih (q + 1 - j) (by omega) q (by omega)]

theorem limitMoment_zero (θ : ℝ) : limitMoment θ 0 = 1 := rfl

theorem limitMoment_one (θ : ℝ) : limitMoment θ 1 = 1 := by
  rw [limitMoment, momentStep, ite_eq_left le_rfl]

theorem limitMoment_rec (θ : ℝ) {r : ℕ} (hr : 2 ≤ r) :
    limitMoment θ r =
      (∑ j ∈ Finset.Ico 1 r, (r.choose j : ℝ) * halfAgree θ j * halfAgree θ (r - j) *
        limitMoment θ j * limitMoment θ (r - j)) / (1 - 2 * halfAgree θ r) := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  rw [limitMoment, momentStep, ite_eq_right (by omega)]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  rw [momentStep_eq θ j q (by omega), momentStep_eq θ (q + 1 - j) q (by omega)]

/-- **The constants.** Let `0 < θ < 1` and `c < θ`.
1. `threshold θ c` is the least `j ≥ 1` with `g_j > c`.
2. `g_1 = θ ^ 2`, and `g_j` has a closed form without `tanh`.
3. `limitMoment θ` satisfies the recursion that defines `M_r`, whose denominators are positive. -/
theorem constants_spec (θ c : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (hc : c < θ) :
    IsLeast {j : ℕ | 1 ≤ j ∧ c < edge θ j} (threshold θ c) ∧
    edge θ 1 = θ ^ 2 ∧
    (∀ j, edge θ j = θ * (((1 + θ) ^ j - (1 - θ) ^ j) / ((1 + θ) ^ j + (1 - θ) ^ j))) ∧
    limitMoment θ 0 = 1 ∧ limitMoment θ 1 = 1 ∧
    ∀ r, 2 ≤ r → 0 < 1 - 2 * halfAgree θ r ∧
      limitMoment θ r =
        (∑ j ∈ Finset.Ico 1 r, (r.choose j : ℝ) * halfAgree θ j * halfAgree θ (r - j) *
          limitMoment θ j * limitMoment θ (r - j)) / (1 - 2 * halfAgree θ r) := by
  refine ⟨threshold_isLeast h0 h1 hc, edge_one h0 h1, edge_eq h0 h1, limitMoment_zero θ,
    limitMoment_one θ, fun r hr => ⟨?_, limitMoment_rec θ hr⟩⟩
  have := agreeProb_lt_one h0 h1 hr
  rw [halfAgree]
  linarith

/-! ## The scales -/

theorem profitScale_pos (θ c : ℝ) (m : ℕ) : 0 < profitScale θ c m :=
  Real.rpow_pos_of_pos (by positivity) _

theorem profitScale_pow (θ c : ℝ) (m : ℕ) :
    profitScale θ c m ^ (threshold θ c + 1) = ((2 : ℝ) ^ m) ^ threshold θ c := by
  have hk : (0 : ℝ) < (threshold θ c : ℝ) + 1 := by positivity
  rw [profitScale, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast _ (threshold θ c)]
  congr 1
  push_cast
  field_simp
  ring

theorem load_eq (θ c : ℝ) (m n : ℕ) :
    load θ c m n = ((n : ℝ) / profitScale θ c m) ^ (threshold θ c + 1) := by
  rw [load, div_pow, profitScale_pow]

end DetectionPrecedesProfit
