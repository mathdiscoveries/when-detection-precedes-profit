/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Limits for the witnesses

General facts on real sequences that `Sanity` uses to give sequences in each range.
-/

@[expose] public section

namespace DetectionPrecedesProfit.Sanity

open Filter Topology

theorem half_pos' : (0 : ℝ) < 1 / 2 := by norm_num

theorem half_lt_one' : (1 / 2 : ℝ) < 1 := by norm_num

theorem sqrt_eq (m : ℕ) : √((2 : ℝ) ^ m) = (2 : ℝ) ^ ((m : ℝ) * (1 / 2)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast 2 m, ← Real.rpow_mul (by norm_num)]

theorem tendsto_two_rpow {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m : ℕ => (2 : ℝ) ^ ((m : ℝ) * a)) atTop atTop := by
  have h : ∀ m : ℕ, (2 : ℝ) ^ ((m : ℝ) * a) = ((2 : ℝ) ^ a) ^ m := fun m => by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  simp only [h]
  exact tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num) ha)

theorem tendsto_floor_ratio {f g : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    {l : Filter ℝ} (h : Tendsto (fun m => f m / g m) atTop l)
    (hl : Tendsto (fun x : ℝ × ℝ => x.1 * x.2) (𝓝 1 ×ˢ l) l) :
    Tendsto (fun m => (⌊f m⌋₊ : ℝ) / g m) atTop l := by
  have h1 : Tendsto (fun m => (⌊f m⌋₊ : ℝ) / f m) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp hf
  refine (hl.comp (h1.prodMk h)).congr' ?_
  filter_upwards [hf.eventually_gt_atTop 0] with m hm
  simp only [Function.comp_apply]
  rw [div_mul_div_cancel₀ hm.ne']

theorem one_mul_nhds (a : ℝ) : Tendsto (fun x : ℝ × ℝ => x.1 * x.2) (𝓝 1 ×ˢ 𝓝 a) (𝓝 a) := by
  have := (tendsto_fst (f := 𝓝 (1 : ℝ)) (g := 𝓝 a)).mul (tendsto_snd (f := 𝓝 (1 : ℝ)) (g := 𝓝 a))
  rwa [one_mul] at this

theorem one_mul_atTop :
    Tendsto (fun x : ℝ × ℝ => x.1 * x.2) (𝓝 1 ×ˢ atTop) atTop :=
  (tendsto_fst (f := 𝓝 (1 : ℝ)) (g := atTop)).pos_mul_atTop one_pos tendsto_snd

end DetectionPrecedesProfit.Sanity
