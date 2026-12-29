/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.PerTable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The counts after averaging over the table

This file averages the error terms of `PerTable` over the table and shows that they tend to `0` as
`m → ∞`. The record lengths are `n ≤ m (2 w) ^ m`, where `w > 0` and `w ^ (k + 2) = 1 / 2`, so that
`(2 w) ^ m` is the scale `N ^ (1 - 1 / (k + 2))`. `CountLimits` uses these limits.
-/

@[expose] public section

namespace DetectionPrecedesProfit

open Filter Topology

variable {θ : ℝ}

/-! ## Rates -/

theorem Sub.natPow (j : ℕ) : Sub fun m => (m : ℝ) ^ j := Sub.nat.pow j

theorem Small.congr {f g : ℕ → ℝ} (hg : Small g) (h : ∀ m, f m = g m) : Small f := by
  rwa [show f = g from funext h]

theorem Small.le {f g : ℕ → ℝ} (hg : Small g) (h0 : ∀ m, 0 ≤ f m) (h : ∀ m, f m ≤ g m) : Small f :=
  hg.mono (Eventually.of_forall fun m => by rw [abs_of_nonneg (h0 m)]; exact h m)

theorem Small.powSucc {f : ℕ → ℝ} (hf : Small f) (j : ℕ) : Small fun m => f m ^ (j + 1) :=
  ((hf.sub.pow j).mul_small hf).congr fun m => pow_succ (f m) j

theorem Small.const_mul {f : ℕ → ℝ} (hf : Small f) (a : ℝ) : Small fun m => a * f m :=
  (Sub.const a).mul_small hf

/-- The error of the first-moment bound, with the short returns averaged. -/
theorem small_errB (θ : ℝ) (j : ℕ) {T : ℕ → ℕ} {U η r : ℕ → ℝ} (hT : Sub fun m => (T m : ℝ))
    (hU : Small U) (hη : Small η) (hUη : Small fun m => 2 ^ m * U m * η m) (hr : Sub r) :
    Small fun m => errB θ m (T m) j (U m) (η m) (r m) := by
  have a : Sub fun m => (j + 1) * (η m + T m * (1 / (1 - qq θ))) ^ j :=
    (Sub.const (j + 1)).mul ((hη.sub.add (hT.mul (Sub.const _))).pow j)
  have b : Small fun m => η m * r m + ((2 * (T m : ℝ)) * (2 ^ m * U m * η m) +
      (2 * (T m : ℝ)) * (U m * r m)) :=
    (hη.mul_sub hr).add ((((Sub.const 2).mul hT).mul_small hUη).add
      (((Sub.const 2).mul hT).mul_small (hU.mul_sub hr)))
  refine (a.mul_small b).congr fun m => ?_
  rw [errB]; ring

theorem tm_errB (θ : ℝ) (m T j : ℕ) (U η : ℝ) (f : Table m → ℝ) :
    (tableMean fun H => errB θ m T j U η (f H)) = errB θ m T j U η (tableMean f) := by
  simp only [errB, tm_mul_left, tm_add, tm_const]

theorem tm_retS_le (h0 : 0 < θ) (h1 : θ < 1) (m T : ℕ) :
    (tableMean fun H : Table m => retS θ H T) ≤ T * cUni T 0 * (1 / (1 - qq θ)) := by
  have hq := one_sub_qq_pos h1
  have e : ∀ H : Table m, retS θ H T = (∑ y, ret θ H T y) * (1 / (1 - qq θ)) := fun H => by
    rw [retS, ← Finset.sum_div, mul_one_div]
  rw [tm_congr e, tm_mul_right]
  exact mul_le_mul_of_nonneg_right (tm_sum_ret_le h0 h1 T) (by positivity)

theorem tm_goodE (θ : ℝ) (k m T W : ℕ) (X U D η Lb : ℝ) (f g : Table m → ℝ) :
    (tableMean fun H => goodE θ k m T W X U D η Lb (f H) (g H)) =
      goodE θ k m T W X U D η Lb (tableMean f) (tableMean g) := by
  simp only [goodE, tm_add, tm_mul_left, tm_const, tm_errB]

/-! ## The approximation of the long law by the short law -/

/-- The bound for the distance between the normalized power sums and `M_{k+2}`. -/
noncomputable def delE (θ : ℝ) (k T R : ℕ) (e₁ U D : ℝ) {m : ℕ} (H : Table m) : ℝ :=
  |powMean (shortLaw θ H) (k + 2) - limitMoment θ (k + 2)| +
    ((k + 1 : ℕ) + 1) * (2 ^ m * (2 * U)) ^ (k + 1) *
      (ind (Flat θ R e₁ H) * ∑ y, |wordLaw θ H T y - shortLaw θ H y| + 2 ^ m * D)

theorem delE_nonneg {k T R m : ℕ} {e₁ U D : ℝ} (hU : 0 ≤ U) (hD : 0 ≤ D) (H : Table m) :
    0 ≤ delE θ k T R e₁ U D H := by
  have : 0 ≤ ind (Flat θ R e₁ H) * ∑ y, |wordLaw θ H T y - shortLaw θ H y| :=
    mul_nonneg (ind_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  unfold delE; positivity

theorem delE_spec (h0 : 0 < θ) (h1 : θ < 1) {k T R m : ℕ} {e₁ U D : ℝ} {H : Table m} (hD : 0 ≤ D)
    (hDU : D ≤ U) (hF : Flat θ R e₁ H) (hu : ∀ t y, wordLaw θ H t y ≤ U) :
    powMean (hiE θ H T D) (k + 2) ≤ limitMoment θ (k + 2) + delE θ k T R e₁ U D H ∧
      limitMoment θ (k + 2) - delE θ k T R e₁ U D H ≤ powMean (loE θ H T D) (k + 2) := by
  have hν := fun y => (wordLaw_mem h0 h1 H T y).1
  have hμ : ∀ y, 0 ≤ shortLaw θ H y := fun y => (wordLaw_mem h0 h1 H (m / 8) y).1
  have hU : 0 ≤ U := hD.trans hDU
  have key : ∀ u : Word m → ℝ, (∀ y, |u y| ≤ 2 * U) →
      (∀ y, |u y - shortLaw θ H y| ≤ |wordLaw θ H T y - shortLaw θ H y| + D) →
      |powMean u (k + 2) - limitMoment θ (k + 2)| ≤ delE θ k T R e₁ U D H := by
    intro u hu1 hu2
    have a := powMean_sub_le hu1 (v := shortLaw θ H) (fun y => by
      rw [abs_of_nonneg (hμ y)]; exact (hu (m / 8) y).trans (by linarith)) (k + 1)
    have b : ∑ y, |u y - shortLaw θ H y| ≤
        ind (Flat θ R e₁ H) * ∑ y, |wordLaw θ H T y - shortLaw θ H y| + 2 ^ m * D := by
      rw [ind_true hF, one_mul]
      refine (Finset.sum_le_sum fun y _ => hu2 y).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib]; simp
    have c := abs_sub_le (powMean u (k + 2)) (powMean (shortLaw θ H) (k + 2))
      (limitMoment θ (k + 2))
    have d := a.trans (mul_le_mul_of_nonneg_left b (by positivity))
    unfold delE
    have e : k + 1 + 1 = k + 2 := rfl
    rw [e] at d
    linarith
  constructor
  · have := key (hiE θ H T D) (fun y => by
      rw [hiE, abs_of_nonneg (add_nonneg (hν y) hD)]; linarith [hu T y]) fun y => by
      rw [hiE, show wordLaw θ H T y + D - shortLaw θ H y =
        (wordLaw θ H T y - shortLaw θ H y) + D by ring]
      exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hD])
    linarith [(abs_le.1 this).2]
  · have := key (loE θ H T D) (fun y => by
      rw [loE, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [hu T y]) (by linarith)) fun y => by
      have h := abs_max_sub_max_le_abs (wordLaw θ H T y - D) (shortLaw θ H y) 0
      have h2 : max (shortLaw θ H y) 0 = shortLaw θ H y := max_eq_left (hμ y)
      rw [h2] at h
      rw [loE]
      refine h.trans ?_
      rw [show wordLaw θ H T y - D - shortLaw θ H y =
        (wordLaw θ H T y - shortLaw θ H y) - D by ring]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hD])
    linarith [(abs_le.1 this).1]

theorem tm_delE (θ : ℝ) (k T R m : ℕ) (e₁ U D : ℝ) :
    (tableMean fun H : Table m => delE θ k T R e₁ U D H) =
      (tableMean fun H : Table m => |powMean (shortLaw θ H) (k + 2) - limitMoment θ (k + 2)|) +
      ((k + 1 : ℕ) + 1) * (2 ^ m * (2 * U)) ^ (k + 1) * ((tableMean fun H : Table m =>
        ind (Flat θ R e₁ H) * ∑ y, |wordLaw θ H T y - shortLaw θ H y|) + 2 ^ m * D) := by
  simp only [delE, tm_add, tm_mul_left, tm_const]

/-! ## The choice of the rates -/

/-- The base `2 w` of the scale lies between `1` and `2`. -/
theorem rate_mem {k : ℕ} {w : ℝ} (hw0 : 0 < w) (hw : w ^ (k + 2) = 1 / 2) : 1 / 2 ≤ w ∧ w < 1 := by
  have h1 : w < 1 := by
    by_contra h
    have := one_le_pow₀ (not_lt.1 h) (n := k + 2)
    rw [hw] at this; norm_num at this
  exact ⟨by rw [← hw]; exact pow_le_of_le_one hw0.le h1.le (by omega), h1⟩

theorem ldk_le {k m n : ℕ} {w : ℝ} (hw : w ^ (k + 2) = 1 / 2)
    (hn : (n : ℝ) ≤ m * (2 * w) ^ m) : ldk k m n ≤ (m : ℝ) ^ (k + 2) := by
  have hN : (0 : ℝ) < ((2 : ℝ) ^ m) ^ (k + 1) := by positivity
  rw [ldk, div_le_iff₀ hN]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg n) hn _).trans (le_of_eq ?_)
  have : (w ^ m) ^ (k + 2) = (1 / 2) ^ m := by rw [← pow_mul, mul_comm m, pow_mul, hw]
  calc _ = (m : ℝ) ^ (k + 2) * (((2 : ℝ) ^ m) ^ (k + 2) * (w ^ m) ^ (k + 2)) := by
        rw [mul_pow, mul_pow, mul_pow]
    _ = (m : ℝ) ^ (k + 2) * (((2 : ℝ) ^ m) ^ (k + 1) * ((1 / 2) ^ m * 2 ^ m)) := by rw [this]; ring
    _ = _ := by rw [half_pow_mul, mul_one]

section rates

variable {k : ℕ} {w e : ℝ} (hw0 : 0 < w) (hw : w ^ (k + 2) = 1 / 2) (he : 1 < e)
  (hs : Small fun m => w ^ m * (e ^ m) ^ (k + 3))
include hw0 he hs

/-- The rate that is left after losing up to `k + 3` factors `e ^ m`. -/
theorem small_we (j : ℕ) (hj : j ≤ k + 3) : Small fun m => w ^ m * (e ^ m) ^ j :=
  hs.le (fun m => by positivity) fun m =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ he.le) hj) (by positivity)

theorem small_eta : Small fun m : ℕ => 2 * m * (w * e) ^ m :=
  (((Sub.const 2).mul Sub.nat).mul_small (small_we hw0 he hs 1 (by omega))).congr fun m => by
    rw [mul_pow, pow_one]

include hw

theorem small_U : Small fun m : ℕ => (e / 2) ^ m :=
  (small_we hw0 he hs 1 (by omega)).le (fun m => by positivity) fun m => by
    rw [pow_one, ← mul_pow]
    have := (rate_mem hw0 hw).1
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) m

omit hw in
theorem small_Ueta : Small fun m : ℕ => 2 ^ m * (e / 2) ^ m * (2 * m * (w * e) ^ m) :=
  (((Sub.const 2).mul Sub.nat).mul_small (small_we hw0 he hs 2 (by omega))).congr fun m => by
    rw [← mul_pow, mul_div_cancel₀ _ (two_ne_zero), mul_pow]; ring

omit hw0 he hs in
theorem pow_rate (m : ℕ) : (w ^ m) ^ (k + 2) * 2 ^ m = 1 := by
  rw [← pow_mul, mul_comm m, pow_mul, hw, half_pow_mul]

omit hw0 he in
theorem small_etaPow : Small fun m : ℕ => 2 ^ m * (2 * m * (w * e) ^ m) ^ (k + 3) :=
  ((((Sub.const 2).mul Sub.nat).pow (k + 3)).mul_small hs).congr fun m => by
    calc _ = (2 * (m : ℝ)) ^ (k + 3) * (((w ^ m) ^ (k + 2) * 2 ^ m) * w ^ m * (e ^ m) ^ (k + 3)) := by
          rw [mul_pow, mul_pow w e m, mul_pow (w ^ m), pow_succ (w ^ m)]; ring
      _ = _ := by rw [pow_rate hw, one_mul]

omit he hs in
theorem small_err₁ : Small fun m : ℕ =>
    err₁ k m (m ^ (k + 4)) (m * (2 * w) ^ m) (((1 / 2) ^ (2 * k + 9)) ^ m) := by
  have hw1 := (rate_mem hw0 hw).2
  have hp : Sub fun m : ℕ => 2 * ((m : ℝ) ^ (k + 3) * ((m : ℝ) ^ (k + 4)) ^ (k + 2)) :=
    (Sub.const 2).mul ((Sub.natPow _).mul ((Sub.natPow _).pow _))
  refine (hp.mul_small (Small.geom (r := 1 / 2) (by norm_num) (by norm_num))).le
    (fun m => by unfold err₁; positivity) fun m => ?_
  have e : err₁ k m (m ^ (k + 4)) (m * (2 * w) ^ m) (((1 / 2) ^ (2 * k + 9)) ^ m) =
      2 * ((m : ℝ) ^ (k + 3) * ((m : ℝ) ^ (k + 4)) ^ (k + 2)) *
        (4 * (2 * w) ^ (k + 3) * (1 / 2) ^ (2 * k + 9)) ^ m := by
    have a1 : ((2 * w) ^ (k + 3)) ^ m = ((2 * w) ^ m) ^ (k + 3) :=
      pow_right_comm _ _ _
    have a2 : (4 : ℝ) ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
    rw [mul_pow (4 * (2 * w) ^ (k + 3)), mul_pow 4, a1, a2, err₁]
    generalize (2 * w) ^ m = q
    push_cast; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m) (by positivity)
  calc _ ≤ 4 * (2 : ℝ) ^ (k + 3) * (1 / 2) ^ (2 * k + 9) := by gcongr; linarith
    _ = 4 * ((2 : ℝ) ^ (k + 3) * (1 / 2) ^ (k + 3)) * (1 / 2) ^ (k + 6) := by ring
    _ = 4 * (1 / 2) ^ (k + 6) := by rw [← mul_pow]; norm_num
    _ ≤ 4 * (1 / 2) ^ 3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)
    _ = _ := by norm_num

theorem small_err₂ : Small fun m : ℕ => err₂ k m (m ^ (k + 4)) (m * (2 * w) ^ m)
    (((1 / 2) ^ (2 * k + 9)) ^ m) (2 * m * (w * e) ^ m) := by
  have hw1 := (rate_mem hw0 hw).2
  have hp : Sub fun m : ℕ => 12 * ((m : ℝ) ^ (2 * k + 5) * ((m : ℝ) ^ (k + 4)) ^ (2 * (k + 2))) :=
    (Sub.const 12).mul ((Sub.natPow _).mul ((Sub.natPow _).pow _))
  have hp1 : Sub fun m : ℕ => 4 * 2 ^ (k + 2) * ((m : ℝ) * ((m : ℝ) ^ (k + 4)) ^ (k + 2) *
      (2 * (m : ℝ)) ^ (k + 2)) :=
    (Sub.const _).mul ((Sub.nat.mul ((Sub.natPow _).pow _)).mul (((Sub.const 2).mul Sub.nat).pow _))
  refine Small.add ((hp1.mul_small (small_we hw0 he hs (k + 2) (by omega))).congr fun m => ?_)
    ((hp.mul_small (Small.geom (r := 1 / 2) (by norm_num) (by norm_num))).le
    (fun m => by positivity) fun m => ?_)
  · calc _ = 4 * 2 ^ (k + 2) * ((m : ℝ) * ((m : ℝ) ^ (k + 4)) ^ (k + 2) * (2 * (m : ℝ)) ^ (k + 2)) *
          (((w ^ m) ^ (k + 2) * 2 ^ m) * w ^ m * (e ^ m) ^ (k + 2)) := by
          rw [mul_pow (2 * (m : ℝ)), mul_pow w e m, mul_pow (w ^ m), mul_pow 2 w m]
          push_cast; ring
      _ = _ := by rw [pow_rate hw, one_mul]
  · have e : 3 * (2 ^ m * 2 * ((m : ℝ) * (2 * w) ^ m) ^ (k + 2)) ^ 2 * ((m : ℝ) * (2 * w) ^ m *
          (2 ^ m * ((1 / 2) ^ (2 * k + 9)) ^ m) * ((m ^ (k + 4) : ℕ) : ℝ) ^ (2 * (k + 2))) =
        12 * ((m : ℝ) ^ (2 * k + 5) * ((m : ℝ) ^ (k + 4)) ^ (2 * (k + 2))) *
          (8 * (2 * w) ^ (2 * k + 5) * (1 / 2) ^ (2 * k + 9)) ^ m := by
      have a1 : ((2 * w) ^ (2 * k + 5)) ^ m = ((2 * w) ^ m) ^ (2 * k + 5) :=
        pow_right_comm _ _ _
      have a2 : (8 : ℝ) ^ m = 2 ^ m * 2 ^ m * 2 ^ m := by rw [← mul_pow, ← mul_pow]; norm_num
      rw [mul_pow (8 * (2 * w) ^ (2 * k + 5)), mul_pow 8, a1, a2]
      generalize (2 * w) ^ m = q
      push_cast; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m) (by positivity)
    calc _ ≤ 8 * (2 : ℝ) ^ (2 * k + 5) * (1 / 2) ^ (2 * k + 9) := by gcongr; linarith
      _ = 8 * ((2 : ℝ) ^ (2 * k + 5) * (1 / 2) ^ (2 * k + 5)) * (1 / 2) ^ 4 := by ring
      _ = _ := by rw [← mul_pow]; norm_num

end rates

/-- The loss from the ticks outside the windows tends to `0`. -/
theorem tendsto_loss {k : ℕ} {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (C : ℕ) :
    Tendsto (fun m : ℕ => lossB k (C * m) (m ^ (k + 4)) ((m : ℝ) ^ (k + 2))
      (m * (2 * w) ^ m * (1 / 2) ^ m)) atTop (𝓝 0) := by
  have a : Tendsto (fun m : ℕ => (C : ℝ) / m) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have b : Small fun m : ℕ => ((k : ℝ) + 3) * ((C : ℝ) * m + (m : ℝ) ^ (k + 4)) *
      ((m : ℝ) * w ^ m) ^ (k + 1) :=
    ((Sub.const _).mul (((Sub.const _).mul Sub.nat).add (Sub.natPow _))).mul_small
      ((Sub.nat.mul_small (Small.geom hw0 hw1)).powSucc k)
  have c := (a.add b.tendsto).const_mul ((k : ℝ) + 2)
  rw [add_zero, mul_zero] at c
  refine c.congr' ((eventually_ge_atTop 1).mono fun m hm => ?_)
  have hm0 : (m : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ m := by exact_mod_cast hm
                               positivity
  have e1 : (m : ℝ) ^ (k + 2) * (((C * m : ℕ) : ℝ) / ((m ^ (k + 4) : ℕ) : ℝ)) = (C : ℝ) / m := by
    push_cast; field_simp; ring
  have e2 : (m : ℝ) * (2 * w) ^ m * (1 / 2) ^ m = m * w ^ m := by
    rw [mul_assoc, ← mul_pow]; congr 2; ring
  unfold lossB
  beta_reduce
  rw [e1, e2]
  push_cast; ring

end DetectionPrecedesProfit
