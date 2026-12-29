/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rates

Two classes of real sequences indexed by the word length `m`. A sequence is `Sub` if it grows more
slowly than every exponential `r ^ m` with `r > 1`; polynomials in `m` are `Sub`. A sequence is
`Small` if it decays at least as fast as some exponential `r ^ m` with `0 < r < 1`.
-/

@[expose] public section

namespace DetectionPrecedesProfit

open Filter Topology

/-- `|f m| ≤ r ^ m` for all large `m`, for every `r > 1`. -/
def Sub (f : ℕ → ℝ) : Prop := ∀ r : ℝ, 1 < r → ∀ᶠ m : ℕ in atTop, |f m| ≤ r ^ m

/-- `|f m| ≤ r ^ m` for all large `m`, for some `0 < r < 1`. -/
def Small (f : ℕ → ℝ) : Prop := ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ m : ℕ in atTop, |f m| ≤ r ^ m

theorem Sub.mono {f g : ℕ → ℝ} (hg : Sub g) (h : ∀ᶠ m in atTop, |f m| ≤ g m) : Sub f :=
  fun r hr => (hg r hr).mp (h.mono fun _ h1 h2 => h1.trans ((le_abs_self _).trans h2))

theorem Small.mono {f g : ℕ → ℝ} (hg : Small g) (h : ∀ᶠ m in atTop, |f m| ≤ g m) : Small f := by
  obtain ⟨r, h0, h1, hr⟩ := hg
  exact ⟨r, h0, h1, hr.mp (h.mono fun _ h1 h2 => h1.trans ((le_abs_self _).trans h2))⟩

theorem eventually_const_mul_pow_le (C : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ m : ℕ in atTop, C * a ^ m ≤ b ^ m := by
  have hb := ha.trans hab
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos ha hb).le
    ((div_lt_one hb).2 hab)).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const (zero_lt_one)] with m hm
  rw [div_pow, ← mul_div_assoc, div_le_one (pow_pos hb m)] at hm
  exact hm

theorem Sub.const (C : ℝ) : Sub fun _ => C := fun r hr => by
  filter_upwards [eventually_const_mul_pow_le |C| one_pos hr] with m hm
  rwa [one_pow, mul_one] at hm

theorem Sub.nat : Sub fun m => (m : ℝ) := fun r hr => by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  filter_upwards [h.eventually_le_const (zero_lt_one)] with m hm
  rw [pow_one, div_le_one (pow_pos (by linarith) m)] at hm
  rwa [abs_of_nonneg (Nat.cast_nonneg m)]

theorem Sub.mul {f g : ℕ → ℝ} (hf : Sub f) (hg : Sub g) : Sub fun m => f m * g m := fun r hr => by
  have h1 : 1 < √r := by rw [Real.lt_sqrt zero_le_one]; simpa using hr
  filter_upwards [hf _ h1, hg _ h1] with m a b
  calc |f m * g m| = |f m| * |g m| := abs_mul _ _
    _ ≤ √r ^ m * √r ^ m := mul_le_mul a b (abs_nonneg _) (by positivity)
    _ = r ^ m := by rw [← mul_pow, Real.mul_self_sqrt (by linarith)]

theorem Sub.add {f g : ℕ → ℝ} (hf : Sub f) (hg : Sub g) : Sub fun m => f m + g m := fun r hr => by
  obtain ⟨s, h1, h2⟩ := exists_between hr
  filter_upwards [hf _ h1, hg _ h1, eventually_const_mul_pow_le 2 (by linarith) h2] with m a b c
  linarith [abs_add_le (f m) (g m)]

theorem Sub.pow {f : ℕ → ℝ} (hf : Sub f) (j : ℕ) : Sub fun m => f m ^ j := by
  induction j with
  | zero => simpa using Sub.const 1
  | succ j ih => simpa only [pow_succ] using ih.mul hf

theorem Small.sub {f : ℕ → ℝ} (hf : Small f) : Sub f := fun r hr => by
  obtain ⟨s, h0, h1, h⟩ := hf
  exact h.mono fun m hm => hm.trans (pow_le_pow_left₀ h0.le (by linarith) m)

theorem Small.mul_sub {f g : ℕ → ℝ} (hf : Small f) (hg : Sub g) : Small fun m => f m * g m := by
  obtain ⟨s, h0, h1, h⟩ := hf
  obtain ⟨r, hr, hr'⟩ := exists_between ((one_lt_div h0).2 h1)
  refine ⟨s * r, by positivity, by rwa [lt_div_iff₀' h0] at hr', ?_⟩
  filter_upwards [h, hg r hr] with m a b
  rw [abs_mul, mul_pow]
  exact mul_le_mul a b (abs_nonneg _) (by positivity)

theorem Sub.mul_small {f g : ℕ → ℝ} (hf : Sub f) (hg : Small g) : Small fun m => f m * g m := by
  simpa only [mul_comm] using hg.mul_sub hf

theorem Small.add {f g : ℕ → ℝ} (hf : Small f) (hg : Small g) : Small fun m => f m + g m := by
  obtain ⟨s, h0, h1, h⟩ := hf
  obtain ⟨t, h0', h1', h'⟩ := hg
  obtain ⟨r, hr, hr'⟩ := exists_between (max_lt h1 h1')
  have hp : 0 < max s t := lt_max_of_lt_left h0
  refine ⟨r, hp.trans hr, hr', ?_⟩
  filter_upwards [h, h', eventually_const_mul_pow_le 2 hp hr] with m a b c
  have a' := pow_le_pow_left₀ h0.le (le_max_left s t) m
  have b' := pow_le_pow_left₀ h0'.le (le_max_right s t) m
  linarith [abs_add_le (f m) (g m)]

theorem Small.geom {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : Small fun m => r ^ m :=
  ⟨r, h0, h1, Eventually.of_forall fun m => (abs_of_nonneg (by positivity)).le⟩

theorem Small.zero : Small fun _ => 0 :=
  ⟨1 / 2, by norm_num, by norm_num, Eventually.of_forall fun m => by
    simp⟩

theorem Small.tendsto {f : ℕ → ℝ} (hf : Small f) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨r, h0, h1, h⟩ := hf
  exact squeeze_zero_norm' h (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1)

/-- A small sequence stays small when it is multiplied by a slow enough exponential. -/
theorem Small.exists_mul_pow {f : ℕ → ℝ} (hf : Small f) (j : ℕ) :
    ∃ e : ℝ, 1 < e ∧ ∀ e' : ℝ, 1 < e' → e' ≤ e → Small fun m => f m * (e' ^ m) ^ j := by
  obtain ⟨s, h0, h1, h⟩ := hf
  have hc : ContinuousAt (fun e : ℝ => s * e ^ j) 1 := by fun_prop
  have h2 : ∀ᶠ e in 𝓝 (1 : ℝ), s * e ^ j < 1 := hc.eventually_lt_const (by simpa using h1)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 h2
  have h3 : s * (1 + δ / 2) ^ j < 1 := hb (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
  refine ⟨1 + δ / 2, by linarith, fun e' h4 h5 => ?_⟩
  have h6 : 0 < e' := by linarith
  refine ⟨s * e' ^ j, by positivity, lt_of_le_of_lt ?_ h3, h.mono fun m hm => ?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h6.le h5 j) h0.le
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (e' ^ m) ^ j), mul_pow, ← pow_mul, ← pow_mul,
      mul_comm m j]
    exact mul_le_mul_of_nonneg_right hm (by positivity)

/-- `r ^ ⌊m / 8⌋` is small. -/
theorem Small.geom_eighth {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : Small fun m => r ^ (m / 8) := by
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 8 = r :=
    ⟨r ^ ((8 : ℕ) : ℝ)⁻¹, Real.rpow_pos_of_pos h0 _, Real.rpow_inv_natCast_pow h0.le (by norm_num)⟩
  have hs1 : s < 1 := by
    by_contra h
    exact absurd (one_le_pow₀ (not_lt.1 h) : 1 ≤ s ^ 8) (by rw [hs]; exact not_le.2 h1)
  refine ((Small.geom hs0 hs1).mul_sub (Sub.const (1 / s ^ 8))).mono
    (Eventually.of_forall fun m => ?_)
  rw [abs_of_nonneg (by positivity), mul_one_div, le_div_iff₀ (by positivity), ← hs, ← pow_mul,
    ← pow_add]
  exact pow_le_pow_of_le_one hs0.le hs1.le (by omega)

end DetectionPrecedesProfit
