/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Testing
public import DetectionPrecedesProfit.Chain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# When a detectable inefficiency can be traded

The main theorem, `detectable_but_untradable`. It puts together the results of `Trades` on the best
expected profit with those of `Testing` on detection, and compares the two scales `√N` and `s`.
-/

@[expose] public section

namespace DetectionPrecedesProfit

open Filter Topology

variable {θ c : ℝ}

/-- `V_{m,n}` along a sequence whose lengths are at most `m s`. -/
theorem optValue_sub_tendsto (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c) (hc : c < θ) {n : ℕ → ℕ}
    (hn : ∀ᶠ m : ℕ in atTop, (n m : ℝ) ≤ m * profitScale θ c m) :
    Tendsto (fun m => optValue θ c m (n m) -
      (edge θ (threshold θ c) - c) * limitConst θ c * load θ c m (n m)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(uniform_trades_and_value θ c h0 h1 hc0 hc).2.1 ε hε, hn] with m a b
  rw [Real.dist_eq, sub_zero]
  exact a _ b

theorem profit_const_pos (h0 : 0 < θ) (h1 : θ < 1) (hc : c < θ) :
    0 < (edge θ (threshold θ c) - c) * limitConst θ c :=
  mul_pos (edge_threshold h0 h1 hc) (limitConst_pos h0 h1 c)

/-- The critical expected profit. -/
theorem optValue_critical (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c) (hc : c < θ) {κ : ℝ}
    {n : ℕ → ℕ} (hn : Tendsto (fun m => load θ c m (n m)) atTop (𝓝 κ)) :
    Tendsto (fun m => optValue θ c m (n m)) atTop
      (𝓝 (κ * (edge θ (threshold θ c) - c) * limitConst θ c)) := by
  have hle : ∀ᶠ m : ℕ in atTop, (n m : ℝ) ≤ m * profitScale θ c m := by
    filter_upwards [hn.eventually_le_const (lt_add_one κ),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (κ + 1), eventually_ge_atTop 1] with m a b hm
    have hs := profitScale_pos θ c m
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [load_eq] at a
    have h2 : ((n m : ℝ) / profitScale θ c m) ^ (threshold θ c + 1) ≤
        (m : ℝ) ^ (threshold θ c + 1) :=
      a.trans (b.trans (le_self_pow₀ hm1 (by omega)))
    have h3 := le_of_pow_le_pow_left₀ (by omega) (Nat.cast_nonneg m) h2
    rwa [div_le_iff₀ hs] at h3
  have h := (optValue_sub_tendsto h0 h1 hc0 hc hle).add
    (hn.const_mul ((edge θ (threshold θ c) - c) * limitConst θ c))
  rw [zero_add] at h
  refine (h.congr fun m => by ring).trans_eq ?_
  rw [mul_comm, mul_assoc]

theorem profitScale_tendsto (h0 : 0 < θ) (h1 : θ < 1) (hc : c < θ) :
    Tendsto (profitScale θ c) atTop atTop := by
  have hk : (1 : ℝ) ≤ threshold θ c := by exact_mod_cast threshold_pos h0 h1 hc
  have hp : 0 < 1 - 1 / ((threshold θ c : ℝ) + 1) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  exact (tendsto_rpow_atTop hp).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

/-- **Vanishing profit.** -/
theorem optValue_tendsto_zero_iff (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c) (hc : c < θ)
    (n : ℕ → ℕ) : Tendsto (fun m => optValue θ c m (n m)) atTop (𝓝 0) ↔
      Tendsto (fun m => (n m : ℝ) / profitScale θ c m) atTop (𝓝 0) := by
  have hs := profitScale_pos θ c
  constructor
  · intro h
    -- the prefix of length at most `s`
    set n' : ℕ → ℕ := fun m => min (n m) ⌊profitScale θ c m⌋₊ with hn'
    have hle : ∀ m, (n' m : ℝ) ≤ profitScale θ c m := fun m =>
      (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le (hs m).le)
    have hle' : ∀ᶠ m : ℕ in atTop, (n' m : ℝ) ≤ m * profitScale θ c m := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      exact (hle m).trans (le_mul_of_one_le_left (hs m).le hm1)
    have hV : Tendsto (fun m => optValue θ c m (n' m)) atTop (𝓝 0) :=
      squeeze_zero (fun m => optValue_nonneg h0 h1 hc0 hc m _)
        (fun m => optValue_mono h0 h1 hc0 hc (min_le_left _ _)) h
    have hC := profit_const_pos h0 h1 hc
    have hl : Tendsto (fun m => load θ c m (n' m)) atTop (𝓝 0) := by
      have := (hV.sub (optValue_sub_tendsto h0 h1 hc0 hc hle')).const_mul
        ((edge θ (threshold θ c) - c) * limitConst θ c)⁻¹
      simp only [sub_sub_cancel, sub_zero, mul_zero] at this
      exact this.congr fun m => inv_mul_cancel_left₀ hC.ne' _
    have hr : Tendsto (fun m => (n' m : ℝ) / profitScale θ c m) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hl.eventually_lt_const (pow_pos hε (threshold θ c + 1))] with m hm
      rw [load_eq] at hm
      have h2 : 0 ≤ (n' m : ℝ) / profitScale θ c m := by have := hs m; positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h2]
      exact lt_of_pow_lt_pow_left₀ _ hε.le hm
    refine hr.congr' ?_
    filter_upwards [hr.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
      (profitScale_tendsto h0 h1 hc).eventually_ge_atTop 2] with m a b
    have : n' m = n m := by
      refine min_eq_left ?_
      by_contra h2
      have h3 : n' m = ⌊profitScale θ c m⌋₊ := min_eq_right (not_le.1 h2).le
      rw [h3, div_lt_iff₀ (hs m)] at a
      have := Nat.lt_floor_add_one (profitScale θ c m)
      linarith
    rw [this]
  · intro h
    have hl : Tendsto (fun m => load θ c m (n m)) atTop (𝓝 0) := by
      simp only [load_eq]
      simpa using h.pow (threshold θ c + 1)
    have := optValue_critical h0 h1 hc0 hc hl
    simpa using this

/-- **Diverging profit.** -/
theorem profit_diverges (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c) (hc : c < θ) {n : ℕ → ℕ}
    (hn : Tendsto (fun m => (n m : ℝ) / profitScale θ c m) atTop atTop) :
    Tendsto (fun m => optValue θ c m (n m)) atTop atTop ∧
      ∀ A : ℝ, Tendsto (fun m => prob (hiddenProb θ m (n m))
        {x | netProfit c (bestRule θ c) x ≤ A}) atTop (𝓝 0) := by
  have hl := load_prefix_tendsto θ c hn
  have hC := profit_const_pos h0 h1 hc
  constructor
  · have h := (optValue_sub_tendsto h0 h1 hc0 hc (n := prefixLen θ c n)
      (Eventually.of_forall fun m => prefixLen_le θ c n m)).add_atTop (hl.const_mul_atTop hC)
    refine tendsto_atTop_mono (fun m => ?_) h
    rw [sub_add_cancel]
    exact optValue_mono h0 h1 hc0 hc (min_le_left _ _)
  · intro A
    set a := (edge θ (threshold θ c) - c) / 2 with ha
    have ha0 : 0 < a := by have := edge_threshold h0 h1 hc; positivity
    have hB := limitConst_pos h0 h1 c
    have hP := fun m => hiddenProb_nonneg (m := m) (n := n m) h0 h1
    set J : ℕ → ℝ := fun m => limitConst θ c / 2 * load θ c m (prefixLen θ c n m) with hJ
    have tJ : Tendsto J atTop atTop := hl.const_mul_atTop (half_pos hB)
    have te : Tendsto (fun m => Real.exp (-(a ^ 2 / 2 * J m))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tJ.const_mul_atTop (by positivity : 0 < a ^ 2 / 2))
    have tot := (prob_few_trades_tendsto h0 h1 hc0 hc hn).add te
    rw [add_zero] at tot
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tot
      (Eventually.of_forall fun m => prob_nonneg (hP m) _) ?_
    filter_upwards [tJ.eventually_ge_atTop (A / a)] with m hm
    refine le_trans (prob_mono (hP m) ?_) ((prob_union_le (hP m) _ _).trans
      (add_le_add_right (prob_low_profit h0 h1 hc0 hc (J m)) _))
    intro x hx
    by_cases c1 : J m ≤ tradeCount θ c x
    · right
      refine ⟨?_, c1⟩
      have hx : netProfit c (bestRule θ c) x ≤ A := hx
      rw [div_le_iff₀ ha0] at hm
      have := mul_le_mul_of_nonneg_left c1 ha0.le
      change netProfit c (bestRule θ c) x ≤ a * tradeCount θ c x
      linarith
    · left; exact not_le.1 c1

/-! ## The two scales -/

/-- For `c ≥ θ ^ 2` the scale `s` is much longer than `√N`. -/
theorem scale_ratio_tendsto (h0 : 0 < θ) (h1 : θ < 1) (hc : c < θ) (h : θ ^ 2 ≤ c) :
    Tendsto (fun m => profitScale θ c m / √((2 : ℝ) ^ m)) atTop atTop := by
  have hk : 2 ≤ threshold θ c := by
    have h2 := (threshold_isLeast h0 h1 hc).1
    rcases (by have := h2.1; omega : threshold θ c = 1 ∨ 2 ≤ threshold θ c) with h3 | h3
    · have h4 := h2.2
      rw [h3, edge_one h0 h1] at h4
      exact absurd h (not_le.2 h4)
    · exact h3
  have hk' : (2 : ℝ) ≤ threshold θ c := by exact_mod_cast hk
  have hp : 0 < 1 - 1 / ((threshold θ c : ℝ) + 1) - 1 / 2 := by
    have : 1 / ((threshold θ c : ℝ) + 1) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  refine ((tendsto_rpow_atTop hp).comp (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 2))).congr fun m => ?_
  rw [profitScale, Real.sqrt_eq_rpow, ← Real.rpow_sub (by positivity)]
  rfl

/-- A length between the two scales: their geometric mean, rounded up. -/
theorem exists_between_scales (h0 : 0 < θ) (h1 : θ < 1) (hc : c < θ) (h : θ ^ 2 ≤ c) :
    ∃ n : ℕ → ℕ, (∀ m, 1 ≤ n m) ∧
      Tendsto (fun m => (n m : ℝ) / √((2 : ℝ) ^ m)) atTop atTop ∧
      Tendsto (fun m => (n m : ℝ) / profitScale θ c m) atTop (𝓝 0) := by
  have hr := scale_ratio_tendsto h0 h1 hc h
  have hr' : Tendsto (fun m => √(profitScale θ c m / √((2 : ℝ) ^ m))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hr
  have hs := profitScale_pos θ c
  have hq := sqrt_scale_pos
  -- the geometric mean on the two scales
  have e1 : ∀ m, √(√((2 : ℝ) ^ m) * profitScale θ c m) =
      √(profitScale θ c m / √((2 : ℝ) ^ m)) * √((2 : ℝ) ^ m) := fun m => by
    have a := hs m
    have b := hq m
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have d := Real.mul_self_sqrt (by positivity : 0 ≤ profitScale θ c m / √((2 : ℝ) ^ m))
    symm
    calc _ = (√(profitScale θ c m / √((2 : ℝ) ^ m)) * √(profitScale θ c m / √((2 : ℝ) ^ m))) *
          (√((2 : ℝ) ^ m) * √((2 : ℝ) ^ m)) := by ring
      _ = _ := by rw [d]; field_simp
  have e2 : ∀ m, √(√((2 : ℝ) ^ m) * profitScale θ c m) / profitScale θ c m =
      (√(profitScale θ c m / √((2 : ℝ) ^ m)))⁻¹ := fun m => by
    have a := hs m
    have b := hq m
    have hrp : 0 < √(profitScale θ c m / √((2 : ℝ) ^ m)) := Real.sqrt_pos.2 (by positivity)
    have d := Real.mul_self_sqrt (by positivity : 0 ≤ profitScale θ c m / √((2 : ℝ) ^ m))
    rw [e1, inv_eq_one_div, div_eq_div_iff a.ne' hrp.ne']
    calc _ = (√(profitScale θ c m / √((2 : ℝ) ^ m)) * √(profitScale θ c m / √((2 : ℝ) ^ m))) *
          √((2 : ℝ) ^ m) := by ring
      _ = _ := by rw [d]; field_simp
  refine ⟨fun m => ⌈√(√((2 : ℝ) ^ m) * profitScale θ c m)⌉₊, fun m => ?_, ?_, ?_⟩
  · have a := hs m
    have b := hq m
    exact Nat.one_le_ceil_iff.2 (Real.sqrt_pos.2 (by positivity))
  · refine tendsto_atTop_mono (fun m => ?_) hr'
    rw [le_div_iff₀ (hq m), ← e1]
    exact Nat.le_ceil _
  · have lim : Tendsto (fun m => (√(profitScale θ c m / √((2 : ℝ) ^ m)))⁻¹ + (profitScale θ c m)⁻¹)
        atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hr').add
        (tendsto_inv_atTop_zero.comp (profitScale_tendsto h0 h1 hc))
    refine squeeze_zero (fun m => by have := hs m; positivity) (fun m => ?_) lim
    rw [← e2, inv_eq_one_div, ← add_div]
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le (hs m).le

/-- For `c < θ ^ 2` the two scales are the same, so no length lies between them. -/
theorem sq_le_of_between (h0 : 0 < θ) (h1 : θ < 1) (hc : c < θ) {n : ℕ → ℕ}
    (a : Tendsto (fun m => (n m : ℝ) / √((2 : ℝ) ^ m)) atTop atTop)
    (b : Tendsto (fun m => (n m : ℝ) / profitScale θ c m) atTop (𝓝 0)) : θ ^ 2 ≤ c := by
  by_contra h
  have hk : threshold θ c = 1 := by
    have h2 := threshold_isLeast h0 h1 hc
    refine le_antisymm (h2.2 ⟨le_rfl, ?_⟩) h2.1.1
    rw [edge_one h0 h1]; exact not_le.1 h
  simp only [profitScale_sqrt hk] at b
  exact not_tendsto_nhds_of_tendsto_atTop a 0 b

/-- The last remark of the proof: for `c < θ ^ 2`, whatever can be detected can be traded. -/
theorem profit_of_canDetect (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c) (hc : c < θ ^ 2) {n : ℕ → ℕ}
    (h : CanDetect (fun m => fairProb m (n m)) (fun m => hiddenProb θ m (n m))) :
    Tendsto (fun m => optValue θ c m (n m)) atTop atTop ∧
      ∀ A : ℝ, Tendsto (fun m => prob (hiddenProb θ m (n m))
        {x | netProfit c (bestRule θ c) x ≤ A}) atTop (𝓝 0) := by
  have hcθ : c < θ := hc.trans (by nlinarith)
  have hk : threshold θ c = 1 := by
    have h2 := threshold_isLeast h0 h1 hcθ
    refine le_antisymm (h2.2 ⟨le_rfl, ?_⟩) h2.1.1
    rwa [edge_one h0 h1]
  refine profit_diverges h0 h1 hc0 hcθ ?_
  simp only [profitScale_sqrt hk]
  exact (canDetect_iff h0 h1 n).1 h

/-- **When a detectable inefficiency can be traded.** Let `0 < θ < 1` and `0 ≤ c < θ`, write
`N = 2 ^ m`, and let `n = n(m)` be any sequence of record lengths. All limits are as `m → ∞`.
1. Some tests of `P_0` against `P_θ` have both error probabilities tending to `0` if and only if
   `n / √N → ∞`. In that case there are such tests without randomization: reject on a set `R m`.
2. If `n / √N → 0`, the total variation distance between `P_0` and `P_θ` tends to `0`.
3. The best expected net profit `V_{m,n}` tends to `0` if and only if `n / s → 0`.
4. If `λ → κ` with `0 < κ < ∞`, then `V_{m,n} → κ (g_k - c) B`.
5. If `n / s → ∞`, then `V_{m,n} → ∞`, and the net profit of the rule `f*` tends to `+∞` in
   `P_θ`-probability.
6. Detection and `V_{m,n} → 0` hold together if and only if `n / √N → ∞` and `n / s → 0`.
7. Some sequence `n` has detection and `V_{m,n} → 0` together if and only if `c ≥ θ ^ 2`. The same
   holds for sequences with `n(m) ≥ 1` for all `m`. -/
theorem detectable_but_untradable (θ c : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c)
    (hc : c < θ) :
    (∀ n : ℕ → ℕ,
      (CanDetect (fun m => fairProb m (n m)) (fun m => hiddenProb θ m (n m)) ↔
        Tendsto (fun m => (n m : ℝ) / √((2 : ℝ) ^ m)) atTop atTop) ∧
      (Tendsto (fun m => (n m : ℝ) / √((2 : ℝ) ^ m)) atTop atTop →
        ∃ R : ∀ m, Set (Record m (n m)),
          Tendsto (fun m => prob (fairProb m (n m)) (R m)) atTop (𝓝 0) ∧
          Tendsto (fun m => prob (hiddenProb θ m (n m)) (R m)ᶜ) atTop (𝓝 0))) ∧
    (∀ n : ℕ → ℕ, Tendsto (fun m => (n m : ℝ) / √((2 : ℝ) ^ m)) atTop (𝓝 0) →
      Tendsto (fun m => tvDist (fairProb m (n m)) (hiddenProb θ m (n m))) atTop (𝓝 0)) ∧
    (∀ n : ℕ → ℕ, Tendsto (fun m => optValue θ c m (n m)) atTop (𝓝 0) ↔
      Tendsto (fun m => (n m : ℝ) / profitScale θ c m) atTop (𝓝 0)) ∧
    (∀ κ : ℝ, 0 < κ → ∀ n : ℕ → ℕ, Tendsto (fun m => load θ c m (n m)) atTop (𝓝 κ) →
      Tendsto (fun m => optValue θ c m (n m)) atTop
        (𝓝 (κ * (edge θ (threshold θ c) - c) * limitConst θ c))) ∧
    (∀ n : ℕ → ℕ, Tendsto (fun m => (n m : ℝ) / profitScale θ c m) atTop atTop →
      Tendsto (fun m => optValue θ c m (n m)) atTop atTop ∧
      ∀ A : ℝ, Tendsto (fun m => prob (hiddenProb θ m (n m))
        {x | netProfit c (bestRule θ c) x ≤ A}) atTop (𝓝 0)) ∧
    (∀ n : ℕ → ℕ,
      (CanDetect (fun m => fairProb m (n m)) (fun m => hiddenProb θ m (n m)) ∧
          Tendsto (fun m => optValue θ c m (n m)) atTop (𝓝 0)) ↔
        (Tendsto (fun m => (n m : ℝ) / √((2 : ℝ) ^ m)) atTop atTop ∧
          Tendsto (fun m => (n m : ℝ) / profitScale θ c m) atTop (𝓝 0))) ∧
    ((∃ n : ℕ → ℕ,
        CanDetect (fun m => fairProb m (n m)) (fun m => hiddenProb θ m (n m)) ∧
        Tendsto (fun m => optValue θ c m (n m)) atTop (𝓝 0)) ↔ θ ^ 2 ≤ c) ∧
    ((∃ n : ℕ → ℕ, (∀ m, 1 ≤ n m) ∧
        CanDetect (fun m => fairProb m (n m)) (fun m => hiddenProb θ m (n m)) ∧
        Tendsto (fun m => optValue θ c m (n m)) atTop (𝓝 0)) ↔ θ ^ 2 ≤ c) := by
  have both : ∀ n : ℕ → ℕ,
      (CanDetect (fun m => fairProb m (n m)) (fun m => hiddenProb θ m (n m)) ∧
          Tendsto (fun m => optValue θ c m (n m)) atTop (𝓝 0)) ↔
        (Tendsto (fun m => (n m : ℝ) / √((2 : ℝ) ^ m)) atTop atTop ∧
          Tendsto (fun m => (n m : ℝ) / profitScale θ c m) atTop (𝓝 0)) := fun n =>
    and_congr (canDetect_iff h0 h1 n) (optValue_tendsto_zero_iff h0 h1 hc0 hc n)
  refine ⟨fun n => ⟨canDetect_iff h0 h1 n, exists_detecting_set h0 h1⟩,
    fun n => tvDist_tendsto h0 h1, optValue_tendsto_zero_iff h0 h1 hc0 hc,
    fun κ _ n => optValue_critical h0 h1 hc0 hc, fun n => profit_diverges h0 h1 hc0 hc, both,
    ⟨?_, fun h => ?_⟩, ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨n, hn⟩
    obtain ⟨a, b⟩ := (both n).1 hn
    exact sq_le_of_between h0 h1 hc a b
  · obtain ⟨n, _, a, b⟩ := exists_between_scales h0 h1 hc h
    exact ⟨n, (both n).2 ⟨a, b⟩⟩
  · rintro ⟨n, _, hn⟩
    obtain ⟨a, b⟩ := (both n).1 hn
    exact sq_le_of_between h0 h1 hc a b
  · obtain ⟨n, h2, a, b⟩ := exists_between_scales h0 h1 hc h
    exact ⟨n, h2, (both n).2 ⟨a, b⟩⟩

end DetectionPrecedesProfit
