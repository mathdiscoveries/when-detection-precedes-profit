/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Trades
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Testing the fair law against the hidden-table law

For fixed `0 < θ < 1`, detection is possible exactly when `n / √N → ∞`. For long records the test looks
at the rule `f*` without costs: it rejects the fair law if the rule trades often and earns at least `θ ^ 2 / 2` per
trade. For the converse, the likelihood ratio of the two laws is at most `(1 + θ) ^ C`, where `C` is
the number of pairs of times with the same context, and the mean of `C` under `P_θ` stays bounded
as long as `n / √N` does. When `n / √N → 0` this mean tends to `0`, and so does the total variation
distance.
-/

@[expose] public section

namespace DetectionPrecedesProfit

open Filter Topology

variable {m n : ℕ} {θ c : ℝ}

/-! ## The likelihood ratio -/

/-- The number of pairs of times `i < t < n` with the same context. -/
noncomputable def npair (m n : ℕ) (s : Str) : ℕ :=
  ∑ t ∈ Finset.range n, (nS m s t 1 + nS m s t (-1))

theorem npair_cast (n : ℕ) (s : Str) : (npair m n s : ℝ) = YY m 1 n s := by
  rw [npair, YY]
  push_cast
  exact Finset.sum_congr rfl fun t _ => by rw [markS, Nat.choose_one_right, Nat.choose_one_right]

theorem tm_wt_succ (h0 : 0 < θ) (h1 : θ < 1) (s : Str) (t : ℕ) :
    (tableMean fun H : Table m => wt θ H s 0 (t + 1)) =
      (1 + signVal (s (m + t)) * tickMean θ (scoreS m s t)) / 2 *
        tableMean fun H : Table m => wt θ H s 0 t := by
  have h := tm_wt_mul_entry (m := m) h0 h1 s t
  have e : ∀ H : Table m, wt θ H s 0 (t + 1) = 1 / 2 * wt θ H s 0 t +
      signVal (s (m + t)) / 2 * (θ * (wt θ H s 0 t * signVal (H (win m s t)))) := fun H => by
    rw [wt_succ θ H s (Nat.zero_le t), pr, signVal_mul]; ring
  rw [tm_congr e, tm_add, tm_mul_left, tm_mul_left, tm_mul_left, h]
  ring

theorem tm_wt_nonneg (h0 : 0 < θ) (h1 : θ < 1) (s : Str) (t : ℕ) :
    0 ≤ tableMean fun H : Table m => wt θ H s 0 t := tm_nonneg fun H => wt_nonneg h0 h1 H s 0 t

/-- **The likelihood of a record** compared with the fair law. -/
theorem tm_wt_le (h0 : 0 < θ) (h1 : θ < 1) (s : Str) (t : ℕ) :
    (tableMean fun H : Table m => wt θ H s 0 t) ≤ (1 + θ) ^ npair m t s * (1 / 2) ^ t ∧
      (npair m t s = 0 → (tableMean fun H : Table m => wt θ H s 0 t) = (1 / 2) ^ t) := by
  induction t with
  | zero => simp [npair, wt, tm_const]
  | succ t ih =>
    have hs : npair m (t + 1) s = npair m t s + (nS m s t 1 + nS m s t (-1)) :=
      Finset.sum_range_succ _ _
    set d := nS m s t 1 + nS m s t (-1) with hd
    have h0' : d = 0 → tickMean θ (scoreS m s t) = 0 := fun h => by
      have : scoreS m s t = 0 := by rw [scoreS_eq]; omega
      rw [this, tickMean]; simp
    have hle : signVal (s (m + t)) * tickMean θ (scoreS m s t) ≤ θ := by
      have a := (abs_tickMean h0 (scoreS m s t)).trans_lt (edge_lt h0 _)
      have b := abs_lt.1 a
      rcases signVal_eq (s (m + t)) with h | h <;> rw [h] <;> linarith
    rw [tm_wt_succ h0 h1, hs]
    have hn := tm_wt_nonneg (m := m) h0 h1 s t
    constructor
    · rcases Nat.eq_zero_or_pos d with h | h
      · rw [h0' h, h, mul_zero, add_zero, add_zero, pow_succ (1 / 2 : ℝ)]
        linarith [ih.1]
      · have hp : (1 + θ) ≤ (1 + θ) ^ d := le_self_pow₀ (by linarith) (by omega)
        calc _ ≤ (1 + θ) / 2 * ((1 + θ) ^ npair m t s * (1 / 2) ^ t) :=
              mul_le_mul (by linarith) ih.1 hn (by linarith)
          _ ≤ (1 + θ) ^ d / 2 * ((1 + θ) ^ npair m t s * (1 / 2) ^ t) := by gcongr
          _ = _ := by rw [pow_add, pow_succ (1 / 2 : ℝ)]; ring
    · intro h
      rw [h0' (by omega), ih.2 (by omega), pow_succ]; ring

theorem hiddenProb_eq (x : Record m n) : hiddenProb θ m n x =
    (1 / 2) ^ m * tableMean fun H : Table m => wt θ H (ext x) 0 n := by
  rw [hiddenProb, ← tm_mul_left]
  exact tm_congr fun H => by rw [tableProb_eq, unif]

theorem hiddenProb_le (h0 : 0 < θ) (h1 : θ < 1) (x : Record m n) :
    hiddenProb θ m n x ≤ (1 + θ) ^ npair m n (ext x) * fairProb m n x := by
  rw [hiddenProb_eq, fairProb, pow_add]
  have := mul_le_mul_of_nonneg_left (tm_wt_le (m := m) h0 h1 (ext x) n).1
    (by positivity : (0 : ℝ) ≤ (1 / 2) ^ m)
  linarith

theorem hiddenProb_eq_fair (h0 : 0 < θ) (h1 : θ < 1) {x : Record m n}
    (h : npair m n (ext x) = 0) : hiddenProb θ m n x = fairProb m n x := by
  rw [hiddenProb_eq, fairProb, pow_add, (tm_wt_le (m := m) h0 h1 (ext x) n).2 h]

/-- The mean number of pairs of times with the same context. -/
noncomputable def meanPairs (θ : ℝ) (m n : ℕ) : ℝ := tE θ m n (YY m 1 n)

theorem mean_npair : mean (hiddenProb θ m n) (fun x => (npair m n (ext x) : ℝ)) =
    meanPairs θ m n := by
  simp only [npair_cast]
  exact mean_hidden (YY m 1 n)

/-- **Total variation.** The two laws agree on records without a repeated context. -/
theorem tvDist_le (h0 : 0 < θ) (h1 : θ < 1) :
    tvDist (fairProb m n) (hiddenProb θ m n) ≤ meanPairs θ m n := by
  have hP := hiddenProb_nonneg (m := m) (n := n) h0 h1
  set d : Record m n → ℝ := fun x => fairProb m n x - hiddenProb θ m n x with hd
  have hsum : ∑ x, d x = 0 := by
    rw [hd, Finset.sum_sub_distrib, sum_fairProb, sum_hiddenProb, sub_self]
  have hlow : ∀ x, -(hiddenProb θ m n x * (npair m n (ext x) : ℝ)) ≤ d x := by
    intro x
    rcases Nat.eq_zero_or_pos (npair m n (ext x)) with h | h
    · simp only [hd]; rw [hiddenProb_eq_fair h0 h1 h, h]; simp
    · have h2 : (1 : ℝ) ≤ npair m n (ext x) := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_left h2 (hP x)
      have := fairProb_nonneg x
      simp only [hd]; linarith
  have hB : ∀ B : Set (Record m n), -meanPairs θ m n ≤ ∑ x, ind (x ∈ B) * d x := by
    intro B
    rw [← mean_npair, mean, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h2 : 0 ≤ hiddenProb θ m n x * (npair m n (ext x) : ℝ) :=
      mul_nonneg (hP x) (Nat.cast_nonneg _)
    by_cases hx : x ∈ B
    · rw [ind_true hx, one_mul]; exact hlow x
    · rw [ind_false hx, zero_mul]; linarith
  refine ciSup_le fun A => ?_
  have e : ∀ B : Set (Record m n), prob (fairProb m n) B - prob (hiddenProb θ m n) B =
      ∑ x, ind (x ∈ B) * d x := by
    intro B
    rw [prob_eq_mean, prob_eq_mean, mean, mean, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by simp only [hd]; ring
  have hc : ∑ x, ind (x ∈ A) * d x = -∑ x, ind (x ∈ Aᶜ) * d x := by
    rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib, ← hsum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show ind (x ∈ Aᶜ) = 1 - ind (x ∈ A) from ind_not _]; ring
  rw [e, abs_le]
  exact ⟨hB A, by rw [hc]; linarith [hB Aᶜ]⟩

/-! ## The scale `√N` -/

theorem threshold_zero (h0 : 0 < θ) (h1 : θ < 1) : threshold θ 0 = 1 := by
  have h := threshold_isLeast h0 h1 h0
  refine le_antisymm (h.2 ⟨le_rfl, ?_⟩) h.1.1
  rw [edge_one h0 h1]; positivity

theorem profitScale_sqrt (h : threshold θ c = 1) (m : ℕ) : profitScale θ c m = √((2 : ℝ) ^ m) := by
  rw [profitScale, h, Real.sqrt_eq_rpow]; norm_num

/-- The mean number of pairs, uniformly over `n ≤ m √N`. -/
theorem meanPairs_le (h0 : 0 < θ) (h1 : θ < 1) : ∃ (B : ℝ) (ε : ℕ → ℝ), 0 ≤ B ∧
    Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, (n : ℝ) ≤ m * √((2 : ℝ) ^ m) →
      meanPairs θ m n ≤ B * ((n : ℝ) / √((2 : ℝ) ^ m)) ^ 2 + ε m := by
  have hk : threshold θ 0 = 0 + 1 := threshold_zero h0 h1
  obtain ⟨w, hw0, hw, hs⟩ := exists_rate hk
  obtain ⟨A, ε, _, hε, h⟩ := count_limits h0 h1 (k := 0) hw0 hw
  refine ⟨bet θ 0 * limitMoment θ (0 + 2), ε,
    (mul_pos (bet_pos h0 h1 0) (limitMoment_pos h0 h1 _)).le, hε, ?_⟩
  filter_upwards [h] with m h n hn
  rw [← profitScale_sqrt (threshold_zero h0 h1), hs] at hn
  have a := (abs_le.1 (h n hn).1).2
  have e : ldk 0 m n = ((n : ℝ) / √((2 : ℝ) ^ m)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity), ldk]; simp
  rw [e] at a
  have : meanPairs θ m n = tableMean fun H : Table m => EW θ H (unif m) n (YY m (0 + 1) n) := rfl
  linarith

theorem sqrt_scale_pos (m : ℕ) : 0 < √((2 : ℝ) ^ m) := Real.sqrt_pos.2 (by positivity)

theorem le_mul_scale {s : ℕ → ℝ} (hs : ∀ m, 0 < s m) {n : ℕ → ℕ} {m : ℕ} {b : ℝ}
    (h : (n m : ℝ) / s m ≤ b) (hb : b ≤ m) : (n m : ℝ) ≤ m * s m := by
  rw [div_le_iff₀ (hs m)] at h
  exact h.trans (mul_le_mul_of_nonneg_right hb (hs m).le)

/-- **Short records.** The total variation distance tends to `0`. -/
theorem tvDist_tendsto (h0 : 0 < θ) (h1 : θ < 1) {n : ℕ → ℕ}
    (hn : Tendsto (fun m => (n m : ℝ) / √((2 : ℝ) ^ m)) atTop (𝓝 0)) :
    Tendsto (fun m => tvDist (fairProb m (n m)) (hiddenProb θ m (n m))) atTop (𝓝 0) := by
  obtain ⟨B, ε, _, hε, h⟩ := meanPairs_le h0 h1
  have lim : Tendsto (fun m => B * ((n m : ℝ) / √((2 : ℝ) ^ m)) ^ 2 + ε m) atTop (𝓝 0) := by
    simpa using ((hn.pow 2).const_mul B).add hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun m => Real.iSup_nonneg fun A => abs_nonneg _) ?_
  filter_upwards [h, hn.eventually_le_const one_pos, eventually_ge_atTop 1] with m a1 a2 a3
  exact (tvDist_le h0 h1).trans
    (a1 _ (le_mul_scale sqrt_scale_pos a2 (by exact_mod_cast a3)))

/-! ## Detection -/

/-- **Long records can be detected.** -/
theorem exists_detecting_set (h0 : 0 < θ) (h1 : θ < 1) {n : ℕ → ℕ}
    (hn : Tendsto (fun m => (n m : ℝ) / √((2 : ℝ) ^ m)) atTop atTop) :
    ∃ R : ∀ m, Set (Record m (n m)),
      Tendsto (fun m => prob (fairProb m (n m)) (R m)) atTop (𝓝 0) ∧
      Tendsto (fun m => prob (hiddenProb θ m (n m)) (R m)ᶜ) atTop (𝓝 0) := by
  have hth := threshold_zero h0 h1
  have hn' : Tendsto (fun m => (n m : ℝ) / profitScale θ 0 m) atTop atTop := by
    simpa only [profitScale_sqrt hth] using hn
  set l : ℕ → ℝ := fun m => load θ 0 m (prefixLen θ 0 n m) with hl
  have tl : Tendsto l atTop atTop := load_prefix_tendsto θ 0 hn'
  have ts : Tendsto (fun m => √(l m)) atTop atTop := Real.tendsto_sqrt_atTop.comp tl
  set a : ℝ := (edge θ (threshold θ 0) - 0) / 2 with ha
  have ha0 : 0 < a := by have := edge_threshold h0 h1 h0; positivity
  have te : Tendsto (fun m => Real.exp (-(a ^ 2 / 2 * √(l m)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (ts.const_mul_atTop (by positivity : 0 < a ^ 2 / 2))
  have hP := fun m => hiddenProb_nonneg (m := m) (n := n m) h0 h1
  refine ⟨fun m => {x | √(l m) ≤ tradeCount θ 0 x ∧
    a * tradeCount θ 0 x ≤ netProfit 0 (bestRule θ 0) x}, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds te
      (fun m => prob_nonneg fairProb_nonneg _) fun m => prob_fair_profit a _ ha0.le
  · have tf := prob_few_trades_tendsto h0 h1 le_rfl h0 hn'
    have hB := limitConst_pos h0 h1 0
    have tot := tf.add te
    rw [add_zero] at tot
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tot
      (Eventually.of_forall fun m => prob_nonneg (hP m) _) ?_
    filter_upwards [ts.eventually_ge_atTop (2 / limitConst θ 0), tl.eventually_ge_atTop 0]
      with m a1 a2
    refine le_trans (prob_mono (hP m) ?_) ((prob_union_le (hP m) _ _).trans
      (add_le_add_right (prob_low_profit h0 h1 le_rfl h0 (√(l m))) _))
    intro x hx
    by_cases c1 : √(l m) ≤ tradeCount θ 0 x
    · right
      refine ⟨?_, c1⟩
      by_contra c2
      exact hx ⟨c1, (not_le.1 c2).le⟩
    · left
      refine lt_of_lt_of_le (not_le.1 c1) ?_
      rw [div_le_iff₀ hB] at a1
      have h2 := Real.mul_self_sqrt a2
      have h3 := Real.sqrt_nonneg (l m)
      change √(l m) ≤ limitConst θ 0 / 2 * l m
      nlinarith

theorem canDetect_of_set {n : ℕ → ℕ} {P Q : ∀ m, Record m (n m) → ℝ}
    (h : ∃ R : ∀ m, Set (Record m (n m)), Tendsto (fun m => prob (P m) (R m)) atTop (𝓝 0) ∧
      Tendsto (fun m => prob (Q m) (R m)ᶜ) atTop (𝓝 0)) : CanDetect P Q := by
  obtain ⟨R, h1, h2⟩ := h
  refine ⟨fun m x => ind (x ∈ R m), fun m x => ⟨ind_nonneg _, ind_le_one _⟩, ?_, ?_⟩
  · simpa only [prob_eq_mean] using h1
  · simp only [prob_eq_mean] at h2
    refine h2.congr fun m => Finset.sum_congr rfl fun x _ => ?_
    exact congrArg (Q m x * ·) (ind_not (x ∈ R m))

/-- The power of a test in terms of its size. -/
theorem power_le (h0 : 0 < θ) (h1 : θ < 1) {φ : Record m n → ℝ} (hφ : IsTest φ) {J : ℕ}
    (hJ : 1 ≤ J) : mean (hiddenProb θ m n) φ ≤
      (1 + θ) ^ J * mean (fairProb m n) φ + meanPairs θ m n / J := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hP := hiddenProb_nonneg (m := m) (n := n) h0 h1
  rw [← mean_npair, div_eq_inv_mul, ← mean_mul_left, mean, mean, mean, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  obtain ⟨p0, p1⟩ := hφ x
  have f0 := fairProb_nonneg x
  have r2 : 0 ≤ hiddenProb θ m n x * ((J : ℝ)⁻¹ * (npair m n (ext x) : ℝ)) :=
    mul_nonneg (hP x) (by positivity)
  have r1 : 0 ≤ (1 + θ) ^ J * (fairProb m n x * φ x) := by positivity
  rcases Nat.lt_or_ge J (npair m n (ext x)) with h | h
  · have h2 : 1 ≤ (J : ℝ)⁻¹ * (npair m n (ext x) : ℝ) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hJ0, one_mul]; exact_mod_cast h.le
    have := mul_le_mul_of_nonneg_left (p1.trans h2) (hP x)
    linarith
  · have h2 : (1 + θ) ^ npair m n (ext x) ≤ (1 + θ) ^ J := pow_le_pow_right₀ (by linarith) h
    have h3 := (hiddenProb_le h0 h1 x).trans (mul_le_mul_of_nonneg_right h2 f0)
    have := mul_le_mul_of_nonneg_right h3 p0
    linarith

/-- **Detection needs long records.** -/
theorem tendsto_of_canDetect (h0 : 0 < θ) (h1 : θ < 1) {n : ℕ → ℕ}
    (h : CanDetect (fun m => fairProb m (n m)) (fun m => hiddenProb θ m (n m))) :
    Tendsto (fun m => (n m : ℝ) / √((2 : ℝ) ^ m)) atTop atTop := by
  obtain ⟨φ, hφ, t1, t2⟩ := h
  rw [tendsto_atTop]
  intro b
  by_contra hb
  rw [not_eventually] at hb
  obtain ⟨B, ε, hB, hε, hm⟩ := meanPairs_le h0 h1
  set Kc := B * b ^ 2 + 1 with hKc
  obtain ⟨J, hJ⟩ := exists_nat_ge (max 1 (2 * Kc))
  have hJ1 : (1 : ℝ) ≤ J := (le_max_left _ _).trans hJ
  have hJ2 : 2 * Kc ≤ J := (le_max_right _ _).trans hJ
  have t3 := t1.const_mul ((1 + θ) ^ J)
  rw [mul_zero] at t3
  obtain ⟨m, hm1, hm2, hm3, hm4, hm5, hm6⟩ := (hb.and_eventually (hm.and
    ((hε.eventually_le_const one_pos).and ((t2.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)).and
      ((t3.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)).and
        (tendsto_natCast_atTop_atTop.eventually_ge_atTop b)))))).exists
  have hm1 := (not_le.1 hm1).le
  have hs := sqrt_scale_pos m
  have hr0 : 0 ≤ (n m : ℝ) / √((2 : ℝ) ^ m) := by positivity
  have a1 := hm2 (n m) (le_mul_scale sqrt_scale_pos hm1 hm6)
  have a2 : meanPairs θ m (n m) ≤ Kc := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hm1 2) hB
    linarith
  have a3 : meanPairs θ m (n m) / J ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have a4 := power_le h0 h1 (hφ m) (by exact_mod_cast hJ1 : 1 ≤ J)
  rw [mean_sub, mean_hidden_const] at hm4
  linarith

theorem canDetect_iff (h0 : 0 < θ) (h1 : θ < 1) (n : ℕ → ℕ) :
    CanDetect (fun m => fairProb m (n m)) (fun m => hiddenProb θ m (n m)) ↔
      Tendsto (fun m => (n m : ℝ) / √((2 : ℝ) ^ m)) atTop atTop :=
  ⟨tendsto_of_canDetect h0 h1, fun h => canDetect_of_set (exists_detecting_set h0 h1 h)⟩

end DetectionPrecedesProfit
