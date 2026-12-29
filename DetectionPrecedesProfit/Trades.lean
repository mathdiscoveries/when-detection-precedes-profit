/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.CountLimits
public import DetectionPrecedesProfit.ExpBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The number of trades and the best expected profit

This file turns the limits of the counts into the uniform formulas for the mean number of trades
and for `V_{m,n}`, and into the limits in probability. The theorem is `uniform_trades_and_value`.
It also shows that the number of trades and `V_{m,n}` do not decrease when the record gets longer, which
gives lower bounds for long records from their prefixes.
-/

@[expose] public section

namespace DetectionPrecedesProfit

open Filter Topology

variable {m n : ℕ} {θ c : ℝ}

/-! ## Probabilities -/

theorem prob_nonneg {P : Record m n → ℝ} (hP : ∀ x, 0 ≤ P x) (A : Set (Record m n)) :
    0 ≤ prob P A := by
  rw [prob_eq_mean]; exact mean_nonneg hP fun x => ind_nonneg _

theorem prob_mono {P : Record m n → ℝ} (hP : ∀ x, 0 ≤ P x) {A B : Set (Record m n)} (h : A ⊆ B) :
    prob P A ≤ prob P B := by
  rw [prob_eq_mean, prob_eq_mean]; exact mean_mono hP fun x => ind_mono fun hx => h hx

theorem prob_union_le {P : Record m n → ℝ} (hP : ∀ x, 0 ≤ P x) (A B : Set (Record m n)) :
    prob P (A ∪ B) ≤ prob P A + prob P B := by
  rw [prob_eq_mean, prob_eq_mean, prob_eq_mean, ← mean_add]
  exact mean_mono hP fun x => ind_or_le _ _

/-- Markov's inequality. -/
theorem prob_markov {P : Record m n → ℝ} (hP : ∀ x, 0 ≤ P x) {F : Record m n → ℝ}
    (hF : ∀ x, 0 ≤ F x) {a : ℝ} (ha : 0 < a) : prob P {x | a ≤ F x} ≤ mean P F / a := by
  rw [prob_eq_mean, div_eq_inv_mul, ← mean_mul_left]
  refine mean_mono hP fun x => ?_
  by_cases h : a ≤ F x
  · rw [ind_true (show x ∈ {x | a ≤ F x} from h), ← div_eq_inv_mul, le_div_iff₀ ha, one_mul]
    exact h
  · rw [ind_false (show ¬x ∈ {x | a ≤ F x} from h)]
    have := hF x
    positivity

/-! ## The scale -/

theorem exists_rate {k : ℕ} (hk : threshold θ c = k + 1) :
    ∃ w : ℝ, 0 < w ∧ w ^ (k + 2) = 1 / 2 ∧ ∀ m, profitScale θ c m = (2 * w) ^ m := by
  obtain ⟨w, hw0, hw⟩ : ∃ w : ℝ, 0 < w ∧ w ^ (k + 2) = 1 / 2 :=
    ⟨(1 / 2 : ℝ) ^ ((k + 2 : ℕ) : ℝ)⁻¹, Real.rpow_pos_of_pos (by norm_num) _,
      Real.rpow_inv_natCast_pow (by norm_num) (by omega)⟩
  refine ⟨w, hw0, hw, fun m => ?_⟩
  have h := profitScale_pow θ c m
  rw [hk] at h
  refine (pow_left_inj₀ (profitScale_pos θ c m).le (by positivity : 0 ≤ (2 * w) ^ m)
    (n := k + 2) (by omega)).1 ?_
  change profitScale θ c m ^ (k + 1 + 1) = _
  rw [h, pow_right_comm (2 * w), mul_pow, hw,
    show (2 : ℝ) ^ (k + 2) * (1 / 2) = 2 ^ (k + 1) by ring, pow_right_comm]

theorem one_le_profitScale (θ c : ℝ) (m : ℕ) : 1 ≤ profitScale θ c m := by
  refine Real.one_le_rpow (one_le_pow₀ (by norm_num)) ?_
  have h : (0 : ℝ) ≤ threshold θ c := Nat.cast_nonneg _
  rw [sub_nonneg, div_le_one (by linarith)]
  linarith

theorem load_eq_ldk {k : ℕ} (hk : threshold θ c = k + 1) (m n : ℕ) : load θ c m n = ldk k m n := by
  rw [load, hk, ldk]

theorem load_nonneg (θ c : ℝ) (m n : ℕ) : 0 ≤ load θ c m n := by unfold load; positivity

theorem limitConst_eq {k : ℕ} (hk : threshold θ c = k + 1) :
    limitConst θ c = bet θ k * limitMoment θ (k + 2) := by
  rw [limitConst, hk, bet]; ring

theorem limitConst_pos (h0 : 0 < θ) (h1 : θ < 1) (c : ℝ) : 0 < limitConst θ c :=
  div_pos (mul_pos (agreeProb_pos h0 h1 _) (limitMoment_pos h0 h1 _))
    (by exact_mod_cast Nat.factorial_pos _)

/-! ## Means over the table and the record -/

/-- The mean of `f` over the table and the record. -/
noncomputable def tE (θ : ℝ) (m n : ℕ) (f : Str → ℝ) : ℝ :=
  tableMean fun H : Table m => EW θ H (unif m) n f

theorem tE_mono (h0 : 0 < θ) (h1 : θ < 1) {f g : Str → ℝ} (h : ∀ s, f s ≤ g s) :
    tE θ m n f ≤ tE θ m n g := tm_mono fun H => EW_mono H _ h0 h1 unif_nonneg h

theorem tE_add (f g : Str → ℝ) : tE θ m n (fun s => f s + g s) = tE θ m n f + tE θ m n g := by
  simp only [tE, EW_add, tm_add]

theorem tE_mul (a : ℝ) (f : Str → ℝ) : tE θ m n (fun s => a * f s) = a * tE θ m n f := by
  simp only [tE, EW_mul_left, tm_mul_left]

theorem tE_abs_le (h0 : 0 < θ) (h1 : θ < 1) {f g h : Str → ℝ} (hh : ∀ s, |f s - g s| ≤ h s) :
    |tE θ m n f - tE θ m n g| ≤ tE θ m n h := by
  have a := tE_mono (m := m) (n := n) h0 h1 fun s => (abs_le.1 (hh s)).2
  have b := tE_mono (m := m) (n := n) h0 h1 fun s => (abs_le.1 (hh s)).1
  have e : tE θ m n (fun s => f s - g s) = tE θ m n f - tE θ m n g := by
    simp only [tE, EW_sub, tm_sub]
  have e2 : tE θ m n (fun s => -h s) = -tE θ m n h := by
    have := tE_mul (θ := θ) (m := m) (n := n) (-1) h
    simp only [neg_one_mul] at this
    exact this
  rw [e] at a b
  rw [e2] at b
  exact abs_le.2 ⟨b, a⟩

/-- A count that is close to a multiple of the marked count has the same limits. -/
theorem transfer (h0 : 0 < θ) (h1 : θ < 1) {k : ℕ} {L E B γ κ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hκ : 0 ≤ κ) {F : Str → ℝ}
    (hF : ∀ s, |F s - γ * YY m (k + 1) n s| ≤ κ * CC m (k + 1) n s)
    (a1 : |tE θ m n (YY m (k + 1) n) - L| ≤ E) (a2 : tE θ m n (CC m (k + 1) n) ≤ E)
    (a3 : (tE θ m n fun s => |YY m (k + 1) n s - L|) ≤ E + B) :
    |tE θ m n F - γ * L| ≤ (1 + κ) * E ∧
      (tE θ m n fun s => |F s - γ * L|) ≤ (1 + κ) * E + B := by
  have hE : 0 ≤ E := (abs_nonneg _).trans a1
  have b1 := tE_abs_le (m := m) (n := n) h0 h1 hF
  rw [tE_mul, tE_mul] at b1
  have b2 : κ * tE θ m n (CC m (k + 1) n) ≤ κ * E := mul_le_mul_of_nonneg_left a2 hκ
  constructor
  · have b3 : |γ * tE θ m n (YY m (k + 1) n) - γ * L| ≤ E := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hγ0]
      exact (mul_le_mul hγ1 a1 (abs_nonneg _) zero_le_one).trans (one_mul E).le
    have := abs_sub_le (tE θ m n F) (γ * tE θ m n (YY m (k + 1) n)) (γ * L)
    linarith
  · have pt : ∀ s, |F s - γ * L| ≤ κ * CC m (k + 1) n s + |YY m (k + 1) n s - L| := fun s => by
      have h := abs_sub_le (F s) (γ * YY m (k + 1) n s) (γ * L)
      have h2 : |γ * YY m (k + 1) n s - γ * L| ≤ |YY m (k + 1) n s - L| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hγ0]
        exact mul_le_of_le_one_left (abs_nonneg _) hγ1
      linarith [hF s]
    have := tE_mono (m := m) (n := n) h0 h1 pt
    rw [tE_add, tE_mul] at this
    linarith

theorem mean_drift (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c) (hc : c < θ) :
    mean (hiddenProb θ m n) (drift θ c) = optValue θ c m n := by
  rw [← (optimal_rule.{0} θ c h0 h1 hc0 hc m n).2.1, mean_bestRule h0 h1 hc0 hc]; rfl

/-- The means and the mean absolute deviations of the number of trades and of the predictable part
of the profit, uniformly over `n ≤ m s`. -/
theorem trade_limits (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c) (hc : c < θ) :
    ∃ (A : ℝ) (ε : ℕ → ℝ), 0 ≤ A ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, (n : ℝ) ≤ m * profitScale θ c m →
        (|mean (hiddenProb θ m n) (tradeCount θ c) - limitConst θ c * load θ c m n| ≤ ε m ∧
          mean (hiddenProb θ m n) (fun x => |tradeCount θ c x - limitConst θ c * load θ c m n|) ≤
            ε m + A * (1 + √(load θ c m n))) ∧
        |optValue θ c m n -
            (edge θ (threshold θ c) - c) * (limitConst θ c * load θ c m n)| ≤ ε m ∧
        mean (hiddenProb θ m n) (fun x => |drift θ c x -
            (edge θ (threshold θ c) - c) * (limitConst θ c * load θ c m n)|) ≤
          ε m + A * (1 + √(load θ c m n)) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (threshold_pos h0 h1 hc)
  obtain ⟨w, hw0, hw, hs⟩ := exists_rate hk
  obtain ⟨A, ε, hA, hε, h⟩ := count_limits h0 h1 (k := k) hw0 hw
  set κ : ℝ := 2 * (threshold θ c + 1) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  refine ⟨A, fun m => (1 + κ) * ε m, hA, by simpa using hε.const_mul (1 + κ), ?_⟩
  filter_upwards [h] with m h n hn
  rw [hs] at hn
  obtain ⟨a1, a2, a3, _⟩ := h n hn
  rw [← load_eq_ldk hk, ← limitConst_eq hk] at a1 a3
  have hγ0 := (edge_threshold h0 h1 hc).le
  have hγ1 : edge θ (threshold θ c) - c ≤ 1 := by linarith [edge_lt h0 (threshold θ c)]
  have t := transfer (m := m) (n := n) (k := k) (F := tradeS θ c m n) (γ := 1) (κ := κ) h0 h1
    zero_le_one le_rfl hκ0 (fun s => by
      have := trade_compare (m := m) h0 h1 hc n s
      rw [one_mul, ← hk]; exact this) a1 a2 a3
  have g := transfer (m := m) (n := n) (k := k) (F := gainS θ c m n)
    (γ := edge θ (threshold θ c) - c) (κ := κ) h0 h1 hγ0 hγ1 hκ0 (fun s => by
      have := gain_compare (m := m) h0 h1 hc0 hc n s
      rw [← hk]; exact this) a1 a2 a3
  rw [one_mul] at t
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [mean_tradeCount h0 h1 hc]; exact t.1
  · refine le_trans (le_of_eq ?_) t.2
    rw [tE, ← mean_hidden]
    exact Finset.sum_congr rfl fun x _ => by beta_reduce; rw [tradeCount_eq h0 h1 hc]
  · rw [optValue_eq h0 h1 hc0 hc]; exact g.1
  · refine le_trans (le_of_eq ?_) g.2
    rw [tE, ← mean_hidden]
    exact Finset.sum_congr rfl fun x _ => by beta_reduce; rw [drift, gainS_eq]

/-! ## Limits in probability -/

theorem deviation_tendsto {A η : ℝ} (hη : 0 < η) {ε l : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hl : Tendsto l atTop atTop) :
    Tendsto (fun m => (ε m + A * (1 + √(l m))) / (η * l m)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m => (l m)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hl
  have h2 : Tendsto (fun m => (√(l m))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hl)
  have h3 := ((hε.mul h1).add ((h1.add h2).const_mul A)).const_mul η⁻¹
  simp only [mul_zero, add_zero] at h3
  refine h3.congr' ((hl.eventually_gt_atTop 0).mono fun m hm => ?_)
  have hs : 0 < √(l m) := Real.sqrt_pos.2 hm
  have e : (√(l m))⁻¹ = √(l m) / l m := by
    rw [inv_eq_one_div, div_eq_div_iff hs.ne' hm.ne', one_mul, Real.mul_self_sqrt hm.le]
  rw [e]
  field_simp

/-- A quantity whose mean absolute deviation from `b λ` is `O(1 + √λ)`, divided by `λ → ∞`. -/
theorem prob_ratio_tendsto {N : ℕ → ℕ} {P : ∀ m, Record m (N m) → ℝ} (hP : ∀ m x, 0 ≤ P m x)
    {F : ∀ m, Record m (N m) → ℝ} {l ε : ℕ → ℝ} {A b : ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hl : Tendsto l atTop atTop)
    (hF : ∀ᶠ m in atTop, mean (P m) (fun x => |F m x - b * l m|) ≤ ε m + A * (1 + √(l m)))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun m => prob (P m) {x | η ≤ |F m x / l m - b|}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (deviation_tendsto (A := A) hη hε hl)
    (Eventually.of_forall fun m => prob_nonneg (hP m) _) ?_
  filter_upwards [hF, hl.eventually_gt_atTop 0] with m h1 h2
  have h3 := prob_markov (hP m) (F := fun x => |F m x - b * l m|) (fun x => abs_nonneg _)
    (mul_pos hη h2)
  refine le_trans (prob_mono (hP m) fun x hx => ?_)
    (h3.trans (div_le_div_of_nonneg_right h1 (mul_pos hη h2).le))
  have hx : η ≤ |F m x / l m - b| := hx
  have e : F m x - b * l m = (F m x / l m - b) * l m := by field_simp
  change η * l m ≤ |F m x - b * l m|
  rw [e, abs_mul, abs_of_pos h2]
  exact mul_le_mul_of_nonneg_right hx h2.le

/-- The centered part of the profit is small compared with `λ` when there are at most `D λ`
trades. -/
theorem prob_noise_le (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c) (hc : c < θ) {η D l : ℝ}
    (hη : 0 ≤ η) (hD : 0 < D) :
    prob (hiddenProb θ m n) {x | η * l ≤ |netProfit c (bestRule θ c) x - drift θ c x| ∧
      tradeCount θ c x ≤ D * l} ≤ 2 * Real.exp (-(η ^ 2 / (2 * D) * l)) := by
  set v := η / D with hv
  have hv0 : 0 ≤ v := by positivity
  have hP := hiddenProb_nonneg (m := m) (n := n) h0 h1
  have hval : v * (η * l) - v ^ 2 / 2 * (D * l) = η ^ 2 / (2 * D) * l := by
    rw [hv]; field_simp; ring
  have p1 := prob_le_of_exp hP (mean_exp_hidden h0 h1 hc0 hc v)
    (A := {x | η * l ≤ netProfit c (bestRule θ c) x - drift θ c x ∧ tradeCount θ c x ≤ D * l})
    (b := η ^ 2 / (2 * D) * l) (by
      rintro x ⟨a1, a2⟩
      have b1 := mul_le_mul_of_nonneg_left a1 hv0
      have b2 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ v ^ 2 / 2)
      linarith)
  have p2 := prob_le_of_exp hP (mean_exp_hidden h0 h1 hc0 hc (-v))
    (A := {x | η * l ≤ -(netProfit c (bestRule θ c) x - drift θ c x) ∧ tradeCount θ c x ≤ D * l})
    (b := η ^ 2 / (2 * D) * l) (by
      rintro x ⟨a1, a2⟩
      have b1 := mul_le_mul_of_nonneg_left a1 hv0
      have b2 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ v ^ 2 / 2)
      rw [neg_sq]
      linarith)
  refine (prob_mono hP ?_).trans ((prob_union_le hP _ _).trans
    ((add_le_add p1 p2).trans (le_of_eq (two_mul _).symm)))
  rintro x ⟨a1, a2⟩
  rcases le_abs.1 a1 with h | h
  · exact Or.inl ⟨h, a2⟩
  · exact Or.inr ⟨h, a2⟩

/-- **Uniform formulas for the number of trades and the best profit.** Let `0 < θ < 1` and
`0 ≤ c < θ`. Write `s`, `λ`, `B`, `g_k` for `profitScale`, `load`, `limitConst` and
`edge θ (threshold θ c)`. As `m → ∞`:
1. `E_θ T_n = B λ + o(1)`, uniformly over all `n ≤ m s`.
2. `V_{m,n} = (g_k - c) B λ + o(1)`, uniformly over all `n ≤ m s`.
3. If `n = n(m) ≤ m s` for all large `m` and `λ → ∞`, then `T_n / λ → B` and
   `G_n(f*) / λ → (g_k - c) B` in `P_θ`-probability. -/
theorem uniform_trades_and_value (θ c : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c)
    (hc : c < θ) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, (n : ℝ) ≤ m * profitScale θ c m →
      |mean (hiddenProb θ m n) (tradeCount θ c) - limitConst θ c * load θ c m n| < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, (n : ℝ) ≤ m * profitScale θ c m →
      |optValue θ c m n -
        (edge θ (threshold θ c) - c) * limitConst θ c * load θ c m n| < ε) ∧
    ∀ n : ℕ → ℕ, (∀ᶠ m : ℕ in atTop, (n m : ℝ) ≤ m * profitScale θ c m) →
      Tendsto (fun m => load θ c m (n m)) atTop atTop →
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun m => prob (hiddenProb θ m (n m))
          {x | ε ≤ |tradeCount θ c x / load θ c m (n m) - limitConst θ c|}) atTop (𝓝 0) ∧
        Tendsto (fun m => prob (hiddenProb θ m (n m))
          {x | ε ≤ |netProfit c (bestRule θ c) x / load θ c m (n m) -
            (edge θ (threshold θ c) - c) * limitConst θ c|}) atTop (𝓝 0) := by
  obtain ⟨A, ε', hA, hε', h⟩ := trade_limits h0 h1 hc0 hc
  refine ⟨fun ε hε => ?_, fun ε hε => ?_, fun n hn hl ε hε => ?_⟩
  · filter_upwards [h, hε'.eventually_lt_const hε] with m h1 h2 n hn
    exact (h1 n hn).1.1.trans_lt h2
  · filter_upwards [h, hε'.eventually_lt_const hε] with m h1 h2 n hn
    rw [mul_assoc (edge θ (threshold θ c) - c)]
    exact (h1 n hn).2.1.trans_lt h2
  · have hP := fun m => hiddenProb_nonneg (m := m) (n := n m) h0 h1
    have hB := limitConst_pos h0 h1 c
    have tT : ∀ η : ℝ, 0 < η → Tendsto (fun m => prob (hiddenProb θ m (n m))
        {x | η ≤ |tradeCount θ c x / load θ c m (n m) - limitConst θ c|}) atTop (𝓝 0) :=
      fun η hη => prob_ratio_tendsto (F := fun m => tradeCount θ c) hP hε' hl (by
        filter_upwards [h, hn] with m h1 h2 using (h1 _ h2).1.2) hη
    have tD : ∀ η : ℝ, 0 < η → Tendsto (fun m => prob (hiddenProb θ m (n m))
        {x | η ≤ |drift θ c x / load θ c m (n m) -
          (edge θ (threshold θ c) - c) * limitConst θ c|}) atTop (𝓝 0) :=
      fun η hη => prob_ratio_tendsto (F := fun m => drift θ c) hP hε' hl (by
        filter_upwards [h, hn] with m h1 h2
        have := (h1 _ h2).2.2
        simp only [← mul_assoc] at this
        exact this) hη
    refine ⟨tT ε hε, ?_⟩
    set D := limitConst θ c + 1 with hD
    have hD0 : 0 < D := by positivity
    have tE : Tendsto (fun m => 2 * Real.exp (-((ε / 2) ^ 2 / (2 * D) * load θ c m (n m)))) atTop
        (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hl.const_mul_atTop (by positivity : 0 < (ε / 2) ^ 2 / (2 * D)))).const_mul 2
      rw [mul_zero] at this
      exact this
    have tot := ((tD (ε / 2) (by positivity)).add (tT 1 one_pos)).add tE
    simp only [add_zero] at tot
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tot
      (Eventually.of_forall fun m => prob_nonneg (hP m) _) ?_
    filter_upwards [hl.eventually_gt_atTop 0] with m hm
    refine le_trans (prob_mono (hP m) ?_) ((prob_union_le (hP m) _ _).trans
      (add_le_add (prob_union_le (hP m) _ _)
        (prob_noise_le h0 h1 hc0 hc (by positivity : 0 ≤ ε / 2) hD0)))
    intro x hx
    have hx : ε ≤ |netProfit c (bestRule θ c) x / load θ c m (n m) -
      (edge θ (threshold θ c) - c) * limitConst θ c| := hx
    by_cases c1 : ε / 2 ≤ |drift θ c x / load θ c m (n m) -
        (edge θ (threshold θ c) - c) * limitConst θ c|
    · exact Or.inl (Or.inl c1)
    by_cases c2 : 1 ≤ |tradeCount θ c x / load θ c m (n m) - limitConst θ c|
    · exact Or.inl (Or.inr c2)
    right
    have c1 := not_le.1 c1
    have c2 := (abs_lt.1 (not_le.1 c2)).2
    constructor
    · have t := abs_sub_le (netProfit c (bestRule θ c) x / load θ c m (n m))
        (drift θ c x / load θ c m (n m)) ((edge θ (threshold θ c) - c) * limitConst θ c)
      rw [← sub_div, abs_div, abs_of_pos hm] at t
      have : ε / 2 ≤ |netProfit c (bestRule θ c) x - drift θ c x| / load θ c m (n m) := by linarith
      exact (le_div_iff₀ hm).1 this
    · have : tradeCount θ c x / load θ c m (n m) ≤ D := by linarith
      exact (div_le_iff₀ hm).1 this

/-! ## Longer records -/

theorem loc_tradeS (θ c : ℝ) (n : ℕ) : Loc (m + n) (tradeS θ c m n) := fun s s' h =>
  Finset.sum_congr rfl fun t ht => congrArg (fun S => ind ((threshold θ c : ℤ) ≤ |S|))
    (loc_scoreS t s s' fun i hi => h i (by have := Finset.mem_range.1 ht; omega))

theorem loc_gainS (θ c : ℝ) (n : ℕ) : Loc (m + n) (gainS θ c m n) := fun s s' h =>
  Finset.sum_congr rfl fun t ht => congrArg (gain θ c)
    (loc_scoreS t s s' fun i hi => h i (by have := Finset.mem_range.1 ht; omega))

/-- `V_{m,n}` is nondecreasing in `n`. -/
theorem optValue_mono (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c) (hc : c < θ) {n n' : ℕ}
    (h : n' ≤ n) : optValue θ c m n' ≤ optValue θ c m n := by
  rw [optValue_eq h0 h1 hc0 hc, optValue_eq h0 h1 hc0 hc]
  refine tm_mono fun H => ?_
  rw [← EW_loc H _ h (loc_gainS θ c n')]
  exact EW_mono H _ h0 h1 unif_nonneg fun s => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.2 h) fun t _ _ => gain_nonneg _

theorem optValue_nonneg (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c) (hc : c < θ) (m n : ℕ) :
    0 ≤ optValue θ c m n := by
  rw [optValue_eq h0 h1 hc0 hc]
  exact tm_nonneg fun H => EW_nonneg H _ h0 h1 unif_nonneg fun s =>
    Finset.sum_nonneg fun t _ => gain_nonneg _

/-- The rule makes the same trades on a prefix as on the whole record. -/
theorem prob_few_trades_mono (h0 : 0 < θ) (h1 : θ < 1) (hc : c < θ) {n n' : ℕ} (h : n' ≤ n)
    (b : ℝ) : prob (hiddenProb θ m n) {x | tradeCount θ c x < b} ≤
      prob (hiddenProb θ m n') {x | tradeCount θ c x < b} := by
  have e : ∀ j, prob (hiddenProb θ m j) {x | tradeCount θ c x < b} =
      tableMean fun H : Table m => EW θ H (unif m) j fun s => ind (tradeS θ c m j s < b) := by
    intro j
    rw [prob_eq_mean, ← mean_hidden]
    refine Finset.sum_congr rfl fun x _ => ?_
    beta_reduce
    rw [← tradeCount_eq h0 h1 hc]; rfl
  rw [e, e]
  refine tm_mono fun H => ?_
  rw [← EW_loc H _ h (f := fun s => ind (tradeS θ c m n' s < b)) ((loc_tradeS θ c n').comp fun z => ind (z < b))]
  refine EW_mono H _ h0 h1 unif_nonneg fun s => ind_mono fun hs => lt_of_le_of_lt ?_ hs
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h) fun t _ _ =>
    ind_nonneg _

/-- The prefix that is used for a long record. -/
noncomputable def prefixLen (θ c : ℝ) (n : ℕ → ℕ) (m : ℕ) : ℕ := min (n m) ⌊m * profitScale θ c m⌋₊

theorem prefixLen_le (θ c : ℝ) (n : ℕ → ℕ) (m : ℕ) : (prefixLen θ c n m : ℝ) ≤ m * profitScale θ c m := by
  have := profitScale_pos θ c m
  exact (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le (by positivity))

theorem load_prefix_tendsto (θ c : ℝ) {n : ℕ → ℕ}
    (hn : Tendsto (fun m => (n m : ℝ) / profitScale θ c m) atTop atTop) :
    Tendsto (fun m => load θ c m (prefixLen θ c n m)) atTop atTop := by
  have h1 : Tendsto (fun m : ℕ => (m : ℝ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun m => (prefixLen θ c n m : ℝ) / profitScale θ c m) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [hn.eventually_ge_atTop b, h1.eventually_ge_atTop b] with m a1 a2
    have hs := one_le_profitScale θ c m
    have hs0 := profitScale_pos θ c m
    rw [le_div_iff₀ hs0] at a1 ⊢
    rw [prefixLen, Nat.cast_min]
    refine le_min a1 ?_
    have := (Nat.lt_floor_add_one (m * profitScale θ c m)).le
    nlinarith
  simp only [load_eq]
  exact (tendsto_pow_atTop (by omega)).comp h2

/-- **Long records have many trades.** -/
theorem prob_few_trades_tendsto (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c) (hc : c < θ) {n : ℕ → ℕ}
    (hn : Tendsto (fun m => (n m : ℝ) / profitScale θ c m) atTop atTop) :
    Tendsto (fun m => prob (hiddenProb θ m (n m)) {x | tradeCount θ c x <
      limitConst θ c / 2 * load θ c m (prefixLen θ c n m)}) atTop (𝓝 0) := by
  have hl := load_prefix_tendsto θ c hn
  have hB := limitConst_pos h0 h1 c
  have t := ((uniform_trades_and_value θ c h0 h1 hc0 hc).2.2 (prefixLen θ c n)
    (Eventually.of_forall fun m => prefixLen_le θ c n m) hl _ (half_pos hB)).1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall fun m => prob_nonneg (hiddenProb_nonneg h0 h1) _) ?_
  filter_upwards [hl.eventually_gt_atTop 0] with m hm
  refine (prob_few_trades_mono h0 h1 hc (min_le_left _ _) _).trans
    (prob_mono (hiddenProb_nonneg h0 h1) fun x hx => ?_)
  have hx : tradeCount θ c x < limitConst θ c / 2 * load θ c m (prefixLen θ c n m) := hx
  rw [← div_lt_iff₀ hm] at hx
  change limitConst θ c / 2 ≤
    |tradeCount θ c x / load θ c m (prefixLen θ c n m) - limitConst θ c|
  exact le_abs.2 (Or.inr (by linarith))

end DetectionPrecedesProfit
