/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import DetectionPrecedesProfit.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The predictable gain and the optimal rule

For `0 < θ < 1`, the conditional mean under `P_θ` of the tick at time `t`, given the signs before it, is
`θ * tanh (S_t * artanh θ)`. This file proves this in the form `predictable_gain`, and derives
`optimal_rule` from it for `0 ≤ c < θ`.
-/

@[expose] public section

namespace DetectionPrecedesProfit

open MeasureTheory Filter Topology

variable {m n : ℕ} {θ : ℝ}

/-! ## The score on strings -/

/-- The sum of the ticks at the earlier times with the same word as time `t`. -/
def scoreS (m : ℕ) (s : Str) (t : ℕ) : ℤ :=
  ∑ i ∈ Finset.range t with win m s i = win m s t, ((s (m + i) : Sign) : ℤ)

theorem score_eq (x : Record m n) (t : Fin n) : score x t = scoreS m (ext x) t := by
  have ht := t.isLt
  rw [score, scoreS, Finset.sum_filter, Finset.sum_filter]
  have h : ∀ i : Fin n, (if i < t ∧ context x i = context x t then ((tick x i : Sign) : ℤ) else 0) =
      if (i : ℕ) < t ∧ win m (ext x) i = win m (ext x) t then ((ext x (m + i) : Sign) : ℤ) else 0 := by
    intro i
    rw [context_eq, context_eq, tick_eq]
    rfl
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range fun i => if i < (t : ℕ) ∧ win m (ext x) i = win m (ext x) t then
    ((ext x (m + i) : Sign) : ℤ) else 0]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 ht.le)]
  · exact Finset.sum_congr rfl fun i hi => by simp only [Finset.mem_range.1 hi, true_and]
  · intro i _ hi
    rw [ite_eq_right fun h => hi (Finset.mem_range.2 h.1)]

theorem loc_scoreS (t : ℕ) : Loc (m + t) fun s => scoreS m s t := by
  intro s s' h
  have hw : ∀ i, i ≤ t → win m s i = win m s' i := fun i hi => loc_win (by omega) s s' h
  simp only [scoreS, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [hw i hi.le, hw t le_rfl, h (m + i) (by omega)]

/-- The conditional mean `θ * tanh (S * artanh θ)` of a tick, for the score `S`. -/
noncomputable def tickMean (θ : ℝ) (S : ℤ) : ℝ := θ * Real.tanh ((S : ℝ) * Real.artanh θ)

/-! ## The posterior law of one entry -/

theorem exists_pr_eq_exp (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ a : Sign, pr θ a = κ * Real.exp (signVal a * Real.artanh θ) := by
  have hE := Real.exp_pos (Real.artanh θ)
  have hsq : Real.exp (Real.artanh θ) * Real.exp (Real.artanh θ) = (1 + θ) / (1 - θ) := by
    rw [Real.exp_artanh ⟨by linarith, h1⟩, Real.mul_self_sqrt]
    exact div_nonneg (by linarith) (by linarith)
  have hm : 1 - θ ≠ 0 := by linarith
  refine ⟨qq θ / Real.exp (Real.artanh θ), div_pos (qq_pos h0) hE, fun a => ?_⟩
  rcases Int.units_eq_one_or a with h | h
  · rw [h, pr_one, signVal_one, one_mul]; field_simp
  · rw [h, pr_neg_one, signVal_neg_one, neg_one_mul, Real.exp_neg, ← div_eq_mul_inv, div_div, hsq,
      qq]
    have : 1 + θ ≠ 0 := by linarith
    field_simp
    ring

/-- **The predictable mean**, for one string: average the entry of the word at time `t` over the
table, with the weight of the ticks before time `t`. -/
theorem tm_wt_mul_entry (h0 : 0 < θ) (h1 : θ < 1) (s : Str) (t : ℕ) :
    θ * (tableMean fun H : Table m => wt θ H s 0 t * signVal (H (win m s t))) =
      tickMean θ (scoreS m s t) * tableMean fun H : Table m => wt θ H s 0 t := by
  classical
  obtain ⟨κ, hκ, hpr⟩ := exists_pr_eq_exp h0 h1
  set w := win m s t with hw
  set I := (Finset.range t).filter fun i => win m s i = w with hI
  set J := (Finset.range t).filter fun i => ¬win m s i = w with hJ
  set F : Table m → ℝ := fun H => ∏ i ∈ J, pr θ (H (win m s i) * s (m + i)) with hF
  set g : Sign → ℝ := fun a => ∏ i ∈ I, pr θ (a * s (m + i)) with hg
  have hsplit : ∀ H : Table m, wt θ H s 0 t = F H * g (H w) := by
    intro H
    rw [wt, ← Finset.range_eq_Ico, ← Finset.prod_filter_mul_prod_filter_not (Finset.range t)
      (fun i => win m s i = w), mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  have hdep : DependsOn F {v | v ≠ w} := by
    intro H H' h
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [h (win m s i) (Finset.mem_filter.1 hi).2]
  have hwn : w ∉ {v : Word m | v ≠ w} := fun h => h rfl
  have hS : ∑ i ∈ I, signVal (s (m + i)) = (scoreS m s t : ℝ) := by
    rw [scoreS]; push_cast; rfl
  have hgv : ∀ a : Sign, g a = κ ^ I.card * Real.exp (signVal a * (scoreS m s t * Real.artanh θ)) := by
    intro a
    simp only [hg, hpr, Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, signVal_mul]
    rw [← hS, Finset.sum_mul, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by ring
  have e1 := tm_mul_entry hdep hwn fun a => g a * signVal a
  have e2 := tm_mul_entry hdep hwn g
  have e3 : (tableMean fun H : Table m => wt θ H s 0 t * signVal (H w)) =
      tableMean fun H => F H * (g (H w) * signVal (H w)) :=
    tm_congr fun H => by rw [hsplit]; ring
  rw [e3, e1, tm_congr hsplit, e2, hgv, hgv, signVal_one, signVal_neg_one, one_mul, neg_one_mul,
    tickMean, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have : Real.exp (scoreS m s t * Real.artanh θ) + Real.exp (-(scoreS m s t * Real.artanh θ)) ≠ 0 :=
    by positivity
  field_simp
  ring

/-- **The predictable mean**, averaged over walks, with any weight `g` that is known before the tick
at time `t`. -/
theorem tm_EW_tick (h0 : 0 < θ) (h1 : θ < 1) {t : ℕ} (ht : t < n) {g : Str → ℝ} (hg : Loc (m + t) g) :
    (tableMean fun H : Table m => EW θ H (unif m) n fun s => g s * signVal (s (m + t))) =
      tableMean fun H : Table m => EW θ H (unif m) n fun s => g s * tickMean θ (scoreS m s t) := by
  have e1 : ∀ H : Table m, (EW θ H (unif m) n fun s => g s * signVal (s (m + t))) =
      EW θ H (unif m) t fun s => g s * (θ * signVal (H (win m s t))) := by
    intro H
    rw [EW_loc H _ (n := t + 1) ht ((hg.mono (by omega)).mul ((loc_sign (by omega)).comp signVal)),
      EW_succ]
    refine EW_congr H _ fun s => ?_
    simp only [hg.update, Function.update_self, sum_signs]
    rcases Int.units_eq_one_or (H (win m s t)) with h | h <;>
      simp only [h, mul_one, mul_neg, neg_neg, pr_one, pr_neg_one, signVal_one, signVal_neg_one,
        qq] <;> ring
  have e2 : ∀ H : Table m, (EW θ H (unif m) n fun s => g s * tickMean θ (scoreS m s t)) =
      EW θ H (unif m) t fun s => g s * tickMean θ (scoreS m s t) := fun H =>
    EW_loc H _ ht.le (hg.mul ((loc_scoreS t).comp _))
  simp only [e1, e2]
  rw [tm_EW_dep, tm_EW]
  refine SS_congr fun s => ?_
  have h := tm_wt_mul_entry (m := m) h0 h1 s t
  have e3 : (tableMean fun H : Table m => wt θ H s 0 t * (g s * (θ * signVal (H (win m s t))))) =
      g s * (θ * tableMean fun H : Table m => wt θ H s 0 t * signVal (H (win m s t))) := by
    rw [← tm_mul_left, ← tm_mul_left]
    exact tm_congr fun H => by ring
  rw [e3, h]
  ring

/-- The same statement for functions of the record. -/
theorem mean_mul_tick (h0 : 0 < θ) (h1 : θ < 1) (t : Fin n) {F : Record m n → ℝ}
    (hF : ∀ x y, AgreeBefore t x y → F x = F y) :
    mean (hiddenProb θ m n) (fun x => F x * signVal (tick x t)) =
      mean (hiddenProb θ m n) fun x => F x * tickMean θ (score x t) := by
  have hl : Loc (m + t) fun s => F (rst m n s) := fun s s' h => hF _ _ fun i hi => h i hi
  have h := tm_EW_tick (m := m) h0 h1 t.isLt hl
  rw [← mean_hidden, ← mean_hidden] at h
  simp only [rst_ext, ← tick_eq, ← score_eq] at h
  exact h

theorem AgreeBefore.score {x y : Record m n} {t : Fin n} (h : AgreeBefore t x y) :
    score x t = score y t := by
  rw [score_eq, score_eq]
  refine loc_scoreS (t : ℕ) _ _ fun i hi => ?_
  have hi' : i < m + n := by omega
  rw [ext, ext, dite_eq_left hi', dite_eq_left hi']
  exact h ⟨i, hi'⟩ hi

/-- **The predictable gain.** Let `0 < θ < 1`, let `z` be a record and let `t` be a time. Let `A` be
the event that the record agrees with `z` before the tick at time `t`.
1. `A` has positive probability under `P_θ`, and the conditional mean of the tick at time `t` given
   `A` is `θ * tanh (S_t * artanh θ)`, with `S_t` computed from `z`.
2. On a second visit, that is, when exactly one earlier time has the same context, the absolute
   value of this conditional mean is `θ ^ 2`. -/
theorem predictable_gain (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) {m n : ℕ} (z : Record m n)
    (t : Fin n) :
    0 < prob (hiddenProb θ m n) {x | AgreeBefore t z x} ∧
    mean (hiddenProb θ m n) ({x | AgreeBefore t z x}.indicator fun x => signVal (tick x t)) =
      θ * Real.tanh ((score z t : ℝ) * Real.artanh θ) *
        prob (hiddenProb θ m n) {x | AgreeBefore t z x} ∧
    ({i : Fin n | i < t ∧ context z i = context z t}.ncard = 1 →
      |θ * Real.tanh ((score z t : ℝ) * Real.artanh θ)| = θ ^ 2) := by
  classical
  have hmem : z ∈ {x | AgreeBefore t z x} := fun _ _ => rfl
  refine ⟨?_, ?_, fun h => ?_⟩
  · refine (hiddenProb_pos h0 h1 z).trans_le ?_
    rw [← Set.indicator_of_mem hmem (hiddenProb θ m n)]
    exact Finset.single_le_sum (f := fun x => {x | AgreeBefore t z x}.indicator (hiddenProb θ m n) x)
      (fun x _ => Set.indicator_nonneg (fun x _ => hiddenProb_nonneg h0 h1 x) x) (Finset.mem_univ z)
  · have h := mean_mul_tick (n := n) h0 h1 t (F := fun x => ind (AgreeBefore t z x))
      fun x y hxy => congrArg ind (propext ⟨fun h i hi => (h i hi).trans (hxy i hi),
        fun h i hi => (h i hi).trans (hxy i hi).symm⟩)
    have e1 : ({x | AgreeBefore t z x}.indicator fun x => signVal (tick x t)) =
        fun x => ind (AgreeBefore t z x) * signVal (tick x t) := by
      funext x
      by_cases hx : AgreeBefore t z x
      · rw [Set.indicator_of_mem (by exact hx), ind_true hx, one_mul]
      · rw [Set.indicator_of_notMem (by exact hx), ind_false hx, zero_mul]
    rw [e1, h, prob_eq_mean, ← mean_mul_left]
    refine Finset.sum_congr rfl fun x _ => congrArg _ ?_
    beta_reduce
    by_cases hx : AgreeBefore t z x
    · rw [hx.score]; exact mul_comm _ _
    · rw [ind_false hx, zero_mul]
      exact (mul_eq_zero_of_right _ (ind_false (by exact hx))).symm
  · obtain ⟨i, hi⟩ := Set.ncard_eq_one.1 h
    have hs : score z t = ((tick z i : Sign) : ℤ) := by
      rw [score, show (Finset.univ.filter fun i : Fin n => i < t ∧ context z i = context z t) = {i}
        from ?_, Finset.sum_singleton]
      ext j
      have := Set.ext_iff.1 hi j
      simpa using this
    have ha : Real.tanh (Real.artanh θ) = θ := Real.tanh_artanh ⟨by linarith, h1⟩
    rw [hs]
    rcases Int.units_eq_one_or (tick z i) with h | h <;> rw [h]
    · simp only [Units.val_one, Int.cast_one, one_mul, ha]
      rw [abs_of_nonneg (by positivity), sq]
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        Real.tanh_neg, ha, mul_neg, abs_neg]
      rw [abs_of_nonneg (by positivity), sq]

/-! ## The optimal rule -/

theorem tanh_mono {x y : ℝ} (h : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_le_div_iff₀ (Real.cosh_pos x) (Real.cosh_pos y)]
  have := Real.sinh_nonneg_iff.2 (sub_nonneg.2 h)
  rw [Real.sinh_sub] at this
  linarith

theorem tanh_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ Real.tanh x := by
  have := tanh_mono h
  rwa [Real.tanh_zero] at this

theorem edge_mono (h0 : 0 < θ) {i j : ℕ} (h : i ≤ j) : edge θ i ≤ edge θ j := by
  have ha : 0 ≤ Real.artanh θ := Real.artanh_nonneg h0.le
  have hij : (i : ℝ) ≤ j := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_left (tanh_mono
    (mul_le_mul_of_nonneg_right hij ha)) h0.le

theorem edge_lt (h0 : 0 < θ) (j : ℕ) : edge θ j < θ :=
  mul_lt_of_lt_one_right h0 (Real.tanh_lt_one _)

theorem abs_tickMean (h0 : 0 < θ) (S : ℤ) : |tickMean θ S| = edge θ S.natAbs := by
  have ha : 0 ≤ Real.artanh θ := Real.artanh_nonneg h0.le
  have hn : ((S.natAbs : ℕ) : ℝ) = |(S : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [tickMean, edge, abs_mul, abs_of_pos h0, hn]
  rcases le_total 0 S with h | h
  · have h' : (0 : ℝ) ≤ S := by exact_mod_cast h
    rw [abs_of_nonneg h', abs_of_nonneg (tanh_nonneg (mul_nonneg h' ha))]
  · have h' : (S : ℝ) ≤ 0 := by exact_mod_cast h
    rw [abs_of_nonpos h', neg_mul, Real.tanh_neg, abs_of_nonpos]
    have := tanh_nonneg (mul_nonneg (neg_nonneg.2 h') ha)
    rw [neg_mul, Real.tanh_neg] at this
    linarith

/-- The best expected gain on a tick with score `S`. -/
noncomputable def gain (θ c : ℝ) (S : ℤ) : ℝ := max (|tickMean θ S| - c) 0

/-- The position of the optimal rule for the score `S`. -/
noncomputable def pos (θ c : ℝ) (S : ℤ) : ℝ :=
  if (threshold θ c : ℤ) ≤ |S| then ((S.sign : ℤ) : ℝ) else 0

theorem bestRule_eq (c : ℝ) (x : Record m n) (t : Fin n) :
    bestRule θ c x t = pos θ c (score x t) := rfl

theorem threshold_pos {c : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hc : c < θ) : 1 ≤ threshold θ c :=
  (threshold_isLeast h0 h1 hc).1.1

theorem abs_pos_le (c : ℝ) (S : ℤ) : |pos θ c S| ≤ 1 := by
  rw [pos]
  split_ifs
  · rcases Int.sign_trichotomy S with h | h | h <;> simp [h]
  · simp

theorem abs_pos_eq {c : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hc : c < θ) (S : ℤ) :
    |pos θ c S| = ind ((threshold θ c : ℤ) ≤ |S|) := by
  have hk := threshold_pos h0 h1 hc
  rw [pos]
  split_ifs with h
  · have hS : S ≠ 0 := by rintro rfl; simp at h; omega
    rw [ind_true h]
    rcases lt_or_gt_of_ne hS with h' | h'
    · rw [Int.sign_eq_neg_one_of_neg h']; simp
    · rw [Int.sign_eq_one_of_pos h']; simp
  · rw [ind_false h, abs_zero]

theorem sign_mul_tickMean (h0 : 0 < θ) (S : ℤ) :
    ((S.sign : ℤ) : ℝ) * tickMean θ S = |tickMean θ S| := by
  have ha : 0 ≤ Real.artanh θ := Real.artanh_nonneg h0.le
  rcases lt_trichotomy S 0 with h | h | h
  · have h' : (S : ℝ) ≤ 0 := by exact_mod_cast h.le
    have := tanh_nonneg (mul_nonneg (neg_nonneg.2 h') ha)
    rw [neg_mul, Real.tanh_neg] at this
    rw [Int.sign_eq_neg_one_of_neg h, tickMean, abs_of_nonpos]
    · push_cast; ring
    · nlinarith
  · rw [h, tickMean]; simp
  · have h' : (0 : ℝ) ≤ S := by exact_mod_cast h.le
    rw [Int.sign_eq_one_of_pos h, tickMean, abs_of_nonneg]
    · push_cast; ring
    · exact mul_nonneg h0.le (tanh_nonneg (mul_nonneg h' ha))

/-- Trade exactly when the predictable gain exceeds the cost. -/
theorem pos_gain {c : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c) (hc : c < θ) (S : ℤ) :
    pos θ c S * tickMean θ S - c * |pos θ c S| = gain θ c S := by
  obtain ⟨⟨hk, hk'⟩, hmin⟩ := threshold_isLeast h0 h1 hc
  rw [abs_pos_eq h0 h1 hc, pos, gain]
  have hn : |S| = (S.natAbs : ℤ) := (Int.natCast_natAbs S).symm
  split_ifs with h
  · rw [ind_true h, sign_mul_tickMean h0, max_eq_left, mul_one]
    rw [abs_tickMean h0]
    rw [hn] at h
    linarith [edge_mono h0 (show threshold θ c ≤ S.natAbs by exact_mod_cast h)]
  · rw [ind_false h, max_eq_right]
    · ring
    rw [abs_tickMean h0]
    rw [hn] at h
    have h : S.natAbs < threshold θ c := by exact_mod_cast not_le.1 h
    rcases Nat.eq_zero_or_pos S.natAbs with h2 | h2
    · rw [h2, edge]; simp [hc0]
    · by_contra h3
      exact absurd (hmin ⟨h2, by linarith⟩) (not_le.2 h)

theorem le_gain {c f S : ℝ} (hf : |f| ≤ 1) : f * S - c * |f| ≤ max (|S| - c) 0 := by
  have h1 : f * S ≤ |f| * |S| := by rw [← abs_mul]; exact le_abs_self _
  have h2 := abs_nonneg f
  rcases le_total (|S| - c) 0 with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

/-- The expected net profit of positions that are known in advance. -/
theorem mean_netProfit (h0 : 0 < θ) (h1 : θ < 1) (c : ℝ) {f : Record m n → Fin n → ℝ}
    (hf : ∀ x y t, AgreeBefore t x y → f x t = f y t) :
    mean (hiddenProb θ m n) (netProfit c f) =
      mean (hiddenProb θ m n) fun x => ∑ t, (f x t * tickMean θ (score x t) - c * |f x t|) := by
  have hsum : ∀ g : Record m n → Fin n → ℝ, mean (hiddenProb θ m n) (fun x => ∑ t, g x t) =
      ∑ t, mean (hiddenProb θ m n) fun x => g x t := by
    intro g
    simp only [mean, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hsum]
  have e : netProfit c f = fun x : Record m n =>
      ∑ t : Fin n, (f x t * signVal (tick x t) - c * |f x t|) := rfl
  rw [e, hsum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mean_sub, mean_sub, mean_mul_tick h0 h1 t fun x y h => hf x y t h]

theorem bestRule_predictable (c : ℝ) {x y : Record m n} {t : Fin n} (h : AgreeBefore t x y) :
    bestRule θ c x t = bestRule θ c y t := by rw [bestRule_eq, bestRule_eq, h.score]

/-- The expected net profit of the rule `f*` is the mean of the sum of the predictable gains. -/
theorem mean_bestRule {c : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c) (hc : c < θ) :
    mean (hiddenProb θ m n) (netProfit c (bestRule θ c)) =
      mean (hiddenProb θ m n) fun x => ∑ t, gain θ c (score x t) := by
  rw [mean_netProfit h0 h1 c (f := bestRule θ c) fun x y t h => bestRule_predictable c h]
  simp only [bestRule_eq, pos_gain h0 h1 hc0 hc]

/-- A bound for all positions without a seed holds for all strategies. -/
theorem expectedProfit_le.{u} {c B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ f : Record m n → Fin n → ℝ, (∀ x t, |f x t| ≤ 1) →
      (∀ x y t, AgreeBefore t x y → f x t = f y t) → mean (hiddenProb θ m n) (netProfit c f) ≤ B)
    {Ω : Type u} [MeasurableSpace Ω] (ρ : Measure Ω) (f : Ω → Record m n → Fin n → ℝ)
    (hρ : IsProbabilityMeasure ρ) (hf : IsStrategy f) : expectedProfit θ c ρ f ≤ B := by
  have h := fun ω => hle (f ω) (hf.bounded ω) (hf.predictable ω)
  rw [expectedProfit]
  by_cases hi : Integrable (fun ω => mean (hiddenProb θ m n) (netProfit c (f ω))) ρ
  · refine (integral_mono hi (integrable_const _) h).trans (le_of_eq ?_)
    simp
  · rw [integral_undef hi]; exact hB

/-- **The optimal rule.** Let `0 < θ < 1` and `0 ≤ c < θ`. For all `m` and `n`, the rule `f*` is a
strategy that needs no seed, its expected net profit is the supremum `V_{m,n}`, and no strategy does
better, whatever the probability space of its seed. -/
theorem optimal_rule.{u} (θ c : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c) (hc : c < θ)
    (m n : ℕ) :
    IsStrategy (fun (_ : Unit) (x : Record m n) => bestRule θ c x) ∧
    mean (hiddenProb θ m n) (netProfit c (bestRule θ c)) = optValue θ c m n ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (ρ : Measure Ω) (f : Ω → Record m n → Fin n → ℝ),
      IsProbabilityMeasure ρ → IsStrategy f →
        expectedProfit θ c ρ f ≤ mean (hiddenProb θ m n) (netProfit c (bestRule θ c)) := by
  have hst : IsStrategy (fun (_ : Unit) (x : Record m n) => bestRule θ c x) :=
    ⟨fun _ _ => measurable_const, fun _ x t => abs_pos_le c (score x t),
      fun _ _ _ _ h => bestRule_predictable c h⟩
  have hB : 0 ≤ mean (hiddenProb θ m n) (netProfit c (bestRule θ c)) := by
    rw [mean_bestRule h0 h1 hc0 hc]
    exact mean_nonneg (hiddenProb_nonneg h0 h1) fun x =>
      Finset.sum_nonneg fun t _ => le_max_right _ _
  have hle : ∀ f : Record m n → Fin n → ℝ, (∀ x t, |f x t| ≤ 1) →
      (∀ x y t, AgreeBefore t x y → f x t = f y t) →
      mean (hiddenProb θ m n) (netProfit c f) ≤
        mean (hiddenProb θ m n) (netProfit c (bestRule θ c)) := by
    intro f hf1 hf2
    rw [mean_bestRule h0 h1 hc0 hc, mean_netProfit h0 h1 c hf2]
    exact mean_mono (hiddenProb_nonneg h0 h1) fun x =>
      Finset.sum_le_sum fun t _ => le_gain (hf1 x t)
  refine ⟨hst, ?_, fun Ω _ ρ f hρ hf => expectedProfit_le hB hle ρ f hρ hf⟩
  refine (IsGreatest.csSup_eq ⟨?_, ?_⟩).symm
  · refine ⟨Unit, inferInstance, Measure.dirac (), fun _ x => bestRule θ c x, inferInstance, hst, ?_⟩
    rw [expectedProfit]; simp
  · rintro v ⟨Ω, _, ρ, f, hρ, hf, rfl⟩
    exact expectedProfit_le hB hle ρ f hρ hf

end DetectionPrecedesProfit
