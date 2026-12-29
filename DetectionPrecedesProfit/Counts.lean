/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Rule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting repeated words

For `1 ≤ k`, `YY m k n` counts increasing `(k + 1)`-tuples of times below `n` with the same word whose
first `k` ticks agree. At `k = 0` each singleton is counted once for each of the two signs, so
`YY m 0 n s = 2 * n`.
`CC m k n` is the number of all increasing `(k + 2)`-tuples of times below
`n` that have the same word. Let `0 < θ < 1`, `c < θ` and `k = threshold θ c`. On every string the
number of trades of the rule `f*` differs from `YY m k n` by at most `2 (k + 1) CC m k n`
(`trade_compare`). If also `0 ≤ c`, its predictable net gain differs from `(g_k - c) YY m k n` by at
most the same amount (`gain_compare`). The mean of such a count, for a given table, satisfies a
recursion over the first time of the tuple.
-/

@[expose] public section

namespace DetectionPrecedesProfit

variable {m : ℕ} {θ : ℝ}

/-! ## Counting in one sequence -/

open Classical in
/-- The number of `i < t` with `a i`. -/
noncomputable def cnt (a : ℕ → Prop) (t : ℕ) : ℕ := ((Finset.range t).filter a).card

theorem cnt_zero (a : ℕ → Prop) : cnt a 0 = 0 := rfl

open Classical in
theorem cnt_succ (a : ℕ → Prop) (t : ℕ) : cnt a (t + 1) = cnt a t + if a t then 1 else 0 := by
  classical
  rw [cnt, cnt, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

open Classical in
theorem cnt_succ' (a : ℕ → Prop) (t : ℕ) :
    cnt a (t + 1) = (if a 0 then 1 else 0) + cnt (fun i => a (i + 1)) t := by
  induction t with
  | zero => rw [cnt_succ, cnt_zero, cnt_zero, add_comm]
  | succ t ih => rw [cnt_succ, ih, cnt_succ _ t, add_assoc]

theorem cnt_le (a : ℕ → Prop) (t : ℕ) : cnt a t ≤ t := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range t)

theorem cnt_mono (a : ℕ → Prop) {t t' : ℕ} (h : t ≤ t') : cnt a t ≤ cnt a t' := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 h))

/-- The number of increasing `(k + 1)`-tuples of times below `n` where the first `k` times satisfy
`a` and the last satisfies `b`. -/
noncomputable def tup (k n : ℕ) (a b : ℕ → Prop) : ℝ :=
  ∑ t ∈ Finset.range n, ind (b t) * ((cnt a t).choose k : ℝ)

theorem tup_nonneg (k n : ℕ) (a b : ℕ → Prop) : 0 ≤ tup k n a b :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (Nat.cast_nonneg _)

theorem tup_succ_succ (k n : ℕ) (a b : ℕ → Prop) :
    tup (k + 1) (n + 1) a b = ind (a 0) * tup k n (fun i => a (i + 1)) (fun i => b (i + 1)) +
      tup (k + 1) n (fun i => a (i + 1)) fun i => b (i + 1) := by
  rw [tup, Finset.sum_range_succ', cnt_zero, Nat.choose_zero_succ, Nat.cast_zero, mul_zero, add_zero,
    tup, tup, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [cnt_succ']
  by_cases h : a 0
  · rw [ite_eq_left h, ind_true h, add_comm 1, Nat.choose_succ_succ]
    push_cast; ring
  · rw [ite_eq_right h, ind_false h, zero_add]; ring

/-- Sum over the first time of the tuple. -/
theorem tup_unroll (k n : ℕ) (a b : ℕ → Prop) :
    tup (k + 1) n a b = ∑ t ∈ Finset.range n, ind (a t) *
      tup k (n - t - 1) (fun i => a (i + (t + 1))) fun i => b (i + (t + 1)) := by
  induction n generalizing a b with
  | zero => simp [tup]
  | succ n ih =>
    rw [tup_succ_succ, ih, Finset.sum_range_succ', add_comm]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show n + 1 - (t + 1) - 1 = n - t - 1 by omega]
    rfl

/-! ## Words of a string -/

/-- The word at time `i` is `y`, and the tick at time `i` satisfies `w`. -/
def Mk (w : Sign → Prop) (y : Word m) (s : Str) (i : ℕ) : Prop := win m s i = y ∧ w (s (m + i))

/-- The number of increasing `(k + 1)`-tuples of times below `n` with word `y`, where the first `k`
ticks satisfy `w`. -/
noncomputable def QQ (k n : ℕ) (w : Sign → Prop) (y : Word m) (s : Str) : ℝ :=
  tup k n (Mk w y s) fun i => win m s i = y

theorem QQ_nonneg (k n : ℕ) (w : Sign → Prop) (y : Word m) (s : Str) : 0 ≤ QQ k n w y s :=
  tup_nonneg _ _ _ _

theorem QQ_unroll (k n : ℕ) (w : Sign → Prop) (y : Word m) (s : Str) :
    QQ (k + 1) n w y s = ∑ t ∈ Finset.range n, ind (Mk w y s t) *
      QQ k (n - t - 1) w y (drop (t + 1) s) := by
  rw [QQ, tup_unroll]
  refine Finset.sum_congr rfl fun t _ => congrArg _ ?_
  rw [QQ]
  congr 1
  · funext i
    rw [Mk, Mk, win_drop, drop, add_comm i, show m + (t + 1 + i) = t + 1 + (m + i) by omega]
  · funext i
    rw [win_drop, add_comm i]

theorem loc_mk (w : Sign → Prop) (y : Word m) {i L : ℕ} (h : m + i < L) :
    Loc L fun s => Mk w y s i :=
  (loc_win (by omega)).comp₂ (loc_sign h) fun v e => v = y ∧ w e

theorem loc_cnt {a : Str → ℕ → Prop} {L t : ℕ} (h : ∀ i < t, Loc L fun s => a s i) :
    Loc L fun s => cnt (a s) t := by
  classical
  intro s s' hs
  exact congrArg Finset.card (Finset.filter_congr fun i hi =>
    iff_of_eq (h i (Finset.mem_range.1 hi) s s' hs))

theorem loc_QQ (k n : ℕ) (w : Sign → Prop) (y : Word m) : Loc (m + n) (QQ k n w y) := by
  unfold QQ tup
  refine Loc.sum _ fun t ht => ?_
  have ht := Finset.mem_range.1 ht
  exact (((loc_win (by omega)).comp (· = y)).ind).mul
    ((loc_cnt fun i hi => loc_mk w y (by omega)).comp fun c => ((c.choose k : ℕ) : ℝ))

/-! ## The recursion for the mean -/

theorem EW_sum_win (H : Table m) (a : Word m → ℝ) (n t : ℕ) (f : Str → ℝ) (φ : Word m → ℝ) :
    ∑ z, EW θ H a n (fun s => if win m s t = z then f s else 0) * φ z =
      EW θ H a n fun s => f s * φ (win m s t) := by
  simp only [← EW_mul_right, ← EW_sum]
  refine EW_congr H a fun s => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem EW_QQ_zero (H : Table m) (a : Word m → ℝ) (n : ℕ) (w : Sign → Prop) (y : Word m) :
    EW θ H a n (QQ 0 n w y) = ∑ t ∈ Finset.range n, Matrix.vecMul a (chain θ H ^ t) y := by
  have : ∀ s, QQ 0 n w y s = ∑ t ∈ Finset.range n, ind (win m s t = y) := fun s => by
    simp only [QQ, tup, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [EW_congr H a this, EW_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht := Finset.mem_range.1 ht
  rw [EW_loc H a ht.le ((loc_win (by omega)).comp (· = y)).ind, EW_ind_win]

theorem EW_QQ_succ (H : Table m) (a : Word m → ℝ) (k n : ℕ) (w : Sign → Prop) (y : Word m) :
    EW θ H a n (QQ (k + 1) n w y) = ∑ t ∈ Finset.range n, Matrix.vecMul a (chain θ H ^ t) y *
      ∑ e : Sign, ind (w e) * pr θ (H y * e) *
        EW θ H (single (shift y e)) (n - t - 1) (QQ k (n - t - 1) w y) := by
  rw [EW_congr H a (QQ_unroll k n w y), EW_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht := Finset.mem_range.1 ht
  have h := EW_markov (θ := θ) H a (t + 1) (n - t - 1) (f := fun s => ind (Mk w y s t))
    (loc_mk w y (by omega)).ind (loc_QQ k (n - t - 1) w y)
  rw [show t + 1 + (n - t - 1) = n by omega] at h
  rw [h, EW_sum_win H a (t + 1) (t + 1) _ fun z => EW θ H (single z) (n - t - 1)
    (QQ k (n - t - 1) w y), EW_succ, ← EW_ind_win, ← EW_mul_right]
  refine EW_congr H a fun s => ?_
  simp only [win_succ, Mk, win_update (Nat.le_of_eq (Nat.add_comm t m)), Function.update_self]
  by_cases hy : win m s t = y
  · rw [ind_true hy, one_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [hy, true_and]
    ring
  · rw [ind_false hy, zero_mul]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [ind_false fun h => hy h.1]
    ring

/-! ## Comparison with the trades -/

/-- The ticks at the earlier times with the same word that are equal to `e`. -/
noncomputable def nS (m : ℕ) (s : Str) (t : ℕ) (e : Sign) : ℕ := cnt (Mk (· = e) (win m s t) s) t

theorem scoreS_eq (s : Str) (t : ℕ) : scoreS m s t = (nS m s t 1 : ℤ) - nS m s t (-1) := by
  classical
  have h : ∀ (y : Word m) (t : ℕ), ∑ i ∈ Finset.range t with win m s i = y,
      ((s (m + i) : Sign) : ℤ) = (cnt (Mk (· = 1) y s) t : ℤ) - cnt (Mk (· = -1) y s) t := by
    intro y t
    simp only [Finset.sum_filter]
    induction t with
    | zero => simp [cnt_zero]
    | succ t ih =>
      rw [Finset.sum_range_succ, ih, cnt_succ, cnt_succ]
      by_cases hy : win m s t = y
      · rcases Int.units_eq_one_or (s (m + t)) with h | h
        · rw [ite_eq_left hy, ite_eq_left ⟨hy, h⟩, ite_eq_right fun h' => absurd (h.symm.trans h'.2)
            (by decide), h]
          push_cast; ring
        · rw [ite_eq_left hy, ite_eq_right fun h' => absurd (h.symm.trans h'.2) (by decide),
            ite_eq_left ⟨hy, h⟩, h]
          push_cast; ring
      · rw [ite_eq_right hy, ite_eq_right fun h => hy h.1, ite_eq_right fun h => hy h.1]
        push_cast; ring
  exact h _ t

theorem cnt_all_eq (s : Str) (t : ℕ) (y : Word m) :
    cnt (Mk (fun _ => True) y s) t = cnt (Mk (· = 1) y s) t + cnt (Mk (· = -1) y s) t := by
  classical
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [cnt_succ, cnt_succ, cnt_succ, ih]
    by_cases hy : win m s t = y
    · rcases Int.units_eq_one_or (s (m + t)) with h | h
      · rw [ite_eq_left ⟨hy, trivial⟩, ite_eq_left ⟨hy, h⟩,
          ite_eq_right fun h' => absurd (h.symm.trans h'.2) (by decide)]
        ring
      · rw [ite_eq_left ⟨hy, trivial⟩, ite_eq_right fun h' => absurd (h.symm.trans h'.2) (by decide),
          ite_eq_left ⟨hy, h⟩]
        ring
    · rw [ite_eq_right fun h => hy h.1, ite_eq_right fun h => hy h.1, ite_eq_right fun h => hy h.1]
      rfl

/-- For `k ≥ 1`, the number of marked `(k + 1)`-tuples that end at time `t`.
At `k = 0`, both signs count the empty selection, giving `2`. -/
noncomputable def markS (m k : ℕ) (s : Str) (t : ℕ) : ℝ :=
  ((nS m s t 1).choose k : ℝ) + ((nS m s t (-1)).choose k : ℝ)

/-- The number of tuples with one more time that end at time `t`. -/
noncomputable def longS (m k : ℕ) (s : Str) (t : ℕ) : ℝ :=
  ((cnt (Mk (fun _ => True) (win m s t) s) t).choose (k + 1) : ℝ)

/-- **One tick.** The common step of `trade_compare`, where `f` is the indicator of a trade as a
function of the score, and of `gain_compare`, where `f` is the predictable net gain. -/
theorem tick_compare {k : ℕ} (hk : 1 ≤ k) {f : ℤ → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hf0 : ∀ S, 0 ≤ f S) (hf1 : ∀ S, f S ≤ 1) (hlow : ∀ S : ℤ, |S| < k → f S = 0)
    (hat : ∀ S : ℤ, |S| = k → f S = γ) (s : Str) (t : ℕ) :
    |f (scoreS m s t) - γ * markS m k s t| ≤ 2 * (k + 1) * longS m k s t := by
  rw [scoreS_eq, markS, longS, cnt_all_eq]
  change |f ((nS m s t 1 : ℤ) - nS m s t (-1)) - _| ≤
    2 * (k + 1) * ((nS m s t 1 + nS m s t (-1)).choose (k + 1) : ℝ)
  generalize nS m s t 1 = a
  generalize nS m s t (-1) = b
  rcases lt_trichotomy (a + b) k with h | h | h
  · rw [Nat.choose_eq_zero_of_lt (by omega : a < k), Nat.choose_eq_zero_of_lt (by omega : b < k),
      Nat.choose_eq_zero_of_lt (by omega : a + b < k + 1), hlow _ (by rw [abs_lt]; omega)]
    simp
  · rw [Nat.choose_eq_zero_of_lt (by omega : a + b < k + 1)]
    by_cases ha : a = k
    · obtain rfl : b = 0 := by omega
      rw [ha, Nat.choose_self, Nat.choose_eq_zero_of_lt hk, hat _ (by simp)]
      simp
    by_cases hb : b = k
    · obtain rfl : a = 0 := by omega
      rw [hb, Nat.choose_self, Nat.choose_eq_zero_of_lt hk, hat _ (by simp)]
      simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : a < k), Nat.choose_eq_zero_of_lt (by omega : b < k),
        hlow _ (by rw [abs_lt]; omega)]
      simp
  · have h1 : (a + b).choose k ≤ (k + 1) * (a + b).choose (k + 1) := by
      have := Nat.choose_succ_right_eq (a + b) k
      rw [mul_comm (k + 1), this]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have h2 : a.choose k + b.choose k ≤ 2 * (a + b).choose k := by
      have := Nat.choose_le_choose k (Nat.le_add_right a b)
      have := Nat.choose_le_choose k (Nat.le_add_left b a)
      omega
    have h3 : 1 ≤ (a + b).choose k := Nat.choose_pos h.le
    have h1' : ((a + b).choose k : ℝ) ≤ (k + 1) * (a + b).choose (k + 1) := by exact_mod_cast h1
    have h2' : (a.choose k : ℝ) + b.choose k ≤ 2 * (a + b).choose k := by exact_mod_cast h2
    have h3' : (1 : ℝ) ≤ (a + b).choose k := by exact_mod_cast h3
    have h4 : 0 ≤ (a.choose k : ℝ) + b.choose k := by positivity
    have h5 : γ * ((a.choose k : ℝ) + b.choose k) ≤ (a.choose k : ℝ) + b.choose k :=
      mul_le_of_le_one_left h4 hγ1
    have h6 := mul_nonneg hγ0 h4
    have h7 := hf0 ((a : ℤ) - b)
    have h8 := hf1 ((a : ℤ) - b)
    rw [abs_le]
    constructor <;> linarith

/-- The marked count, over all increasing tuples. Unlike the count `Y` of the written proof, it has no
condition on the first time or on the gaps. -/
noncomputable def YY (m k n : ℕ) (s : Str) : ℝ := ∑ t ∈ Finset.range n, markS m k s t

/-- The count of the longer tuples. -/
noncomputable def CC (m k n : ℕ) (s : Str) : ℝ := ∑ t ∈ Finset.range n, longS m k s t

theorem sum_word_ind (y : Word m) (F : Word m → ℝ) : ∑ z, ind (y = z) * F z = F y := by
  rw [Finset.sum_eq_single y (fun z _ hz => by rw [ind_false hz.symm, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), ind_true rfl, one_mul]

theorem YY_eq (k n : ℕ) (s : Str) :
    YY m k n s = ∑ y : Word m, (QQ k n (· = 1) y s + QQ k n (· = -1) y s) := by
  simp only [YY, QQ, tup, ← Finset.sum_add_distrib, ← mul_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sum_word_ind (win m s t) fun y => ((cnt (Mk (· = 1) y s) t).choose k : ℝ) +
    ((cnt (Mk (· = -1) y s) t).choose k : ℝ)]
  rfl

theorem CC_eq (k n : ℕ) (s : Str) :
    CC m k n s = ∑ y : Word m, QQ (k + 1) n (fun _ => True) y s := by
  simp only [CC, QQ, tup]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sum_word_ind (win m s t) fun y => ((cnt (Mk (fun _ => True) y s) t).choose (k + 1) : ℝ)]
  rfl

theorem YY_nonneg (k n : ℕ) (s : Str) : 0 ≤ YY m k n s :=
  Finset.sum_nonneg fun _ _ => add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem CC_nonneg (k n : ℕ) (s : Str) : 0 ≤ CC m k n s :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem choose_cast_le_pow {a n k : ℕ} (h : a ≤ n) : (a.choose k : ℝ) ≤ (n : ℝ) ^ k := by
  exact_mod_cast (Nat.choose_le_pow a k).trans (Nat.pow_le_pow_left h k)

theorem YY_le (k n : ℕ) (s : Str) : YY m k n s ≤ 2 * (n : ℝ) ^ (k + 1) := by
  calc _ ≤ ∑ _t ∈ Finset.range n, 2 * (n : ℝ) ^ k := by
        refine Finset.sum_le_sum fun t ht => ?_
        have ht := (Finset.mem_range.1 ht).le
        have h : ∀ e, ((nS m s t e).choose k : ℝ) ≤ (n : ℝ) ^ k := fun e =>
          choose_cast_le_pow ((cnt_le _ _).trans ht)
        rw [markS]
        linarith [h 1, h (-1)]
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ]; ring

theorem CC_le (k n : ℕ) (s : Str) : CC m k n s ≤ (n : ℝ) ^ (k + 2) := by
  calc _ ≤ ∑ _t ∈ Finset.range n, (n : ℝ) ^ (k + 1) := by
        refine Finset.sum_le_sum fun t ht => ?_
        exact choose_cast_le_pow ((cnt_le _ _).trans (Finset.mem_range.1 ht).le)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ _ (k + 1)]; ring

theorem loc_YY (k n : ℕ) : Loc (m + n) (YY m k n) := by
  have h : YY m k n = fun s => ∑ y : Word m, (QQ k n (· = 1) y s + QQ k n (· = -1) y s) :=
    funext fun s => YY_eq k n s
  rw [h]
  exact Loc.sum _ fun y _ => (loc_QQ k n _ y).comp₂ (loc_QQ k n _ y) (· + ·)

/-- The number of trades among the first `n` ticks. -/
noncomputable def tradeS (θ c : ℝ) (m n : ℕ) (s : Str) : ℝ :=
  ∑ t ∈ Finset.range n, ind ((threshold θ c : ℤ) ≤ |scoreS m s t|)

/-- The predictable gain among the first `n` ticks. -/
noncomputable def gainS (θ c : ℝ) (m n : ℕ) (s : Str) : ℝ :=
  ∑ t ∈ Finset.range n, gain θ c (scoreS m s t)

variable {c : ℝ}

theorem trade_compare (h0 : 0 < θ) (h1 : θ < 1) (hc : c < θ) (n : ℕ) (s : Str) :
    |tradeS θ c m n s - YY m (threshold θ c) n s| ≤
      2 * (threshold θ c + 1) * CC m (threshold θ c) n s := by
  have hk := threshold_pos h0 h1 hc
  rw [tradeS, YY, CC, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  have h := tick_compare (m := m) hk (f := fun S => ind ((threshold θ c : ℤ) ≤ |S|)) (γ := 1)
    zero_le_one le_rfl (fun _ => ind_nonneg _) (fun _ => ind_le_one _)
    (fun S hS => ind_false (not_le.2 hS)) (fun S hS => ind_true hS.ge) s t
  rwa [one_mul] at h

theorem gain_nonneg (S : ℤ) : 0 ≤ gain θ c S := le_max_right _ _

theorem gain_eq_zero (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c) (hc : c < θ) {S : ℤ}
    (hS : |S| < threshold θ c) : gain θ c S = 0 := by
  rw [← pos_gain h0 h1 hc0 hc, abs_pos_eq h0 h1 hc, ind_false (not_le.2 hS), pos,
    ite_eq_right (not_le.2 hS)]
  ring

theorem gain_le_one (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c) (S : ℤ) : gain θ c S ≤ 1 := by
  refine max_le ?_ zero_le_one
  rw [abs_tickMean h0]
  linarith [edge_lt h0 S.natAbs]

theorem edge_threshold (h0 : 0 < θ) (h1 : θ < 1) (hc : c < θ) :
    0 < edge θ (threshold θ c) - c := by
  linarith [(threshold_isLeast h0 h1 hc).1.2]

theorem gain_ge (h0 : 0 < θ) {S : ℤ} (hS : (threshold θ c : ℤ) ≤ |S|) :
    edge θ (threshold θ c) - c ≤ gain θ c S := by
  refine le_trans ?_ (le_max_left _ _)
  rw [abs_tickMean h0]
  have hn : |S| = (S.natAbs : ℤ) := (Int.natCast_natAbs S).symm
  rw [hn] at hS
  linarith [edge_mono h0 (show threshold θ c ≤ S.natAbs by exact_mod_cast hS)]

theorem gain_compare (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c) (hc : c < θ) (n : ℕ) (s : Str) :
    |gainS θ c m n s - (edge θ (threshold θ c) - c) * YY m (threshold θ c) n s| ≤
      2 * (threshold θ c + 1) * CC m (threshold θ c) n s := by
  have hk := threshold_pos h0 h1 hc
  have hγ := edge_threshold h0 h1 hc
  rw [gainS, YY, CC, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  refine tick_compare (m := m) hk (f := gain θ c) hγ.le ?_ gain_nonneg (gain_le_one h0 h1 hc0)
    (fun S hS => gain_eq_zero h0 h1 hc0 hc hS) (fun S hS => ?_) s t
  · linarith [edge_lt h0 (threshold θ c)]
  · have hn : |S| = (S.natAbs : ℤ) := (Int.natCast_natAbs S).symm
    rw [hn] at hS
    have hS : S.natAbs = threshold θ c := by exact_mod_cast hS
    rw [gain, abs_tickMean h0, hS, max_eq_left hγ.le]

/-! ## Back to records -/

theorem tradeCount_eq {n : ℕ} (h0 : 0 < θ) (h1 : θ < 1) (hc : c < θ) (x : Record m n) :
    tradeCount θ c x = tradeS θ c m n (ext x) := by
  rw [tradeCount, tradeS,
    ← Fin.sum_univ_eq_sum_range fun t => ind ((threshold θ c : ℤ) ≤ |scoreS m (ext x) t|)]
  exact Finset.sum_congr rfl fun t _ => by rw [bestRule_eq, abs_pos_eq h0 h1 hc, score_eq]

theorem gainS_eq {n : ℕ} (x : Record m n) :
    ∑ t, gain θ c (score x t) = gainS θ c m n (ext x) := by
  rw [gainS, ← Fin.sum_univ_eq_sum_range fun t => gain θ c (scoreS m (ext x) t)]
  exact Finset.sum_congr rfl fun t _ => by rw [score_eq]

theorem mean_tradeCount {n : ℕ} (h0 : 0 < θ) (h1 : θ < 1) (hc : c < θ) :
    mean (hiddenProb θ m n) (tradeCount θ c) =
      tableMean fun H : Table m => EW θ H (unif m) n (tradeS θ c m n) := by
  rw [← mean_hidden]
  exact Finset.sum_congr rfl fun x _ => by rw [tradeCount_eq h0 h1 hc]

theorem optValue_eq {n : ℕ} (h0 : 0 < θ) (h1 : θ < 1) (hc0 : 0 ≤ c) (hc : c < θ) :
    optValue θ c m n = tableMean fun H : Table m => EW θ H (unif m) n (gainS θ c m n) := by
  rw [← (optimal_rule.{0} θ c h0 h1 hc0 hc m n).2.1, mean_bestRule h0 h1 hc0 hc, ← mean_hidden]
  exact Finset.sum_congr rfl fun x _ => congrArg _ (gainS_eq x)

end DetectionPrecedesProfit
