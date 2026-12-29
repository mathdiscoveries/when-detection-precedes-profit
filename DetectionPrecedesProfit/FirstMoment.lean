/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Counts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper bounds for the mean counts on one table

Let `0 < θ < 1` and fix a table. Let the numbers `Ms y` bound all transition probabilities to `y` over at
least `T` ticks, as part of the bounds collected in `LongBd`, with `U ≥ 0`. For a walk of `n` ticks from
a uniform word and `p = k + 2`, the mean of the marked count `YY m (k + 1) n` is at most
`b_{k+1} * (n choose p) * ∑ y, Ms y ^ p` plus twice the error `errB`, which accounts for short returns and
early first times (`LongBd.EW_YY_le`). The numbers `Ms y` need not have sum `1`.
-/

@[expose] public section

namespace DetectionPrecedesProfit

variable {m : ℕ} {θ : ℝ}

/-! ## Sums over one time -/

theorem sum_choose (j n : ℕ) : ∑ t ∈ Finset.range n, (t.choose j : ℝ) = (n.choose (j + 1) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]; push_cast; ring

theorem sum_choose_reflect (j n : ℕ) :
    ∑ t ∈ Finset.range n, ((n - t - 1).choose j : ℝ) = (n.choose (j + 1) : ℝ) := by
  rw [← sum_choose, ← Finset.sum_range_reflect fun t => (t.choose j : ℝ)]
  exact Finset.sum_congr rfl fun t _ => by rw [Nat.sub_right_comm]

/-- Split a sum over the first time into long and short times. -/
theorem sum_kernel_le {n T : ℕ} {κ g : ℕ → ℝ} {M r B : ℝ} (hκ : ∀ t, 0 ≤ κ t)
    (hM0 : 0 ≤ M) (hM : ∀ t, T ≤ t → κ t ≤ M) (hr : ∑ t ∈ Finset.range T, κ t ≤ r)
    (hg0 : ∀ t < n, 0 ≤ g t) (hB : ∀ t < n, g t ≤ B) (hB0 : 0 ≤ B) :
    ∑ t ∈ Finset.range n, κ t * g t ≤ M * ∑ t ∈ Finset.range n, g t + r * B := by
  have h1 : ∀ t ∈ Finset.range n, κ t * g t ≤ M * g t + (if t < T then κ t else 0) * B := by
    intro t ht
    have ht := Finset.mem_range.1 ht
    have a1 := hg0 t ht
    split_ifs with h
    · have := mul_le_mul_of_nonneg_left (hB t ht) (hκ t)
      have := mul_nonneg hM0 a1
      linarith
    · have := mul_le_mul_of_nonneg_right (hM t (not_lt.1 h)) a1
      linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  refine add_le_add_right (mul_le_mul_of_nonneg_right (le_trans ?_ hr) hB0) _
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => Finset.mem_range.2
    (Finset.mem_filter.1 ht).2) fun t _ _ => hκ t

theorem choose_mul_pow_le {n n₀ j : ℕ} {M : ℝ} (hM : 0 ≤ M) (h : n ≤ n₀) :
    (n.choose j : ℝ) * M ^ j ≤ (n₀ * M) ^ j := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (choose_cast_le_pow h) (by positivity)

/-! ## One word -/

section word

variable (h0 : 0 < θ) (h1 : θ < 1) (H : Table m) (y : Word m) {T : ℕ} {M r : ℝ}
  (hM0 : 0 ≤ M) (hr0 : 0 ≤ r)
  (hM : ∀ e t, T ≤ t → (chain θ H ^ t) (shift y e) y ≤ M)
  (hr : ∀ e, ∑ t ∈ Finset.range T, (chain θ H ^ t) (shift y e) y ≤ r)
  {w : Sign → Prop} {P : ℝ} (hP : ∑ e, ind (w e) * pr θ (H y * e) = P) (hP1 : P ≤ 1)
include h0 h1 hM0 hr0 hM hr hP hP1

omit hM0 hr0 hM hr hP1 in
theorem weight_nonneg : 0 ≤ P := by
  rw [← hP]
  exact Finset.sum_nonneg fun e _ => mul_nonneg (ind_nonneg _) (pr_pos h0 h1 _).le

/-- The bound after a visit, for `k` marked times and one more time. -/
noncomputable def afterB (k n n₀ : ℕ) (P M r : ℝ) : ℝ :=
  P ^ k * ((n.choose (k + 1) : ℝ) * M ^ (k + 1)) + (k + 1) * r * (n₀ * M + r) ^ k

omit hM hr in
/-- One step of the recursion over the first time, for a walk with the kernel `κ`. -/
theorem step_bound {κ : ℕ → ℝ} {k n n₀ : ℕ} {r' : ℝ} (hn : n ≤ n₀) (hκ : ∀ t, 0 ≤ κ t)
    (hκM : ∀ t, T ≤ t → κ t ≤ M) (hκr : ∑ t ∈ Finset.range T, κ t ≤ r') {F : ℕ → Sign → ℝ}
    (hF : ∀ t < n, ∀ e, F t e ≤ afterB k (n - t - 1) n₀ P M r) :
    ∑ t ∈ Finset.range n, κ t * ∑ e : Sign, ind (w e) * pr θ (H y * e) * F t e ≤
      P ^ (k + 1) * ((n.choose (k + 2) : ℝ) * M ^ (k + 2)) +
        (n₀ * M) * ((k + 1) * r * (n₀ * M + r) ^ k) +
        r' * ((n₀ * M + r) ^ (k + 1) + (k + 1) * r * (n₀ * M + r) ^ k) := by
  have hP0 := weight_nonneg h0 h1 H y hP
  have hβ : 0 ≤ n₀ * M + r := by positivity
  have hPk : P ^ k ≤ 1 := pow_le_one₀ hP0 hP1
  have hA0 : ∀ n, 0 ≤ afterB k n n₀ P M r := fun n => by unfold afterB; positivity
  have hB : ∀ t < n, P * afterB k (n - t - 1) n₀ P M r ≤
      (n₀ * M + r) ^ (k + 1) + (k + 1) * r * (n₀ * M + r) ^ k := by
    intro t _
    refine (mul_le_of_le_one_left (hA0 _) hP1).trans (add_le_add_left ?_ _)
    refine (mul_le_of_le_one_left (by positivity) hPk).trans ?_
    refine (choose_mul_pow_le (n₀ := n₀) hM0 (by omega)).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    linarith
  calc _ ≤ ∑ t ∈ Finset.range n, κ t * (P * afterB k (n - t - 1) n₀ P M r) := by
        refine Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (hκ t)
        rw [← hP, Finset.sum_mul]
        exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
          (by rw [hP]; exact hF t (Finset.mem_range.1 ht) e)
          (mul_nonneg (ind_nonneg _) (pr_pos h0 h1 _).le)
    _ ≤ M * ∑ t ∈ Finset.range n, P * afterB k (n - t - 1) n₀ P M r +
          r' * ((n₀ * M + r) ^ (k + 1) + (k + 1) * r * (n₀ * M + r) ^ k) :=
        sum_kernel_le hκ hM0 hκM hκr (fun t _ => mul_nonneg hP0 (hA0 _)) hB (by positivity)
    _ ≤ _ := by
        refine add_le_add_left ?_ _
        have e1 : ∑ t ∈ Finset.range n, P * afterB k (n - t - 1) n₀ P M r =
            P ^ (k + 1) * ((n.choose (k + 2) : ℝ) * M ^ (k + 1)) +
              n * (P * ((k + 1) * r * (n₀ * M + r) ^ k)) := by
          have : ∀ t, P * afterB k (n - t - 1) n₀ P M r =
              P ^ (k + 1) * M ^ (k + 1) * ((n - t - 1).choose (k + 1) : ℝ) +
                P * ((k + 1) * r * (n₀ * M + r) ^ k) := fun t => by rw [afterB]; ring
          simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, sum_choose_reflect,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
        rw [e1, mul_add]
        refine add_le_add (le_of_eq (by ring)) ?_
        have hn' : (n : ℝ) ≤ n₀ := by exact_mod_cast hn
        have h3 : 0 ≤ (k + 1) * r * (n₀ * M + r) ^ k := by positivity
        calc M * (n * (P * ((k + 1) * r * (n₀ * M + r) ^ k)))
            = (n * M) * (P * ((k + 1) * r * (n₀ * M + r) ^ k)) := by ring
          _ ≤ (n₀ * M) * ((k + 1) * r * (n₀ * M + r) ^ k) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hn' hM0) (mul_le_of_le_one_left h3 hP1)
                (mul_nonneg hP0 h3) (by positivity)

/-- The mean count after a visit to `y`. -/
theorem EW_QQ_after (n₀ k : ℕ) : ∀ n ≤ n₀, ∀ e,
    EW θ H (single (shift y e)) n (QQ k n w y) ≤ afterB k n n₀ P M r := by
  induction k with
  | zero =>
    intro n hn e
    rw [EW_QQ_zero]
    simp only [vecMul_single]
    have h := sum_kernel_le (n := n) (T := T) (κ := fun t => (chain θ H ^ t) (shift y e) y)
      (g := fun _ => 1) (B := 1) (fun t => chain_pow_nonneg h0 h1 H t _ _) hM0 (hM e) (hr e)
      (fun _ _ => zero_le_one) (fun _ _ => le_rfl) zero_le_one
    simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    rw [afterB]
    simp only [pow_zero, Nat.choose_one_right, zero_add, pow_one, one_mul, mul_one, Nat.cast_zero]
    linarith
  | succ k ih =>
    intro n hn e
    rw [EW_QQ_succ]
    simp only [vecMul_single]
    refine (step_bound h0 h1 H y hM0 hr0 hP hP1 hn (fun t => chain_pow_nonneg h0 h1 H t _ _)
      (hM e) (hr e) fun t _ e' => ih (n - t - 1) (by omega) e').trans (le_of_eq ?_)
    rw [afterB]
    push_cast
    ring

/-- **The mean count for one word**, for a walk from a uniform word. -/
theorem EW_QQ_unif {r' : ℝ} (hv : ∀ t, T ≤ t → wordLaw θ H t y ≤ M)
    (hv' : ∑ t ∈ Finset.range T, wordLaw θ H t y ≤ r') (hr' : 0 ≤ r') (k n : ℕ) :
    EW θ H (unif m) n (QQ (k + 1) n w y) ≤ P ^ (k + 1) * ((n.choose (k + 2) : ℝ) * M ^ (k + 2)) +
      (k + 1) * (n * M + r) ^ k * (n * M * r + 2 * r' * (n * M + r)) := by
  rw [EW_QQ_succ]
  refine (step_bound h0 h1 H y hM0 hr0 hP hP1 (κ := fun t => wordLaw θ H t y) (r' := r')
    le_rfl (fun t => (wordLaw_mem h0 h1 H t y).1) hv hv' fun t _ e' =>
      EW_QQ_after h0 h1 H y hM0 hr0 hM hr hP hP1 n k (n - t - 1) (by omega) e').trans ?_
  have hβ : 0 ≤ n * M + r := by positivity
  have hnM : 0 ≤ n * M := by positivity
  have h2 : r' * ((n * M + r) ^ (k + 1) + (k + 1) * r * (n * M + r) ^ k) ≤
      (k + 1) * (n * M + r) ^ k * (2 * r' * (n * M + r)) := by
    have h3 : (1 : ℝ) ≤ k + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have h4 : 0 ≤ r' * (n * M + r) ^ k := by positivity
    calc _ = r' * (n * M + r) ^ k * ((n * M + r) + (k + 1) * r) := by rw [pow_succ]; ring
      _ ≤ r' * (n * M + r) ^ k * ((k + 1) * (2 * (n * M + r))) := by
          refine mul_le_mul_of_nonneg_left ?_ h4
          nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1) hnM,
            mul_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ)) hβ]
      _ = _ := by ring
  linarith

end word

/-! ## Short returns -/

/-- The expected number of returns to `y` within `T` ticks. -/
noncomputable def ret (θ : ℝ) (H : Table m) (T : ℕ) (y : Word m) : ℝ :=
  ∑ t ∈ Finset.range T, (chain θ H ^ (t + 1)) y y

theorem ret_nonneg (h0 : 0 < θ) (h1 : θ < 1) (H : Table m) (T : ℕ) (y : Word m) :
    0 ≤ ret θ H T y := Finset.sum_nonneg fun _ _ => chain_pow_nonneg h0 h1 H _ _ _

theorem ret_le (h0 : 0 < θ) (h1 : θ < 1) (H : Table m) (T : ℕ) (y : Word m) :
    ret θ H T y ≤ T := by
  refine (Finset.sum_le_sum fun t _ => (chain_pow_mem h0 h1 H (t + 1) y y).2).trans (le_of_eq ?_)
  simp

theorem one_sub_qq_pos (h1 : θ < 1) : 0 < 1 - qq θ := by linarith [qq_lt_one h1]

theorem sum_after_le (h0 : 0 < θ) (h1 : θ < 1) (H : Table m) (T : ℕ) (y : Word m) (e : Sign) :
    ∑ t ∈ Finset.range T, (chain θ H ^ t) (shift y e) y ≤ ret θ H T y / (1 - qq θ) := by
  have hq := one_sub_qq_pos h1
  rw [le_div_iff₀ hq, ret, Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [pow_succ', Matrix.mul_apply, chain_apply_sum H y fun z => (chain θ H ^ t) z y]
  have h2 : 1 - qq θ ≤ pr θ (H y * e) := by
    rcases Int.units_eq_one_or (H y * e) with h | h <;> rw [h]
    · rw [pr_one]; linarith [half_lt_qq h0]
    · rw [pr_neg_one]
  have hnn : ∀ e', 0 ≤ pr θ (H y * e') * (chain θ H ^ t) (shift y e') y := fun e' =>
    mul_nonneg (pr_pos h0 h1 _).le (chain_pow_nonneg h0 h1 H t _ _)
  refine le_trans ?_ (Finset.single_le_sum (fun e' _ => hnn e') (Finset.mem_univ e))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (chain_pow_nonneg h0 h1 H t _ _)

theorem tm_sum_ret_le (h0 : 0 < θ) (h1 : θ < 1) (T : ℕ) :
    (tableMean fun H : Table m => ∑ y, ret θ H T y) ≤ T * cUni T 0 := by
  have e : ∀ H : Table m, ∑ y, ret θ H T y =
      ∑ t ∈ Finset.range T, ∑ y, (chain θ H ^ (t + 1)) y y := fun H => Finset.sum_comm
  rw [tm_congr e, tm_sum]
  calc _ ≤ ∑ _t ∈ Finset.range T, cUni T 0 := by
        refine Finset.sum_le_sum fun t ht => (tm_sum_diag_le h0 h1 (d := t + 1) (by omega)).trans ?_
        have : ((t + 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast Finset.mem_range.1 ht
        unfold cUni
        gcongr
    _ = _ := by simp

/-! ## All words -/

/-- The properties of a table that the bounds use: `Ms y` bounds every probability of `y` after at
least `T` ticks, `U` bounds the law of the word at every time from a uniform word, and `n * Ms y` is
at most `η`. -/
structure LongBd (θ : ℝ) (H : Table m) (n T : ℕ) (U η : ℝ) (Ms : Word m → ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ Ms y
  long : ∀ t, T ≤ t → ∀ x y, (chain θ H ^ t) x y ≤ Ms y
  uni : ∀ t y, wordLaw θ H t y ≤ U
  small : ∀ y, n * Ms y ≤ η

/-- The error of the bounds, for the total `ρ` of the short returns. -/
noncomputable def errB (θ : ℝ) (m T k : ℕ) (U η ρ : ℝ) : ℝ :=
  (k + 1) * (η + T / (1 - qq θ)) ^ k * (η * ρ + 2 * (T * U) * (2 ^ m * η + ρ))

theorem LongBd.wordLaw_le {H : Table m} {n T : ℕ} {U η : ℝ} {Ms : Word m → ℝ}
    (h : LongBd θ H n T U η Ms) {t : ℕ} (ht : T ≤ t) (y : Word m) : wordLaw θ H t y ≤ Ms y := by
  rw [wordLaw_eq]
  calc _ ≤ ∑ _w : Word m, (1 / 2) ^ m * Ms y :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h.long t ht w y) (by positivity)
    _ = ((1 / 2) ^ m * 2 ^ m) * Ms y := by simp
    _ = _ := by rw [half_pow_mul, one_mul]

theorem LongBd.sum_QQ_le (h0 : 0 < θ) (h1 : θ < 1) {H : Table m} {n T : ℕ} {U η : ℝ}
    {Ms : Word m → ℝ} (h : LongBd θ H n T U η Ms) (hU : 0 ≤ U) (w : Sign → Prop) (P : Word m → ℝ)
    (hP : ∀ y, ∑ e, ind (w e) * pr θ (H y * e) = P y) (hP1 : ∀ y, P y ≤ 1) (k : ℕ) :
    ∑ y : Word m, EW θ H (unif m) n (QQ (k + 1) n w y) ≤
      (n.choose (k + 2) : ℝ) * ∑ y, P y ^ (k + 1) * Ms y ^ (k + 2) +
        errB θ m T k U η (∑ y, ret θ H T y / (1 - qq θ)) := by
  have hq := one_sub_qq_pos h1
  have hη : 0 ≤ η := (mul_nonneg (Nat.cast_nonneg n) (h.nonneg fun _ => 1)).trans (h.small _)
  have hr0 := fun y => div_nonneg (ret_nonneg h0 h1 H T y) hq.le
  have key : ∀ y : Word m, EW θ H (unif m) n (QQ (k + 1) n w y) ≤
      (n.choose (k + 2) : ℝ) * (P y ^ (k + 1) * Ms y ^ (k + 2)) +
        (k + 1) * (η + T / (1 - qq θ)) ^ k * (η * (ret θ H T y / (1 - qq θ)) +
          2 * (T * U) * (η + ret θ H T y / (1 - qq θ))) := by
    intro y
    have hv : ∑ t ∈ Finset.range T, wordLaw θ H t y ≤ T * U :=
      (Finset.sum_le_sum fun t _ => h.uni t y).trans (le_of_eq (by simp))
    refine (EW_QQ_unif h0 h1 H y (h.nonneg y) (hr0 y) (fun e t ht => h.long t ht _ y)
      (sum_after_le h0 h1 H T y) (hP y) (hP1 y) (fun t ht => h.wordLaw_le ht y) hv
      (by positivity) k n).trans (add_le_add (le_of_eq (by ring)) ?_)
    have a1 := h.small y
    have a2 : 0 ≤ n * Ms y := mul_nonneg (Nat.cast_nonneg n) (h.nonneg y)
    have a3 := hr0 y
    have a4 : ret θ H T y / (1 - qq θ) ≤ T / (1 - qq θ) :=
      div_le_div_of_nonneg_right (ret_le h0 h1 H T y) hq.le
    gcongr
  refine (Finset.sum_le_sum fun y _ => key y).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, errB]
  simp

theorem sum_ind_eq (a σ : Sign) : ∑ e, ind (e = σ) * pr θ (a * e) = pr θ (a * σ) := by
  rw [Finset.sum_eq_single σ (fun e _ he => by rw [ind_false he, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), ind_true rfl, one_mul]

theorem pr_le_one (h0 : 0 < θ) (h1 : θ < 1) (a : Sign) : pr θ a ≤ 1 :=
  (pr_le h0 a).trans (qq_lt_one h1).le

theorem pr_pow_add (θ : ℝ) (a : Sign) (k : ℕ) :
    pr θ (a * 1) ^ k + pr θ (a * -1) ^ k = agreeProb θ k := by
  have h := halfAgree_eq θ k
  rw [halfAgree] at h
  have h : agreeProb θ k = qq θ ^ k + (1 - qq θ) ^ k := by linarith
  rw [h]
  rcases Int.units_eq_one_or a with h | h <;> rw [h] <;>
    simp only [mul_one, one_mul, neg_mul, neg_neg, pr_one, pr_neg_one, add_comm]

/-- **The mean number of marked tuples on one table, from above.** -/
theorem LongBd.EW_YY_le (h0 : 0 < θ) (h1 : θ < 1) {H : Table m} {n T : ℕ} {U η : ℝ}
    {Ms : Word m → ℝ} (h : LongBd θ H n T U η Ms) (hU : 0 ≤ U) (k : ℕ) :
    EW θ H (unif m) n (YY m (k + 1) n) ≤
      agreeProb θ (k + 1) * ((n.choose (k + 2) : ℝ) * ∑ y, Ms y ^ (k + 2)) +
        2 * errB θ m T k U η (∑ y, ret θ H T y / (1 - qq θ)) := by
  have a := h.sum_QQ_le h0 h1 hU (· = 1) (fun y => pr θ (H y * 1)) (fun y => sum_ind_eq _ _)
    (fun y => pr_le_one h0 h1 _) k
  have b := h.sum_QQ_le h0 h1 hU (· = -1) (fun y => pr θ (H y * -1)) (fun y => sum_ind_eq _ _)
    (fun y => pr_le_one h0 h1 _) k
  rw [EW_congr H _ (YY_eq (k + 1) n), EW_sum]
  simp only [EW_add, Finset.sum_add_distrib]
  refine (add_le_add a b).trans (le_of_eq ?_)
  have e : agreeProb θ (k + 1) * ((n.choose (k + 2) : ℝ) * ∑ y, Ms y ^ (k + 2)) =
      (n.choose (k + 2) : ℝ) * ∑ y, pr θ (H y * 1) ^ (k + 1) * Ms y ^ (k + 2) +
      (n.choose (k + 2) : ℝ) * ∑ y, pr θ (H y * -1) ^ (k + 1) * Ms y ^ (k + 2) := by
    rw [← mul_add, ← Finset.sum_add_distrib, mul_left_comm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun y _ => by rw [← pr_pow_add θ (H y) (k + 1)]; ring
  rw [e]
  ring

/-- **The mean number of longer tuples on one table, from above.** -/
theorem LongBd.EW_CC_le (h0 : 0 < θ) (h1 : θ < 1) {H : Table m} {n T : ℕ} {U η : ℝ}
    {Ms : Word m → ℝ} (h : LongBd θ H n T U η Ms) (hU : 0 ≤ U) (k : ℕ) :
    EW θ H (unif m) n (CC m (k + 1) n) ≤ 2 ^ m * η ^ (k + 3) +
      errB θ m T (k + 1) U η (∑ y, ret θ H T y / (1 - qq θ)) := by
  have a := h.sum_QQ_le h0 h1 hU (fun _ => True) (fun _ => 1)
    (fun y => by simp only [ind_true trivial, one_mul, sum_pr]) (fun y => le_rfl) (k + 1)
  rw [EW_congr H _ (CC_eq (k + 1) n), EW_sum]
  refine a.trans (add_le_add_left ?_ _)
  rw [Finset.mul_sum]
  calc _ ≤ ∑ _y : Word m, η ^ (k + 3) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [one_pow, one_mul]
        exact (choose_mul_pow_le (h.nonneg y) le_rfl).trans
          (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg n) (h.nonneg y)) (h.small y) _)
    _ = _ := by simp

end DetectionPrecedesProfit
