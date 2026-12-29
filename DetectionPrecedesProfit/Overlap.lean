/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tuples that share windows

This file bounds the part of the second moment that comes from pairs of tuples with common windows,
and states the resulting bound for the variance of the count in separated windows. The main point is
that two words visited in the same window are close in time, and the transition probabilities over
`d` ticks are at most `q ^ d + q ^ m`.
-/

@[expose] public section

namespace DetectionPrecedesProfit

variable {m : ℕ} {θ : ℝ}

/-! ## Transition probabilities over a short time -/

/-- `q ^ d + q ^ m`, a bound for all transition probabilities over `d` ticks. -/
noncomputable def geoB (θ : ℝ) (m d : ℕ) : ℝ := qq θ ^ d + qq θ ^ m

theorem geoB_nonneg (h0 : 0 < θ) (m d : ℕ) : 0 ≤ geoB θ m d := by
  have := qq_pos h0
  unfold geoB; positivity

theorem chain_pow_le_geoB (h0 : 0 < θ) (h1 : θ < 1) (H : Table m) (d : ℕ) (y z : Word m) :
    (chain θ H ^ d) y z ≤ geoB θ m d := by
  have hq := (qq_pos h0).le
  have key : ∀ b, b ≤ d → d ≤ b + m → (chain θ H ^ d) y z ≤ qq θ ^ (d - b) := by
    intro b hb hd
    have h := EW_prescribed_le h0 h1 H (single_nonneg y) hb hd (g := fun _ => 1) (Loc.const _ _)
      (fun _ => zero_le_one) z
    simp only [one_mul, EW_one, sum_single, mul_one] at h
    rwa [← chain_pow_eq_EW] at h
  rw [geoB]
  rcases le_total d m with hd | hd
  · have := key 0 (Nat.zero_le d) (by omega)
    rw [Nat.sub_zero] at this
    exact this.trans (le_add_of_nonneg_right (pow_nonneg hq m))
  · have := key (d - m) (Nat.sub_le d m) (by omega)
    rw [show d - (d - m) = m by omega] at this
    exact this.trans (le_add_of_nonneg_left (pow_nonneg hq d))

theorem sum_geom_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (W : ℕ) :
    ∑ d ∈ Finset.range W, q ^ d ≤ 1 / (1 - q) := by
  have hq : 0 < 1 - q := by linarith
  have h : (∑ d ∈ Finset.range W, q ^ d) * (1 - q) = 1 - q ^ W := by
    induction W with
    | zero => simp
    | succ W ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
  rw [le_div_iff₀ hq, h]
  linarith [pow_nonneg h0 W]

theorem sum_arith_geom_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (W : ℕ) :
    ∑ d ∈ Finset.range W, (d + 1 : ℝ) * q ^ d ≤ 1 / (1 - q) ^ 2 := by
  have hq : 0 < 1 - q := by linarith
  have h : (∑ d ∈ Finset.range W, (d + 1 : ℝ) * q ^ d) * (1 - q) ^ 2 =
      1 - q ^ W * (1 + W * (1 - q)) := by
    induction W with
    | zero => simp
    | succ W ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; push_cast; ring
  rw [le_div_iff₀ (by positivity), h]
  have : 0 ≤ q ^ W * (1 + W * (1 - q)) := by positivity
  linarith

/-- The expected number of visits to `z` within `W` ticks after `y`, counting time `0`. -/
noncomputable def green (θ : ℝ) (H : Table m) (W : ℕ) (y z : Word m) : ℝ :=
  ∑ d ∈ Finset.range W, (chain θ H ^ d) y z

/-- A bound for the sums over `z` of the powers of `green θ H W y z`. -/
noncomputable def greenC (θ : ℝ) (k : ℕ) : ℝ :=
  (1 / (1 - qq θ) + 1) ^ k * (2 * (1 / (1 - qq θ) ^ 2 + 1))

section fixed

variable (h0 : 0 < θ) (h1 : θ < 1) (H : Table m) {T W : ℕ}
include h0 h1

theorem green_nonneg (y z : Word m) : 0 ≤ green θ H W y z :=
  Finset.sum_nonneg fun _ _ => chain_pow_nonneg h0 h1 H _ _ _

theorem green_le (hW : 1 ≤ W) (hWm : (W : ℝ) ^ 2 * qq θ ^ m ≤ 1) (y z : Word m) :
    green θ H W y z ≤ 1 / (1 - qq θ) + 1 := by
  have hq := (qq_pos h0).le
  have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW
  refine (Finset.sum_le_sum fun d _ => chain_pow_le_geoB h0 h1 H d y z).trans ?_
  simp only [geoB, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine add_le_add (sum_geom_le hq (qq_lt_one h1) W) (le_trans ?_ hWm)
  exact mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hq m)

theorem sum_green_sq_le (hWm : (W : ℝ) ^ 2 * qq θ ^ m ≤ 1) (y : Word m) :
    ∑ z, green θ H W y z ^ 2 ≤ 2 * (1 / (1 - qq θ) ^ 2 + 1) := by
  have hq := (qq_pos h0).le
  have hg := geoB_nonneg (θ := θ) h0 m
  have hpair : ∀ d d', ∑ z, (chain θ H ^ d) y z * (chain θ H ^ d') y z ≤
      (if d' < d + 1 then geoB θ m d else 0) + if d < d' + 1 then geoB θ m d' else 0 := by
    intro d d'
    have a : ∑ z, (chain θ H ^ d) y z * (chain θ H ^ d') y z ≤ geoB θ m d := by
      calc _ ≤ ∑ z, geoB θ m d * (chain θ H ^ d') y z := Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_right (chain_pow_le_geoB h0 h1 H d y z)
              (chain_pow_nonneg h0 h1 H _ _ _)
        _ = _ := by rw [← Finset.mul_sum, chain_pow_row_sum, mul_one]
    have b : ∑ z, (chain θ H ^ d) y z * (chain θ H ^ d') y z ≤ geoB θ m d' := by
      calc _ ≤ ∑ z, (chain θ H ^ d) y z * geoB θ m d' := Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (chain_pow_le_geoB h0 h1 H d' y z)
              (chain_pow_nonneg h0 h1 H _ _ _)
        _ = _ := by rw [← Finset.sum_mul, chain_pow_row_sum, one_mul]
    rcases le_total d' d with h | h
    · rw [ite_eq_left (by omega : d' < d + 1)]
      exact a.trans (le_add_of_nonneg_right (by split_ifs; exacts [hg d', le_rfl]))
    · rw [ite_eq_left (by omega : d < d' + 1)]
      exact b.trans (le_add_of_nonneg_left (by split_ifs; exacts [hg d, le_rfl]))
  have hone : ∀ d ∈ Finset.range W, ∑ d' ∈ Finset.range W, (if d' < d + 1 then geoB θ m d else 0) ≤
      (d + 1) * qq θ ^ d + W * qq θ ^ m := by
    intro d hd
    have hd := Finset.mem_range.1 hd
    have hd' : (d + 1 : ℝ) ≤ W := by exact_mod_cast hd
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      show (Finset.range W).filter (· < d + 1) = Finset.range (d + 1) by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range, geoB]
    push_cast
    have := mul_le_mul_of_nonneg_right hd' (pow_nonneg hq m)
    linarith
  have htot : ∑ d ∈ Finset.range W, ((d + 1 : ℝ) * qq θ ^ d + W * qq θ ^ m) ≤
      1 / (1 - qq θ) ^ 2 + 1 := by
    rw [Finset.sum_add_distrib]
    refine add_le_add (sum_arith_geom_le hq (qq_lt_one h1) W) (le_trans (le_of_eq ?_) hWm)
    simp; ring
  calc _ = ∑ d ∈ Finset.range W, ∑ d' ∈ Finset.range W,
        ∑ z, (chain θ H ^ d) y z * (chain θ H ^ d') y z := by
        simp only [green, sq, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ ≤ ∑ d ∈ Finset.range W, ∑ d' ∈ Finset.range W,
          ((if d' < d + 1 then geoB θ m d else 0) + if d < d' + 1 then geoB θ m d' else 0) :=
        Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun d' _ => hpair d d'
    _ = ∑ d ∈ Finset.range W, ∑ d' ∈ Finset.range W, (if d' < d + 1 then geoB θ m d else 0) +
          ∑ d ∈ Finset.range W, ∑ d' ∈ Finset.range W, (if d' < d + 1 then geoB θ m d else 0) := by
        simp only [Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_comm
    _ ≤ _ := by linarith [(Finset.sum_le_sum hone).trans htot]

theorem sum_green_pow_le (hW : 1 ≤ W) (hWm : (W : ℝ) ^ 2 * qq θ ^ m ≤ 1) (k : ℕ) (y : Word m) :
    ∑ z, green θ H W y z ^ (k + 2) ≤ greenC θ k := by
  have hG := fun z => green_nonneg (W := W) h0 h1 H y z
  have hq := one_sub_qq_pos h1
  calc _ ≤ ∑ z, (1 / (1 - qq θ) + 1) ^ k * green θ H W y z ^ 2 := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hG z) (green_le h0 h1 H hW hWm y z) k)
          (sq_nonneg _)
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_green_sq_le h0 h1 H hWm y) (by positivity)

variable {n : ℕ} {U η : ℝ} {Ms : Word m → ℝ} (hL : LongBd θ H n T U η Ms)
include hL

omit h0 h1 in
theorem gam_le (y : Word m) : gam θ H T W y ≤ W * Ms y := by
  refine (Finset.sum_le_sum fun j _ => hL.wordLaw_le (Nat.le_add_right T j) y).trans (le_of_eq ?_)
  simp

/-- Two visits in one window, in terms of the time between them. -/
theorem cov_le_green (y z : Word m) :
    cov θ H T W y z ≤ W * (Ms y * green θ H W y z + Ms z * green θ H W z y) := by
  have hν := fun y => (wordLaw_mem h0 h1 H T y).1
  have key : ∀ (y z : Word m) (i j : ℕ), i ≤ j → j < W →
      (EW θ H (wordLaw θ H T) W fun s => ind (win m s i = y) * ind (win m s j = z)) ≤
        Ms y * (chain θ H ^ (j - i)) y z := by
    intro y z i j hij hj
    rw [EW_loc H _ (n := i + (j - i)) (by omega) ((((loc_win (by omega)).comp (· = y)).ind).mul
      ((loc_win (by omega)).comp (· = z)).ind)]
    have h := EW_markov (θ := θ) H (wordLaw θ H T) i (j - i) (f := fun s => ind (win m s i = y))
      (g := fun s => ind (win m s (j - i) = z)) ((loc_win (by omega)).comp (· = y)).ind
      ((loc_win (by omega)).comp (· = z)).ind
    simp only [win_drop, show i + (j - i) = j by omega, ← chain_pow_eq_EW] at h
    rw [show i + (j - i) = j by omega, h,
      EW_sum_win H (wordLaw θ H T) i i (fun s => ind (win m s i = y)) fun w =>
        (chain θ H ^ (j - i)) w z]
    have e : ∀ s : Str, ind (win m s i = y) * (chain θ H ^ (j - i)) (win m s i) z =
        ind (win m s i = y) * (chain θ H ^ (j - i)) y z := fun s => by
      by_cases h : win m s i = y
      · rw [h]
      · rw [ind_false h, zero_mul, zero_mul]
    rw [EW_congr H _ e, EW_mul_right, EW_ind_win, vecMul_wordLaw]
    exact mul_le_mul_of_nonneg_right (hL.wordLaw_le (Nat.le_add_right T i) y)
      (chain_pow_nonneg h0 h1 H _ _ _)
  have hM := hL.nonneg
  have hK := fun (d : ℕ) (y z : Word m) => chain_pow_nonneg h0 h1 H d y z
  have hshift : ∀ (y z : Word m) (i : ℕ), ∑ j ∈ Finset.range W,
      (if i ≤ j then Ms y * (chain θ H ^ (j - i)) y z else 0) ≤ Ms y * green θ H W y z := by
    intro y z i
    rw [green, Finset.mul_sum, ← Finset.sum_filter]
    refine le_trans (le_of_eq (Finset.sum_image (f := fun d => Ms y * (chain θ H ^ d) y z)
      (g := fun j => j - i) ?_).symm) ?_
    · intro a ha b hb hab
      have ha := (Finset.mem_filter.1 ha).2
      have hb := (Finset.mem_filter.1 hb).2
      simp only at hab
      omega
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun d _ _ => mul_nonneg (hM y) (hK d y z)
      intro d hd
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hd
      have := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
      exact Finset.mem_range.2 (by omega)
  have e1 : cov θ H T W y z = ∑ i ∈ Finset.range W, ∑ j ∈ Finset.range W,
      EW θ H (wordLaw θ H T) W fun s => ind (win m s i = y) * ind (win m s j = z) := by
    simp only [← EW_sum, cov]
    refine EW_congr H _ fun s => ?_
    rw [gT, gT, cnt_eq_sum, cnt_eq_sum, Finset.sum_mul_sum]
  rw [e1]
  calc _ ≤ ∑ i ∈ Finset.range W, ∑ j ∈ Finset.range W,
        ((if i ≤ j then Ms y * (chain θ H ^ (j - i)) y z else 0) +
          if j ≤ i then Ms z * (chain θ H ^ (i - j)) z y else 0) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
        have hi := Finset.mem_range.1 hi
        have hj := Finset.mem_range.1 hj
        have n1 : 0 ≤ if i ≤ j then Ms y * (chain θ H ^ (j - i)) y z else 0 := by
          split_ifs; exacts [mul_nonneg (hM y) (hK _ y z), le_rfl]
        have n2 : 0 ≤ if j ≤ i then Ms z * (chain θ H ^ (i - j)) z y else 0 := by
          split_ifs; exacts [mul_nonneg (hM z) (hK _ z y), le_rfl]
        rcases le_total i j with h | h
        · refine le_add_of_le_of_nonneg ?_ n2
          rw [ite_eq_left h]; exact key y z i j h hj
        · refine le_add_of_nonneg_of_le n1 ?_
          rw [ite_eq_left h, EW_congr H _ fun s => mul_comm (ind (win m s i = y)) _]
          exact key z y j i h hi
    _ = ∑ i ∈ Finset.range W, ∑ j ∈ Finset.range W,
          (if i ≤ j then Ms y * (chain θ H ^ (j - i)) y z else 0) +
        ∑ j ∈ Finset.range W, ∑ i ∈ Finset.range W,
          (if j ≤ i then Ms z * (chain θ H ^ (i - j)) z y else 0) := by
        simp only [Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_comm
    _ ≤ ∑ _i ∈ Finset.range W, Ms y * green θ H W y z +
          ∑ _j ∈ Finset.range W, Ms z * green θ H W z y :=
        add_le_add (Finset.sum_le_sum fun i _ => hshift y z i)
          (Finset.sum_le_sum fun j _ => hshift z y j)
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Pairs of tuples with the same windows. -/
theorem sum_cov_pow_le (hW : 1 ≤ W) (hWm : (W : ℝ) ^ 2 * qq θ ^ m ≤ 1) (k : ℕ) :
    ∑ y, ∑ z, cov θ H T W y z ^ (k + 2) ≤
      2 ^ (k + 3) * greenC θ k * ((W : ℝ) ^ (k + 2) * ∑ y, Ms y ^ (k + 2)) := by
  have hM := hL.nonneg
  have hG := fun y z => green_nonneg (W := W) h0 h1 H y z
  have hadd : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ (k + 2) ≤ 2 ^ (k + 2) * (a ^ (k + 2) + b ^ (k + 2)) := by
    intro a b ha hb
    rcases le_total a b with h | h
    · calc (a + b) ^ (k + 2) ≤ (2 * b) ^ (k + 2) := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := by
          rw [mul_pow]
          have := pow_nonneg ha (k + 2)
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · calc (a + b) ^ (k + 2) ≤ (2 * a) ^ (k + 2) := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := by
          rw [mul_pow]
          have := pow_nonneg hb (k + 2)
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hhalf : ∑ y, ∑ z, (Ms y * green θ H W y z) ^ (k + 2) ≤ greenC θ k * ∑ y, Ms y ^ (k + 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    simp only [mul_pow, ← Finset.mul_sum]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (sum_green_pow_le h0 h1 H hW hWm k y) (pow_nonneg (hM y) _)
  calc _ ≤ ∑ y, ∑ z, (W : ℝ) ^ (k + 2) * (2 ^ (k + 2) * ((Ms y * green θ H W y z) ^ (k + 2) +
        (Ms z * green θ H W z y) ^ (k + 2))) := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
        refine (pow_le_pow_left₀ (cov_nonneg h0 h1 H T W y z)
          (cov_le_green h0 h1 H hL y z) _).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (hadd _ _ (mul_nonneg (hM y) (hG y z))
          (mul_nonneg (hM z) (hG z y))) (by positivity)
    _ = (W : ℝ) ^ (k + 2) * (2 ^ (k + 2) * (∑ y, ∑ z, (Ms y * green θ H W y z) ^ (k + 2) +
          ∑ y, ∑ z, (Ms y * green θ H W y z) ^ (k + 2))) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
        congr 3
        exact Finset.sum_comm
    _ ≤ (W : ℝ) ^ (k + 2) * (2 ^ (k + 2) * (greenC θ k * ∑ y, Ms y ^ (k + 2) +
          greenC θ k * ∑ y, Ms y ^ (k + 2))) := by gcongr
    _ = _ := by rw [pow_succ _ (k + 2)]; ring

/-- Pairs of tuples that share some windows but not all. -/
theorem sum_shB_le (hη : η ≤ 1) (hW : 1 ≤ W) {K k a : ℕ} (hn : K * (T + W) ≤ n) (ha : 1 ≤ a)
    (hak : a ≤ k + 1) :
    (K : ℝ) ^ (k + 2) * ((K : ℝ) ^ (k + 2 - a) * ∑ y, ∑ z, shB θ H T W (k + 1) y z a) ≤
      n * (W : ℝ) ^ (k + 2) * η ^ (k + 2) := by
  have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hη0 : 0 ≤ η := (mul_nonneg (Nat.cast_nonneg n) (hL.nonneg fun _ => 1)).trans (hL.small _)
  have hKW : (K : ℝ) * W ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_left K (Nat.le_add_left W T)).trans hn
  have hKn : (K : ℝ) ≤ n := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg K) hW') hKW
  have hg0 := gam_nonneg h0 h1 H T W
  have hg : ∀ y, K * gam θ H T W y ≤ η := fun y => by
    calc _ ≤ (K : ℝ) * (W * Ms y) := mul_le_mul_of_nonneg_left (gam_le H hL y)
          (Nat.cast_nonneg K)
      _ = K * W * Ms y := by ring
      _ ≤ n * Ms y := mul_le_mul_of_nonneg_right hKW (hL.nonneg y)
      _ ≤ η := hL.small y
  have hc0 := cov_nonneg h0 h1 H T W
  have hc : ∀ y z, K * cov θ H T W y z ≤ W * η := fun y z => by
    calc _ ≤ (K : ℝ) * (W * gam θ H T W y) := mul_le_mul_of_nonneg_left (cov_le h0 h1 H T W y z)
          (Nat.cast_nonneg K)
      _ = W * (K * gam θ H T W y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hg y) (Nat.cast_nonneg W)
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
  set b := k + 1 + 1 - (a + 1) with hb
  have hsplit : k + 2 + b = 1 + a + b + b := by omega
  calc _ = ∑ y, ∑ z, K * cov θ H T W y z * ((K * cov θ H T W y z) ^ a *
        (K * gam θ H T W y) ^ b * (K * gam θ H T W z) ^ b) := by
        rw [← mul_assoc, ← pow_add, hsplit]
        simp only [Finset.mul_sum, shB, ← hb]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
        rw [pow_add, pow_add, pow_add, mul_pow, mul_pow, mul_pow]; ring
    _ ≤ ∑ y, ∑ z, K * cov θ H T W y z * ((W * η) ^ a * η ^ b * η ^ b) := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
        have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        have a1 := mul_nonneg hK (hc0 y z)
        have a2 := mul_nonneg hK (hg0 y)
        have a3 := mul_nonneg hK (hg0 z)
        have b1 := hc y z
        have b2 := hg y
        have b3 := hg z
        gcongr
    _ = K * (W : ℝ) ^ (a + 2) * η ^ (a + b + b) := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum, sum_cov]
        rw [mul_pow, pow_add, pow_add, pow_add]; ring
    _ ≤ n * (W : ℝ) ^ (k + 2) * η ^ (k + 2) := by
        have p1 : (W : ℝ) ^ (a + 2) ≤ (W : ℝ) ^ (k + 2) := pow_le_pow_right₀ hW' (by omega)
        have p2 : η ^ (a + b + b) ≤ η ^ (k + 2) := pow_le_pow_of_le_one hη0 hη (by omega)
        gcongr

/-- **The variance on one table.** The squared distance of `YP` from `eH`. -/
theorem YP_var (hη : η ≤ 1) (hW : 1 ≤ W) (hWm : (W : ℝ) ^ 2 * qq θ ^ m ≤ 1) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ x y, |(chain θ H ^ T) x y - wordLaw θ H T y| ≤ D) {K : ℕ} (hn : K * (T + W) ≤ n)
    (k : ℕ) :
    (EW θ H (unif m) n fun s => (YP m T W K (k + 1) s - eH θ H T W K (k + 1)) ^ 2) ≤
      4 * (2 ^ (k + 2) * (n * (W : ℝ) ^ (k + 2) * η ^ (k + 2)) +
        2 ^ (k + 3) * greenC θ k * ((n : ℝ) ^ (k + 2) * ∑ y, Ms y ^ (k + 2))) +
      3 * (2 ^ m * 2 * (n : ℝ) ^ (k + 2)) ^ 2 * (n * (2 ^ m * D) * (W : ℝ) ^ (2 * (k + 2))) := by
  have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hη0 : 0 ≤ η := (mul_nonneg (Nat.cast_nonneg n) (hL.nonneg fun _ => 1)).trans (hL.small _)
  have hKW : (K : ℝ) * W ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_left K (Nat.le_add_left W T)).trans hn
  have hKn : (K : ℝ) ≤ n := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg K) hW') hKW
  have hKn' : K ≤ n := by exact_mod_cast hKn
  have lo := EW_YP_ge h0 h1 H T W hD0 hD hn hW (k + 1)
  have up := EW_YP_sq_le h0 h1 H T W hD0 hD hn hW (k + 1)
  set e := eH θ H T W K (k + 1) with he
  have he0 : 0 ≤ e := eH_nonneg h0 h1 H T W K (k + 1)
  set Q : ℝ := 2 ^ m * 2 * (n : ℝ) ^ (k + 2) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hC : 2 ^ m * 2 * (K.choose (k + 1 + 1) : ℝ) ≤ Q :=
    mul_le_mul_of_nonneg_left (choose_cast_le_pow hKn') (by positivity)
  have heQ : e ≤ Q * (W : ℝ) ^ (k + 2) := by
    rw [he, eH_eq]
    have hb : agreeProb θ (k + 1) ≤ 2 := by
      rw [← pr_pow_add θ 1 (k + 1)]
      have h := fun a : Sign => pow_le_one₀ (n := k + 1) (pr_pos h0 h1 a).le (pr_le_one h0 h1 a)
      linarith [h (1 * 1), h (1 * -1)]
    have hs : ∑ y, gam θ H T W y ^ (k + 1 + 1) ≤ 2 ^ m * (W : ℝ) ^ (k + 2) := by
      calc _ ≤ ∑ _y : Word m, (W : ℝ) ^ (k + 2) := by
            refine Finset.sum_le_sum fun y _ => pow_le_pow_left₀ (gam_nonneg h0 h1 H T W y) ?_ _
            refine (Finset.sum_le_sum fun j _ => (wordLaw_mem h0 h1 H (T + j) y).2).trans ?_
            simp
        _ = _ := by simp
    have hs0 : 0 ≤ ∑ y, gam θ H T W y ^ (k + 1 + 1) :=
      Finset.sum_nonneg fun y _ => pow_nonneg (gam_nonneg h0 h1 H T W y) _
    calc _ ≤ 2 * ((K.choose (k + 1 + 1) : ℝ) * (2 ^ m * (W : ℝ) ^ (k + 2))) := by
          refine mul_le_mul hb (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) hs0) (by norm_num)
      _ = (2 ^ m * 2 * (K.choose (k + 1 + 1) : ℝ)) * (W : ℝ) ^ (k + 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)
  have hd0 : 0 ≤ 2 ^ m * D := by positivity
  set E1 := EW θ H (unif m) n (YP m T W K (k + 1)) with hE1
  have err1 : e - E1 ≤ Q * (n * (2 ^ m * D) * (W : ℝ) ^ (k + 2)) := by
    have : 2 ^ m * 2 * (K.choose (k + 1 + 1) : ℝ) * (K * (2 ^ m * D) * (W : ℝ) ^ (k + 1 + 1)) ≤
        Q * (n * (2 ^ m * D) * (W : ℝ) ^ (k + 2)) := by gcongr
    linarith
  have ov : 4 * ((K : ℝ) ^ (k + 1 + 1) * ∑ a ∈ Finset.Ico 1 (k + 1 + 2), ((k + 1 + 1).choose a : ℝ) *
      ((K : ℝ) ^ (k + 1 + 1 - a) * ∑ y, ∑ z, shB θ H T W (k + 1) y z a)) ≤
      4 * (2 ^ (k + 2) * (n * (W : ℝ) ^ (k + 2) * η ^ (k + 2)) +
        2 ^ (k + 3) * greenC θ k * ((n : ℝ) ^ (k + 2) * ∑ y, Ms y ^ (k + 2))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [show k + 1 + 2 = (k + 2) + 1 from rfl, Finset.sum_Ico_succ_top (by omega), mul_add]
    refine add_le_add ?_ ?_
    · rw [Finset.mul_sum]
      have hB0 : 0 ≤ n * (W : ℝ) ^ (k + 2) * η ^ (k + 2) := by positivity
      calc _ ≤ ∑ a ∈ Finset.Ico 1 (k + 2), ((k + 2).choose a : ℝ) *
            (n * (W : ℝ) ^ (k + 2) * η ^ (k + 2)) := by
            refine Finset.sum_le_sum fun a ha => ?_
            obtain ⟨a1, a2⟩ := Finset.mem_Ico.1 ha
            have := sum_shB_le h0 h1 H hL hη hW (k := k) hn a1 (by omega)
            calc _ = ((k + 2).choose a : ℝ) * ((K : ℝ) ^ (k + 2) * ((K : ℝ) ^ (k + 2 - a) *
                  ∑ y, ∑ z, shB θ H T W (k + 1) y z a)) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
        _ ≤ _ := by
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ hB0
            have h2 : ∑ a ∈ Finset.range (k + 2 + 1), ((k + 2).choose a : ℝ) = 2 ^ (k + 2) := by
              exact_mod_cast Nat.sum_range_choose (k + 2)
            rw [← h2]
            exact Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => Finset.mem_range.2 (by
              have := (Finset.mem_Ico.1 ha).2; omega)) fun a _ _ => Nat.cast_nonneg _
    · have h2 := sum_cov_pow_le h0 h1 H hL hW hWm k
      have e3 : ∑ y, ∑ z, shB θ H T W (k + 1) y z (k + 2) = ∑ y, ∑ z, cov θ H T W y z ^ (k + 2) := by
        simp only [shB, show k + 1 + 1 - (k + 2) = 0 by omega, pow_zero, mul_one]
      rw [e3, show k + 1 + 1 = k + 2 from rfl, Nat.choose_self, Nat.sub_self, pow_zero]
      have hS : 0 ≤ ∑ y, Ms y ^ (k + 2) := Finset.sum_nonneg fun y _ => pow_nonneg (hL.nonneg y) _
      have hgC : 0 ≤ greenC θ k := by
        have := one_sub_qq_pos h1
        unfold greenC; positivity
      calc _ ≤ (K : ℝ) ^ (k + 2) * (2 ^ (k + 3) * greenC θ k *
            ((W : ℝ) ^ (k + 2) * ∑ y, Ms y ^ (k + 2))) := by
            simpa using mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 ^ (k + 3) * greenC θ k * (((K : ℝ) * W) ^ (k + 2) * ∑ y, Ms y ^ (k + 2)) := by
            rw [mul_pow]; ring
        _ ≤ _ := by gcongr
  have err2 : (2 ^ m * 2 * (K.choose (k + 1 + 1) : ℝ)) ^ 2 *
      (K * (2 ^ m * D) * (W : ℝ) ^ (2 * (k + 1 + 1))) ≤
      Q ^ 2 * (n * (2 ^ m * D) * (W : ℝ) ^ (2 * (k + 2))) := by gcongr
  have hsq : (EW θ H (unif m) n fun s => (YP m T W K (k + 1) s - e) ^ 2) =
      (EW θ H (unif m) n fun s => YP m T W K (k + 1) s ^ 2) - 2 * e * E1 + e ^ 2 := by
    have : ∀ s, (YP m T W K (k + 1) s - e) ^ 2 =
        YP m T W K (k + 1) s ^ 2 - 2 * e * YP m T W K (k + 1) s + e ^ 2 * 1 := fun s => by ring
    rw [EW_congr H _ this, EW_add, EW_sub, EW_mul_left, EW_mul_left, EW_one, sum_unif, mul_one]
  rw [hsq]
  have cross : 2 * e * (e - E1) ≤ 2 * Q ^ 2 * (n * (2 ^ m * D) * (W : ℝ) ^ (2 * (k + 2))) := by
    calc 2 * e * (e - E1) ≤ 2 * e * (Q * (n * (2 ^ m * D) * (W : ℝ) ^ (k + 2))) :=
          mul_le_mul_of_nonneg_left err1 (by positivity)
      _ ≤ 2 * (Q * (W : ℝ) ^ (k + 2)) * (Q * (n * (2 ^ m * D) * (W : ℝ) ^ (k + 2))) := by gcongr
      _ = _ := by rw [two_mul (k + 2), pow_add]; ring
  have : e * e = e ^ 2 := by ring
  nlinarith

end fixed

end DetectionPrecedesProfit
