/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Short
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The second moment of a long walk

Fix `0 < θ < 1`. There is an integer `ℓ ≥ 1` such that, for walks of `L = ℓ m` ticks, the matrix `K ^ L`
is close to the matrix whose rows are all `μ`: the sum of the squares of all entries of the difference,
averaged over the table, decays exponentially in `m` (`small_hsDist`).
-/

@[expose] public section

namespace DetectionPrecedesProfit

open Filter Topology

variable {m : ℕ} {θ : ℝ}

/-- The sum of the squares of the entries of `K ^ L - 1 μ`, where the rows of `1 μ` are `μ`. -/
noncomputable def hsDist (θ : ℝ) (H : Table m) (L : ℕ) : ℝ :=
  ∑ x, ∑ y, ((chain θ H ^ L) x y - shortLaw θ H y) ^ 2

theorem hsDist_nonneg (H : Table m) (L : ℕ) : 0 ≤ hsDist θ H L :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sum_chain_col (H : Table m) (t : ℕ) (y : Word m) :
    ∑ x, (chain θ H ^ t) x y = 2 ^ m * wordLaw θ H t y := by
  rw [wordLaw_eq, ← Finset.mul_sum, ← mul_assoc, ← mul_pow, mul_one_div_cancel two_ne_zero,
    one_pow, one_mul]

theorem hsDist_eq (H : Table m) (L : ℕ) :
    hsDist θ H L = ∑ x, ∑ y, (chain θ H ^ L) x y ^ 2 -
      2 * (2 ^ m * ∑ y, wordLaw θ H L y * shortLaw θ H y) + powMean (shortLaw θ H) 2 := by
  rw [powMean_eq _ (by norm_num), hsDist]
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1
  · congr 1
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_chain_col]; ring
  · simp

theorem chain_succ_row (H : Table m) (t : ℕ) (x : Word m) :
    (chain θ H ^ (t + 1)) x = Matrix.vecMul ((chain θ H ^ t) x) (chain θ H) := by
  funext y
  rw [pow_succ, Matrix.mul_apply]
  rfl

theorem wordLaw_succ (H : Table m) (t : ℕ) :
    wordLaw θ H (t + 1) = Matrix.vecMul (wordLaw θ H t) (chain θ H) := by
  rw [wordLaw, pow_succ, ← Matrix.vecMul_vecMul]; rfl

/-- The error of `tm_sib_upper`, for all times up to `L`. -/
noncomputable def upErr (θ : ℝ) (R m L : ℕ) : ℝ :=
  cFix R m L (L + 1) * (2 * irrB m (m - m / 8 - 1) L + m * qq θ ^ (m / 8))

theorem irrB_mono {l n n' : ℕ} (h : n ≤ n') : irrB m l n ≤ irrB m l n' := by
  have h : (n : ℝ) ≤ n' := by exact_mod_cast h
  unfold irrB cUni
  gcongr

theorem cFix_mono₂ {R t t' M M' : ℕ} (h : t ≤ t') (h' : M ≤ M') : cFix R m t M ≤ cFix R m t' M' := by
  have h : (t : ℝ) ≤ t' := by exact_mod_cast h
  have h' : (M : ℝ) ≤ M' := by exact_mod_cast h'
  unfold cFix
  gcongr

theorem upErr_nonneg (h0 : 0 < θ) (R m L : ℕ) : 0 ≤ upErr θ R m L := by
  have := cFix_nonneg R m L (L + 1)
  have := irrB_nonneg m (m - m / 8 - 1) L
  have := (qq_pos h0).le
  unfold upErr; positivity

/-- **The long walk, from above.** -/
theorem tm_sq_upper (h0 : 0 < θ) (h1 : θ < 1) {R : ℕ} (hR : qq θ ^ R ≤ 1 / 2) (hm : 3 ≤ m) (L n : ℕ)
    (hn : 2 * R * m + m + n ≤ L) :
    (tableMean fun H : Table m => ∑ x, ∑ y, (chain θ H ^ (2 * R * m + m + n)) x y ^ 2) ≤
      rr θ ^ n * 2 ^ m + (1 / 2 + upErr θ R m L) / (1 - rr θ) := by
  have hr0 := rr_pos θ
  have hr1 : 0 < 1 - rr θ := by linarith [rr_lt_one h0 h1]
  have he := upErr_nonneg h0 R m L
  induction n with
  | zero =>
    have h2 : (tableMean fun H : Table m => ∑ x, ∑ y, (chain θ H ^ (2 * R * m + m)) x y ^ 2) ≤
        2 ^ m := by
      calc _ ≤ tableMean fun H : Table m => ∑ x : Word m, (1 : ℝ) := by
            refine tm_mono fun H => Finset.sum_le_sum fun x _ => ?_
            rw [← chain_pow_row_sum θ H (2 * R * m + m) x]
            refine Finset.sum_le_sum fun y _ => ?_
            have := chain_pow_mem h0 h1 H (2 * R * m + m) x y
            nlinarith [this.1, this.2]
        _ = _ := by rw [tm_const]; simp
    have : 0 ≤ (1 / 2 + upErr θ R m L) / (1 - rr θ) := by positivity
    rw [add_zero, pow_zero, one_mul]
    linarith
  | succ n ih =>
    have ih := ih (by omega)
    set t := 2 * R * m + m + n with ht
    have hs := tm_sib_upper h0 h1 hR (t := t) (l := m - m / 8 - 1) (h := m / 8) (m := m) (by omega)
      (by omega) (by omega)
    have hs' : cFix R m t (t + 1) * (2 * irrB m (m - m / 8 - 1) t + m * qq θ ^ (m / 8)) ≤
        upErr θ R m L := by
      have a1 := cFix_mono₂ (R := R) (m := m) (show t ≤ L by omega) (show t + 1 ≤ L + 1 by omega)
      have a2 := irrB_mono (m := m) (l := m - m / 8 - 1) (show t ≤ L by omega)
      have a3 := irrB_nonneg m (m - m / 8 - 1) t
      have a4 := (qq_pos h0).le
      have a5 := cFix_nonneg R m L (L + 1)
      unfold upErr
      gcongr
    have e1 : (tableMean fun H : Table m => ∑ x, ∑ y, (chain θ H ^ (t + 1)) x y ^ 2) =
        rr θ * (tableMean fun H : Table m => ∑ x, ∑ y, (chain θ H ^ t) x y ^ 2) +
          tableMean fun H : Table m => ∑ x, ∑ w, (chain θ H ^ t) x w * (chain θ H ^ t) x (flip w) *
            sibP θ H w := by
      rw [← tm_mul_left, ← tm_add]
      refine tm_congr fun H => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [chain_succ_row, sq]
      exact sum_step_mul (by omega) H _ _
    rw [← add_assoc, e1]
    calc _ ≤ rr θ * (rr θ ^ n * 2 ^ m + (1 / 2 + upErr θ R m L) / (1 - rr θ)) +
          (1 / 2 + upErr θ R m L) := by
          refine add_le_add (mul_le_mul_of_nonneg_left ih hr0.le) (by linarith)
      _ = _ := by rw [pow_succ]; field_simp; ring

/-- **The product of the long and the short law, from below.** -/
theorem tm_cross_lower (h0 : 0 < θ) (h1 : θ < 1) (hm : 3 ≤ m) (t L d : ℕ) (hd : d ≤ m / 8)
    (hL : t + d ≤ L) :
    1 / 2 * (1 - irrB m (m - m / 8 - 1) L - rr θ ^ d) / (1 - rr θ) ≤
      tableMean fun H : Table m => 2 ^ m * ∑ y, wordLaw θ H (t + d) y * wordLaw θ H d y := by
  have hr0 := rr_pos θ
  have hr1 : 0 < 1 - rr θ := by linarith [rr_lt_one h0 h1]
  have hi := irrB_nonneg m (m - m / 8 - 1) L
  induction d with
  | zero =>
    have e : (tableMean fun H : Table m => 2 ^ m * ∑ y, wordLaw θ H (t + 0) y * wordLaw θ H 0 y) =
        1 := by
      have : ∀ H : Table m, 2 ^ m * ∑ y, wordLaw θ H (t + 0) y * wordLaw θ H 0 y = 1 := by
        intro H
        have h2 : ∀ y : Word m, wordLaw θ H 0 y = (1 / 2) ^ m := fun y => by
          rw [wordLaw, pow_zero, Matrix.vecMul_one]
        simp only [h2, ← Finset.sum_mul, wordLaw_sum, one_mul]
        rw [mul_comm, half_pow_mul]
      simp only [this, tm_const]
    rw [e, pow_zero, div_le_one hr1]
    linarith
  | succ d ih =>
    have ih := ih (by omega) (by omega)
    have hs := tm_sib_lower (m := m) h0 h1 (t := t + d) (d := d) (l := m - m / 8 - 1) (h := m / 8)
      (by omega) (by omega) (by omega)
    have h2 := irrB_mono (m := m) (l := m - m / 8 - 1) (show t + d ≤ L by omega)
    have e1 : (tableMean fun H : Table m => 2 ^ m * ∑ y, wordLaw θ H (t + (d + 1)) y *
        wordLaw θ H (d + 1) y) =
        rr θ * (tableMean fun H : Table m => 2 ^ m * ∑ y, wordLaw θ H (t + d) y * wordLaw θ H d y) +
          tableMean fun H : Table m =>
            2 ^ m * ∑ w, wordLaw θ H (t + d) w * wordLaw θ H d (flip w) * sibP θ H w := by
      rw [← tm_mul_left, ← tm_add]
      refine tm_congr fun H => ?_
      rw [← add_assoc, wordLaw_succ, wordLaw_succ, sum_step_mul (by omega)]
      ring
    rw [e1]
    refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left ih hr0.le)
      ((mul_le_mul_of_nonneg_left (sub_le_sub_left h2 1) (by norm_num)).trans hs))
    rw [pow_succ]
    field_simp
    ring

/-! ## Rates -/

theorem Sub.linear (c d : ℕ) : Sub fun m => ((c * m + d : ℕ) : ℝ) := by
  push_cast
  exact ((Sub.const c).mul Sub.nat).add (Sub.const d)

theorem sub_cFix (R : ℕ) {t M : ℕ → ℕ} (ht : Sub fun m => (t m : ℝ)) (hM : Sub fun m => (M m : ℝ)) :
    Sub fun m => cFix R m (t m) (M m) := by
  unfold cFix
  exact ((ht.add (Sub.const 1)).mul (hM.add ht)).add ((Sub.nat.mul (hM.add ht)).pow R)

theorem sub_cUni {t M : ℕ → ℕ} (ht : Sub fun m => (t m : ℝ)) (hM : Sub fun m => (M m : ℝ)) :
    Sub fun m => cUni (t m) (M m) := by
  unfold cUni
  exact (ht.add (Sub.const 1)).mul (hM.add ht)

theorem small_irrB {n : ℕ → ℕ} (hn : Sub fun m => (n m : ℝ)) :
    Small fun m => irrB m (m - m / 8 - 1) (n m) := by
  have s1 : Small fun m => (1 / 2 : ℝ) ^ m := Small.geom (by norm_num) (by norm_num)
  have s2 : Small fun m => (1 / 2 : ℝ) ^ (m - m / 8 - 1) := by
    refine ((Small.geom_eighth (r := 1 / 2) (by norm_num) (by norm_num))).mono ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  unfold irrB
  exact ((sub_cUni hn (M := fun _ => 0) (Sub.const _)).mul_small s1).add
    (((Sub.nat.add hn).pow 2).mul_small s2)

theorem small_upErr (h0 : 0 < θ) (h1 : θ < 1) (R c : ℕ) : Small fun m => upErr θ R m (c * m) := by
  have hL : Sub fun m => ((c * m : ℕ) : ℝ) := Sub.linear c 0
  have hL' : Sub fun m => ((c * m + 1 : ℕ) : ℝ) := Sub.linear c 1
  unfold upErr
  exact (sub_cFix R hL hL').mul_small (((Sub.const 2).mul_small (small_irrB hL)).add
    (Sub.nat.mul_small (Small.geom_eighth (qq_pos h0) (qq_lt_one h1))))

theorem exists_pow_le {r : ℝ} (_h0 : 0 < r) (h1 : r < 1) {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, r ^ n ≤ ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε h1
  exact ⟨n, hn.le⟩

/-- **The second moment.** For a suitable `c` the mean of `hsDist θ H (c m)` is small. -/
theorem small_hsDist (h0 : 0 < θ) (h1 : θ < 1) {R : ℕ} (hR : qq θ ^ R ≤ 1 / 2) :
    ∃ c : ℕ, 2 * R + 1 ≤ c ∧ Small fun m => tableMean fun H : Table m => hsDist θ H (c * m) := by
  have hr0 := rr_pos θ
  have hr1 : 0 < 1 - rr θ := by linarith [rr_lt_one h0 h1]
  obtain ⟨α, hα⟩ := exists_pow_le hr0 (rr_lt_one h0 h1) (ε := 1 / 4) (by norm_num)
  set c := 2 * R + 1 + α with hc
  refine ⟨c, by omega, ?_⟩
  have s1 : Small fun m => (rr θ ^ α * 2) ^ m := Small.geom (by positivity) (by linarith)
  have s2 := (small_upErr h0 h1 R c).mul_sub (Sub.const (1 / (1 - rr θ)))
  have s3 := ((small_irrB (n := fun m => c * m) (Sub.linear c 0)).add
    (Small.geom_eighth hr0 (rr_lt_one h0 h1))).mul_sub (Sub.const (1 / (1 - rr θ)))
  have s4 := Small.of_sq (small_powMean_shortLaw h0 h1 2)
  refine (((s1.add s2).add s3).add s4).mono ?_
  filter_upwards [eventually_ge_atTop 3] with m hm
  rw [abs_of_nonneg (tm_nonneg fun H => hsDist_nonneg H _)]
  have u := tm_sq_upper (m := m) h0 h1 hR hm (c * m) (α * m) (le_of_eq (by rw [hc]; ring))
  have hmc : m / 8 ≤ c * m := (Nat.div_le_self m 8).trans (Nat.le_mul_of_pos_left m (by omega))
  have x := tm_cross_lower (m := m) h0 h1 hm (c * m - m / 8) (c * m) (m / 8) le_rfl (by omega)
  rw [show c * m - m / 8 + m / 8 = c * m by omega] at x
  rw [show 2 * R * m + m + α * m = c * m by rw [hc]; ring] at u
  have w : (tableMean fun H : Table m => powMean (shortLaw θ H) 2) ≤ limitMoment θ 2 +
      tableMean fun H : Table m => |powMean (shortLaw θ H) 2 - limitMoment θ 2| := by
    rw [← tm_const (m := m) (limitMoment θ 2), ← tm_add]
    simp only [tm_const]
    exact tm_mono fun H => by linarith [le_abs_self (powMean (shortLaw θ H) 2 - limitMoment θ 2)]
  have e : (tableMean fun H : Table m => hsDist θ H (c * m)) =
      (tableMean fun H : Table m => ∑ x, ∑ y, (chain θ H ^ (c * m)) x y ^ 2) -
      2 * (tableMean fun H : Table m =>
        2 ^ m * ∑ y, wordLaw θ H (c * m) y * wordLaw θ H (m / 8) y) +
      tableMean fun H : Table m => powMean (shortLaw θ H) 2 := by
    rw [← tm_mul_left, ← tm_sub, ← tm_add]
    exact tm_congr fun H => hsDist_eq H _
  rw [e]
  have hM := limitMoment_two θ
  have k1 : rr θ ^ (α * m) * 2 ^ m = (rr θ ^ α * 2) ^ m := by rw [mul_pow, pow_mul]
  rw [k1] at u
  have k2 : (1 / 2 + upErr θ R m (c * m)) / (1 - rr θ) =
      limitMoment θ 2 + upErr θ R m (c * m) * (1 / (1 - rr θ)) := by rw [hM]; ring
  have k3 : 1 / 2 * (1 - irrB m (m - m / 8 - 1) (c * m) - rr θ ^ (m / 8)) / (1 - rr θ) =
      limitMoment θ 2 - 1 / 2 * ((irrB m (m - m / 8 - 1) (c * m) + rr θ ^ (m / 8)) *
        (1 / (1 - rr θ))) := by rw [hM]; ring
  rw [k2] at u
  rw [k3] at x
  linarith

end DetectionPrecedesProfit
