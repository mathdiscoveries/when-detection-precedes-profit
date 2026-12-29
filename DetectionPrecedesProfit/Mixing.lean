/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Second
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixing

Fix `0 < θ < 1`. For every `δ > 0` there are a constant `C` and, for each `m`, a set of tables whose
probability decays exponentially in `m`, such that the following holds for all large `m`. For every
table outside the set, all transition probabilities over at least `C m` ticks are within `δ ^ m` of the
law of the word after `C m` ticks from a uniform word, uniformly in the first word, the last word and
the time (`mixing`). The proof iterates the second moment bound of `Second` over blocks of ticks.
-/

@[expose] public section

namespace DetectionPrecedesProfit

open Filter Topology

variable {m : ℕ} {θ : ℝ}

/-! ## Blocks of `L` ticks -/

theorem sum_vecMul_pow (H : Table m) (v : Word m → ℝ) (t : ℕ) :
    ∑ y, Matrix.vecMul v (chain θ H ^ t) y = ∑ x, v x := by
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, chain_pow_row_sum, mul_one]

/-- A block multiplies the square norm of a difference of laws by at most `hsDist`. -/
theorem sq_norm_block (H : Table m) (L : ℕ) (v : Word m → ℝ) (hv : ∑ x, v x = 0) :
    ∑ y, Matrix.vecMul v (chain θ H ^ L) y ^ 2 ≤ (∑ x, v x ^ 2) * hsDist θ H L := by
  have h : ∀ y, Matrix.vecMul v (chain θ H ^ L) y =
      ∑ x, v x * ((chain θ H ^ L) x y - shortLaw θ H y) := fun y => by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hv, zero_mul, sub_zero]
    rfl
  simp only [h]
  calc _ ≤ ∑ y, (∑ x, v x ^ 2) * ∑ x, ((chain θ H ^ L) x y - shortLaw θ H y) ^ 2 :=
        Finset.sum_le_sum fun y _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]; rfl

theorem sq_norm_blocks (H : Table m) (L : ℕ) (v : Word m → ℝ) (hv : ∑ x, v x = 0) (j : ℕ) :
    ∑ y, Matrix.vecMul v (chain θ H ^ (j * L)) y ^ 2 ≤ (∑ x, v x ^ 2) * hsDist θ H L ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, pow_add, ← Matrix.vecMul_vecMul, pow_succ, ← mul_assoc]
    exact (sq_norm_block H L _ (by rw [sum_vecMul_pow, hv])).trans
      (mul_le_mul_of_nonneg_right ih (hsDist_nonneg H L))

/-- Two walks are close after `j` blocks, at every word. -/
theorem sq_chain_sub_le (h0 : 0 < θ) (h1 : θ < 1) (H : Table m) (L j t : ℕ) (ht : j * L ≤ t)
    (x y : Word m) :
    ((chain θ H ^ t) x y - wordLaw θ H (j * L) y) ^ 2 ≤ 2 * hsDist θ H L ^ j := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  set v : Word m → ℝ := fun z => (chain θ H ^ s) x z - unif m z with hv
  have hv0 : ∑ z, v z = 0 := by
    rw [Finset.sum_sub_distrib, chain_pow_row_sum, sum_unif, sub_self]
  have hu : ∀ z, 0 ≤ unif m z ∧ unif m z ≤ 1 := fun z =>
    ⟨unif_nonneg z, by rw [unif]; exact pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hv2 : ∑ z, v z ^ 2 ≤ 2 := by
    calc _ ≤ ∑ z, ((chain θ H ^ s) x z + unif m z) := by
          refine Finset.sum_le_sum fun z _ => ?_
          obtain ⟨a1, a2⟩ := chain_pow_mem h0 h1 H s x z
          obtain ⟨b1, b2⟩ := hu z
          rw [hv]
          nlinarith [mul_nonneg a1 b1]
      _ = 2 := by rw [Finset.sum_add_distrib, chain_pow_row_sum, sum_unif]; norm_num
  have e : (chain θ H ^ (s + j * L)) x y - wordLaw θ H (j * L) y =
      Matrix.vecMul v (chain θ H ^ (j * L)) y := by
    rw [pow_add, Matrix.mul_apply, wordLaw]
    simp only [Matrix.vecMul, dotProduct, hv, sub_mul, Finset.sum_sub_distrib]
    rfl
  rw [e]
  refine (Finset.single_le_sum (f := fun y => Matrix.vecMul v (chain θ H ^ (j * L)) y ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ y)).trans ((sq_norm_blocks H L v hv0 j).trans ?_)
  exact mul_le_mul_of_nonneg_right hv2 (pow_nonneg (hsDist_nonneg H L) j)

/-- The law after more than `L` ticks is close to `μ` in square norm. -/
theorem sum_sq_wordLaw_sub_le (H : Table m) (s L : ℕ) :
    ∑ y, (wordLaw θ H (s + L) y - shortLaw θ H y) ^ 2 ≤
      (∑ x, wordLaw θ H s x ^ 2) * hsDist θ H L := by
  have h : ∀ y, wordLaw θ H (s + L) y - shortLaw θ H y =
      ∑ x, wordLaw θ H s x * ((chain θ H ^ L) x y - shortLaw θ H y) := fun y => by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, wordLaw_sum, one_mul]
    rw [wordLaw, pow_add, ← Matrix.vecMul_vecMul]
    rfl
  simp only [h]
  calc _ ≤ ∑ y, (∑ x, wordLaw θ H s x ^ 2) * ∑ x, ((chain θ H ^ L) x y - shortLaw θ H y) ^ 2 :=
        Finset.sum_le_sum fun y _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]; rfl

/-! ## Tables without large probabilities -/

/-- All transition probabilities over at least `2 R m` ticks, and all probabilities of a word at a
time from a uniform word, are at most `(e / 2) ^ m`. -/
def Flat (θ : ℝ) (R : ℕ) (e : ℝ) (H : Table m) : Prop :=
  (∀ t, 2 * R * m ≤ t → ∀ x y, (chain θ H ^ t) x y ≤ (e / 2) ^ m) ∧
    ∀ t y, wordLaw θ H t y ≤ (e / 2) ^ m

theorem Flat.mono {R : ℕ} {e e' : ℝ} {H : Table m} (h : Flat θ R e H) (he : 0 ≤ e) (hee : e ≤ e') :
    Flat θ R e' H := by
  have h' : (e / 2) ^ m ≤ (e' / 2) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
  exact ⟨fun t ht x y => (h.1 t ht x y).trans h', fun t y => (h.2 t y).trans h'⟩

theorem ind_lt_le_pow {z U : ℝ} (hU : 0 < U) (hz : 0 ≤ z) (J : ℕ) : ind (U < z) ≤ z ^ J / U ^ J := by
  by_cases h : U < z
  · rw [ind_true h, one_le_div (pow_pos hU J)]
    exact pow_le_pow_left₀ hU.le h.le J
  · rw [ind_false h]; positivity

theorem not_flat_le (h0 : 0 < θ) (h1 : θ < 1) (R : ℕ) {e : ℝ} (he : 0 < e) (J : ℕ) (H : Table m) :
    ind (¬Flat θ R e H) ≤
      ∑ x, ∑ y, (chain θ H ^ (2 * R * m)) x y ^ J / ((e / 2) ^ m) ^ J +
      ∑ t ∈ Finset.range (2 * R * m), ∑ y, wordLaw θ H t y ^ J / ((e / 2) ^ m) ^ J := by
  have hU : 0 < (e / 2) ^ m := by positivity
  have hc := fun x y => (chain_pow_mem h0 h1 H (2 * R * m) x y).1
  have hw := fun t y => (wordLaw_mem h0 h1 H t y).1
  have n1 : 0 ≤ ∑ x, ∑ y, (chain θ H ^ (2 * R * m)) x y ^ J / ((e / 2) ^ m) ^ J :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      div_nonneg (pow_nonneg (hc x y) J) (by positivity)
  have n2 : 0 ≤ ∑ t ∈ Finset.range (2 * R * m), ∑ y, wordLaw θ H t y ^ J / ((e / 2) ^ m) ^ J :=
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun y _ =>
      div_nonneg (pow_nonneg (hw t y) J) (by positivity)
  by_cases h : Flat θ R e H
  · rw [ind_false (not_not.2 h)]; exact add_nonneg n1 n2
  by_cases hA : ∀ x y, (chain θ H ^ (2 * R * m)) x y ≤ (e / 2) ^ m
  · have hbig : ∀ t, 2 * R * m ≤ t → ∀ x y, (chain θ H ^ t) x y ≤ (e / 2) ^ m := by
      intro t ht x y
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
      rw [pow_add, Matrix.mul_apply]
      calc _ ≤ ∑ z, (chain θ H ^ s) x z * (e / 2) ^ m :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hA z y)
              (chain_pow_nonneg h0 h1 H s x z)
        _ = _ := by rw [← Finset.sum_mul, chain_pow_row_sum, one_mul]
    have hB : ∃ t ∈ Finset.range (2 * R * m), ∃ y ∈ (Finset.univ : Finset (Word m)),
        (e / 2) ^ m < wordLaw θ H t y := by
      by_contra hB
      refine h ⟨hbig, fun t y => ?_⟩
      by_cases ht : 2 * R * m ≤ t
      · rw [wordLaw_eq]
        calc _ ≤ ∑ w : Word m, (1 / 2) ^ m * (e / 2) ^ m :=
              Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hbig t ht w y) (by positivity)
          _ = ((1 / 2) ^ m * 2 ^ m) * (e / 2) ^ m := by simp
          _ = _ := by rw [half_pow_mul, one_mul]
      · by_contra hlt
        exact hB ⟨t, Finset.mem_range.2 (not_le.1 ht), y, Finset.mem_univ y, not_le.1 hlt⟩
    refine le_add_of_nonneg_of_le n1 (le_trans (ind_mono fun _ => hB) ?_)
    refine (ind_exists_le _ _).trans (Finset.sum_le_sum fun t _ => (ind_exists_le _ _).trans ?_)
    exact Finset.sum_le_sum fun y _ => ind_lt_le_pow hU (hw t y) J
  · have hA' : ∃ x ∈ (Finset.univ : Finset (Word m)), ∃ y ∈ (Finset.univ : Finset (Word m)),
        (e / 2) ^ m < (chain θ H ^ (2 * R * m)) x y := by
      simp only [not_forall, not_le] at hA
      obtain ⟨x, y, h⟩ := hA
      exact ⟨x, Finset.mem_univ x, y, Finset.mem_univ y, h⟩
    refine le_add_of_le_of_nonneg (le_trans (ind_mono fun _ => hA') ?_) n2
    refine (ind_exists_le _ _).trans (Finset.sum_le_sum fun x _ => (ind_exists_le _ _).trans ?_)
    exact Finset.sum_le_sum fun y _ => ind_lt_le_pow hU (hc x y) J

/-- **Large probabilities are rare**, with every exponential rate. -/
theorem small_not_flat (h0 : 0 < θ) (h1 : θ < 1) {R : ℕ} (hR : qq θ ^ R ≤ 1 / 2) {e : ℝ}
    (he : 1 < e) {A : ℝ} (hA : 0 < A) :
    Small fun m => A ^ m * tableMean fun H : Table m => ind (¬Flat θ R e H) := by
  have he0 : 0 < e := by linarith
  obtain ⟨J, hJ⟩ := exists_pow_le (r := 1 / e) (by positivity) (by rwa [div_lt_one he0])
    (ε := 1 / (8 * A)) (by positivity)
  have hb : Sub fun m => ((2 * R * m : ℕ) : ℝ) := Sub.linear (2 * R) 0
  have hM : Sub fun m => ((J * (2 * R * m) + 1 : ℕ) : ℝ) :=
    (Sub.linear (J * (2 * R)) 1).mono (Eventually.of_forall fun m => by
      rw [abs_of_nonneg (Nat.cast_nonneg _), mul_assoc J])
  have p1 := (sub_cFix R hb hM).pow J
  have p2 := (sub_cUni hb hM).pow J
  have s0 : Small fun m => (1 / 2 : ℝ) ^ m := Small.geom (by norm_num) (by norm_num)
  refine ((s0.mul_sub p1).add (s0.mul_sub (hb.mul p2))).mono (Eventually.of_forall fun m => ?_)
  have hU : 0 < (e / 2) ^ m := by positivity
  have hAe : A ^ m * (4 ^ m * (1 / e ^ J) ^ m) ≤ (1 / 2) ^ m := by
    rw [← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [one_div_pow] at hJ
    calc A * (4 * (1 / e ^ J)) ≤ A * (4 * (1 / (8 * A))) := by gcongr
      _ = 1 / 2 := by field_simp; norm_num
  have hdiv : ∀ c : ℝ, (c * (1 / 2) ^ m) ^ J / ((e / 2) ^ m) ^ J = c ^ J * (1 / e ^ J) ^ m := by
    intro c
    rw [← div_pow, mul_div_assoc, ← div_pow, mul_pow, show (1 / 2 : ℝ) / (e / 2) = 1 / e by
      field_simp, ← pow_mul, mul_comm m J, pow_mul, one_div_pow]
  have k1 : ∀ x y : Word m, (tableMean fun H : Table m =>
      (chain θ H ^ (2 * R * m)) x y ^ J / ((e / 2) ^ m) ^ J) ≤
      cFix R m (2 * R * m) (J * (2 * R * m) + 1) ^ J * (1 / e ^ J) ^ m := by
    intro x y
    simp only [div_eq_mul_inv _ (((e / 2) ^ m) ^ J), tm_mul_right]
    rw [← div_eq_mul_inv, ← hdiv]
    exact div_le_div_of_nonneg_right (tm_chain_pow_le h0 h1 hR le_rfl x y J) (by positivity)
  have k2 : ∀ t ∈ Finset.range (2 * R * m), ∀ y : Word m, (tableMean fun H : Table m =>
      wordLaw θ H t y ^ J / ((e / 2) ^ m) ^ J) ≤
      cUni (2 * R * m) (J * (2 * R * m) + 1) ^ J * (1 / e ^ J) ^ m := by
    intro t ht y
    have ht := (Finset.mem_range.1 ht).le
    simp only [div_eq_mul_inv _ (((e / 2) ^ m) ^ J), tm_mul_right]
    rw [← div_eq_mul_inv, ← hdiv]
    refine div_le_div_of_nonneg_right ((tm_wordLaw_pow_le h0 h1 t y J).trans ?_) (by positivity)
    have a1 : (t : ℝ) ≤ (2 * R * m : ℕ) := by exact_mod_cast ht
    have a2 : ((J * t + 1 : ℕ) : ℝ) ≤ (J * (2 * R * m) + 1 : ℕ) := by
      exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left J ht) 1
    have a3 : cUni t (J * t + 1) ≤ cUni (2 * R * m) (J * (2 * R * m) + 1) := by
      unfold cUni; gcongr
    have a4 := cUni_nonneg t (J * t + 1)
    gcongr
  have hn : 0 ≤ tableMean fun H : Table m => ind (¬Flat θ R e H) := tm_nonneg fun H => ind_nonneg _
  rw [abs_of_nonneg (by positivity)]
  set P1 := cFix R m (2 * R * m) (J * (2 * R * m) + 1) ^ J with hP1
  set P2 := cUni (2 * R * m) (J * (2 * R * m) + 1) ^ J with hP2
  have hP1' : 0 ≤ P1 := pow_nonneg (cFix_nonneg _ _ _ _) J
  have hP2' : 0 ≤ P2 := pow_nonneg (cUni_nonneg _ _) J
  have hE : (tableMean fun H : Table m => ind (¬Flat θ R e H)) ≤
      4 ^ m * (P1 * (1 / e ^ J) ^ m) + (2 * R * m : ℕ) * (4 ^ m * (P2 * (1 / e ^ J) ^ m)) := by
    refine (tm_mono fun H => not_flat_le h0 h1 R he0 J H).trans ?_
    simp only [tm_add, tm_sum]
    refine add_le_add ((Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => k1 x y).trans
      (le_of_eq ?_)) ((Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun y _ => k2 t ht y).trans ?_)
    · simp only [Finset.sum_const, Finset.card_univ, card_strings, nsmul_eq_mul]
      push_cast
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
    · simp only [Finset.sum_const, Finset.card_univ, card_strings, nsmul_eq_mul, Finset.card_range]
      have : (2 : ℝ) ^ m ≤ 4 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
      push_cast
      gcongr
  calc _ ≤ A ^ m * (4 ^ m * (P1 * (1 / e ^ J) ^ m) +
        (2 * R * m : ℕ) * (4 ^ m * (P2 * (1 / e ^ J) ^ m))) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ = (A ^ m * (4 ^ m * (1 / e ^ J) ^ m)) * (P1 + (2 * R * m : ℕ) * P2) := by ring
    _ ≤ (1 / 2) ^ m * (P1 + (2 * R * m : ℕ) * P2) :=
        mul_le_mul_of_nonneg_right hAe (by positivity)
    _ = _ := by ring

/-! ## The uniform statement -/

/-- **Mixing.** This replaces the estimate (6) of the written proof. It serves both
`hidden_chain_limits` and the counting argument. -/
theorem mixing (h0 : 0 < θ) (h1 : θ < 1) {R : ℕ} (hR : qq θ ^ R ≤ 1 / 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (C : ℕ) (G : ∀ m, Set (Table m)) (e₁ : ℝ), 2 * R + 1 ≤ C ∧ 1 < e₁ ∧
      (Small fun m => tableMean fun H : Table m => ind (H ∈ G m)) ∧
      (∀ᶠ m in atTop, ∀ H : Table m, H ∉ G m → ∀ t, C * m ≤ t → ∀ x y,
        |(chain θ H ^ t) x y - wordLaw θ H (C * m) y| ≤ δ ^ m) ∧
      Small fun m => tableMean fun H : Table m => ind (Flat θ R e₁ H) *
        ∑ y, |wordLaw θ H (C * m) y - shortLaw θ H y| := by
  obtain ⟨c, hc, hs⟩ := small_hsDist h0 h1 hR
  obtain ⟨e₁, he₁, hse⟩ := hs.exists_mul_pow 1
  have hse := hse e₁ he₁ le_rfl
  obtain ⟨r, hr0, hr1, hr⟩ := hs
  have hs0 : 0 < √r := Real.sqrt_pos.2 hr0
  have hs1 : √r < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hr1
  have hrr : ∀ m : ℕ, √r ^ m * √r ^ m = r ^ m := fun m => by
    rw [← mul_pow, Real.mul_self_sqrt hr0.le]
  obtain ⟨j₀, hj₀⟩ := exists_pow_le hs0 hs1 (ε := δ ^ 2 / 2) (by positivity)
  set j := j₀ + 1 with hj
  have hjp : √r ^ j ≤ δ ^ 2 / 2 := (pow_le_pow_of_le_one hs0.le hs1.le (Nat.le_succ j₀)).trans hj₀
  have hjc : 2 * R + 1 ≤ j * c := hc.trans (Nat.le_mul_of_pos_left c (by omega))
  refine ⟨j * c, fun m => {H | √r ^ m < hsDist θ H (c * m)}, e₁, hjc, he₁, ?_, ?_, ?_⟩
  · refine (Small.geom hs0 hs1).mono (hr.mono fun m hm => ?_)
    rw [abs_of_nonneg (tm_nonneg fun H => ind_nonneg _)]
    have hp : 0 < √r ^ m := by positivity
    have h2 : √r ^ m * (tableMean fun H : Table m => ind (H ∈ {H | √r ^ m < hsDist θ H (c * m)})) ≤
        √r ^ m * √r ^ m := by
      rw [hrr, ← tm_mul_left]
      refine (tm_mono fun H => ?_).trans ((le_abs_self _).trans hm)
      by_cases h : √r ^ m < hsDist θ H (c * m)
      · rw [ind_true (by exact h), mul_one]; exact h.le
      · rw [ind_false (by exact h), mul_zero]; exact hsDist_nonneg H _
    exact le_of_mul_le_mul_left h2 hp
  · filter_upwards [eventually_ge_atTop 1] with m hm
    intro H hH t ht x y
    have hH : hsDist θ H (c * m) ≤ √r ^ m := not_lt.1 hH
    rw [mul_assoc] at ht ⊢
    have h2 := sq_chain_sub_le h0 h1 H (c * m) j t ht x y
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ 2 * hsDist θ H (c * m) ^ j := h2
      _ ≤ 2 * (√r ^ m) ^ j := by
          have := pow_le_pow_left₀ (hsDist_nonneg H (c * m)) hH j
          linarith
      _ = 2 * (√r ^ j) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm m j]
      _ ≤ 2 * (δ ^ 2 / 2) ^ m := by gcongr
      _ = (2 * (1 / 2) ^ m) * (δ ^ m) ^ 2 := by
          rw [div_eq_mul_one_div, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 m]; ring
      _ ≤ 1 * (δ ^ m) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hm
          linarith
      _ = _ := one_mul _
  · have h3 : Small fun m => tableMean fun H : Table m => (ind (Flat θ R e₁ H) *
        ∑ y, |wordLaw θ H (j * c * m) y - shortLaw θ H y|) ^ 2 := by
      refine hse.mono (Eventually.of_forall fun m => ?_)
      rw [abs_of_nonneg (tm_nonneg fun H => sq_nonneg _), pow_one, ← tm_mul_right]
      refine tm_mono fun H => ?_
      have hh := hsDist_nonneg (θ := θ) H (c * m)
      by_cases hF : Flat θ R e₁ H
      swap
      · rw [ind_false hF, zero_mul]
        have : 0 ≤ e₁ ^ m := by positivity
        have := mul_nonneg hh this
        simpa using this
      rw [ind_true hF, one_mul]
      have e2 : j * c * m = j₀ * (c * m) + c * m := by rw [hj]; ring
      have h4 := sum_sq_wordLaw_sub_le (θ := θ) H (j₀ * (c * m)) (c * m)
      rw [← e2] at h4
      have h5 : ∑ x, wordLaw θ H (j₀ * (c * m)) x ^ 2 ≤ (e₁ / 2) ^ m := by
        calc _ ≤ ∑ x, (e₁ / 2) ^ m * wordLaw θ H (j₀ * (c * m)) x := by
              refine Finset.sum_le_sum fun x _ => ?_
              rw [sq]
              exact mul_le_mul_of_nonneg_right (hF.2 _ x) (wordLaw_mem h0 h1 H _ x).1
          _ = _ := by rw [← Finset.mul_sum, wordLaw_sum, mul_one]
      have h6 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Word m)) (fun _ => (1 : ℝ))
        fun y => |wordLaw θ H (j * c * m) y - shortLaw θ H y|
      simp only [one_mul, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, card_strings,
        nsmul_eq_mul, mul_one] at h6
      push_cast at h6
      calc _ ≤ 2 ^ m * ((e₁ / 2) ^ m * hsDist θ H (c * m)) :=
            h6.trans (mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_right h5 hh))
              (by positivity))
        _ = (2 * (e₁ / 2)) ^ m * hsDist θ H (c * m) := by rw [mul_pow]; ring
        _ = _ := by rw [mul_div_cancel₀ _ two_ne_zero, mul_comm]
    refine (Small.of_sq h3).mono (Eventually.of_forall fun m => ?_)
    have hn : ∀ H : Table m, 0 ≤ ind (Flat θ R e₁ H) *
        ∑ y, |wordLaw θ H (j * c * m) y - shortLaw θ H y| := fun H =>
      mul_nonneg (ind_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    rw [abs_of_nonneg (tm_nonneg hn)]
    exact tm_mono fun H => le_abs_self _

end DetectionPrecedesProfit
