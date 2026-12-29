/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Averages
public import DetectionPrecedesProfit.Unmarked
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The limits of the counts

The main result of the counting argument. See `count_limits`.
-/

@[expose] public section

namespace DetectionPrecedesProfit

open Filter Topology

variable {θ : ℝ}

/-- **The counts for long records.** Let `0 < θ < 1` and `w > 0` with `w ^ (k + 2) = 1 / 2`. Put
`λ = ldk k m n = n ^ (k + 2) / N ^ (k + 1)` and `L = bet θ k * limitMoment θ (k + 2) * λ`. There are
a constant `A ≥ 0` and errors `ε m → 0` such that, for all large `m` and all `n ≤ m (2 w) ^ m`:
1. the mean of `YY m (k + 1) n` is within `ε m` of `L`;
2. the mean of `CC m (k + 1) n` is at most `ε m`;
3. the mean of `|YY m (k + 1) n - L|` is at most `ε m + A (1 + √λ)`;
4. the mean of `CC m k n`, the number of all increasing `(k + 2)`-tuples of times with the same
   word, is within `ε m` of `M_{k+2} λ / (k + 2)!`.
All means are over the table and the record. -/
theorem count_limits (h0 : 0 < θ) (h1 : θ < 1) {k : ℕ} {w : ℝ} (hw0 : 0 < w)
    (hw : w ^ (k + 2) = 1 / 2) :
    ∃ (A : ℝ) (ε : ℕ → ℝ), 0 ≤ A ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, (n : ℝ) ≤ m * (2 * w) ^ m →
        |(tableMean fun H : Table m => EW θ H (unif m) n (YY m (k + 1) n)) -
            bet θ k * limitMoment θ (k + 2) * ldk k m n| ≤ ε m ∧
        (tableMean fun H : Table m => EW θ H (unif m) n (CC m (k + 1) n)) ≤ ε m ∧
        (tableMean fun H : Table m => EW θ H (unif m) n fun s =>
          |YY m (k + 1) n s - bet θ k * limitMoment θ (k + 2) * ldk k m n|) ≤
            ε m + A * (1 + √(ldk k m n)) ∧
        |(tableMean fun H : Table m => EW θ H (unif m) n (CC m k n)) -
            limitMoment θ (k + 2) / ((k + 2).factorial : ℝ) * ldk k m n| ≤ ε m := by
  obtain ⟨hwh, hw1⟩ := rate_mem hw0 hw
  obtain ⟨R, hR⟩ := exists_pow_le (qq_pos h0) (qq_lt_one h1) (ε := 1 / 2) (by norm_num)
  set δ : ℝ := (1 / 2) ^ (2 * k + 9) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 4 := by
    calc δ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = _ := by norm_num
  obtain ⟨C, G, e₁, hRC, he₁, sG, hG, sd⟩ := mixing h0 h1 hR hδ0
  obtain ⟨e₂, he₂, s2⟩ := sG.exists_mul_pow (k + 2)
  obtain ⟨e₃, he₃, s3⟩ := sd.exists_mul_pow (k + 1)
  obtain ⟨e₄, he₄, s4⟩ := (Small.geom hw0 hw1).exists_mul_pow (k + 3)
  set e := min (min e₁ e₂) (min e₃ e₄) with hedef
  have he : 1 < e := lt_min (lt_min he₁ he₂) (lt_min he₃ he₄)
  have hee₁ : e ≤ e₁ := (min_le_left _ _).trans (min_le_left _ _)
  have s2 := s2 e he ((min_le_left _ _).trans (min_le_right _ _))
  have s3 := s3 e he ((min_le_right _ _).trans (min_le_left _ _))
  have hs := s4 e he ((min_le_right _ _).trans (min_le_right _ _))
  clear s4
  -- the parameters
  set T : ℕ → ℕ := fun m => C * m with hT
  set W : ℕ → ℕ := fun m => m ^ (k + 4) with hW
  set X : ℕ → ℝ := fun m => m * (2 * w) ^ m with hX
  set U : ℕ → ℝ := fun m => (e / 2) ^ m with hU
  set D : ℕ → ℝ := fun m => δ ^ m with hD
  set η : ℕ → ℝ := fun m => 2 * m * (w * e) ^ m with hη
  set Lb : ℕ → ℝ := fun m => (m : ℝ) ^ (k + 2) with hLb
  set r : ℕ → ℝ := fun m => T m * cUni (T m) 0 * (1 / (1 - qq θ)) with hr
  have hM := (limitMoment_pos h0 h1 (k + 2)).le
  have hβ := (bet_pos h0 h1 k).le
  have hq := one_sub_qq_pos h1
  have hX0 : ∀ m, 0 ≤ X m := fun m => by positivity
  have hU0 : ∀ m, 0 ≤ U m := fun m => by positivity
  have hD0 : ∀ m, 0 ≤ D m := fun m => by positivity
  have hη0 : ∀ m, 0 ≤ η m := fun m => by positivity
  have hL0 : ∀ m, 0 ≤ Lb m := fun m => by positivity
  have hDU : ∀ m, D m ≤ U m := fun m => pow_le_pow_left₀ hδ0.le (by linarith) m
  have hXη : ∀ m, X m * (U m + D m) ≤ η m := fun m => by
    calc X m * (U m + D m) ≤ X m * (2 * U m) :=
          mul_le_mul_of_nonneg_left (by linarith [hDU m]) (hX0 m)
      _ = 2 * m * ((2 * w) ^ m * (e / 2) ^ m) := by simp only [hX, hU]; ring
      _ = η m := by
          rw [← mul_pow]
          have : 2 * w * (e / 2) = w * e := by ring
          rw [this]
  -- the rates
  have subT : Sub fun m => (T m : ℝ) :=
    ((Sub.const C).mul Sub.nat).mono (Eventually.of_forall fun m => by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; simp only [hT]; push_cast; exact le_rfl)
  have subr : Sub r := (subT.mul (sub_cUni subT (Sub.const 0 |>.mono (Eventually.of_forall
    fun m => by simp)))).mul (Sub.const _)
  have subL : Sub Lb := Sub.natPow _
  have sU : Small U := small_U hw0 hw he hs
  have sη : Small η := small_eta hw0 he hs
  have sUη : Small fun m => 2 ^ m * U m * η m := small_Ueta hw0 he hs
  have sErr : ∀ j, Small fun m => errB θ m (T m) j (U m) (η m) (r m) := fun j =>
    small_errB θ j subT sU sη sUη subr
  have hUe : ∀ m : ℕ, 2 ^ m * U m = e ^ m := fun m => by
    simp only [hU]; rw [← mul_pow, mul_div_cancel₀ _ (two_ne_zero)]
  set dl : ℕ → ℝ := fun m => tableMean fun H : Table m => delE θ k (T m) R e₁ (U m) (D m) H with hdl
  have hdl0 : ∀ m, 0 ≤ dl m := fun m => tm_nonneg fun H => delE_nonneg (hU0 m) (hD0 m) H
  have sdl : Small dl := by
    have a := (small_powMean_shortLaw h0 h1 (k + 2)).of_sq
    have b : Small fun m => 2 ^ m * D m * (e ^ m) ^ (k + 1) := by
      refine (small_we hw0 he hs (k + 1) (by omega)).le (fun m => by positivity) fun m =>
        mul_le_mul_of_nonneg_right ?_ (by positivity)
      simp only [hD]
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) m
    refine (a.add ((s3.add b).const_mul (((k + 1 : ℕ) + 1) * 2 ^ (k + 1)))).congr fun m => ?_
    simp only [hdl]
    rw [tm_delE, show 2 ^ m * (2 * U m) = 2 * e ^ m by rw [← hUe m]; ring]
    ring
  have snf := fun (A : ℝ) (hA : 0 < A) => small_not_flat h0 h1 hR he hA
  -- the errors
  set P : ∀ m, Table m → Prop := fun m H => Flat θ R e H with hP
  set Q : ∀ m, Table m → Prop := fun m H => H ∈ G m with hQ
  set gE : ℕ → ℝ := fun m => goodE θ k m (T m) (W m) (X m) (U m) (D m) (η m) (Lb m) (dl m) (r m)
    with hgE
  set bE : ℕ → ℝ := fun m => tableMean fun H : Table m =>
    badE θ k m (X m) (U m) (Lb m) (P m H) (Q m H) with hbE
  set cE : ℕ → ℝ := fun m => 2 ^ m * η m ^ (k + 3) + errB θ m (T m) (k + 1) (U m) (η m) (r m) +
    (tableMean fun H : Table m => ind (¬P m H)) * X m ^ (k + 3) with hcE
  set vE : ℕ → ℝ := fun m => err₂ k m (W m) (X m) (D m) (η m) + varC θ k * (Lb m * dl m) with hvE
  have tg : Tendsto gE atTop (𝓝 0) := by
    have l := (tendsto_loss (k := k) hw0 hw1 C).mul_const (limitMoment θ (k + 2))
    have a := ((subL.mul_small sdl).tendsto.add l).const_mul (bet θ k)
    have b := ((sErr k).const_mul 2).tendsto
    have c := (small_err₁ hw0 hw).tendsto
    have := (a.add b).add c
    simp only [zero_mul, add_zero, mul_zero] at this
    exact this
  have tb : Small bE := by
    have a1 := (subL.mul_small s2).const_mul (bet θ k)
    have a2 := (subL.mul_small sG).const_mul (bet θ k * limitMoment θ (k + 2))
    have a3 := (subL.mul_small (snf ((2 * w) ^ (k + 2)) (by positivity))).const_mul 2
    have a4 := (subL.mul_small (snf 1 one_pos)).const_mul (bet θ k * limitMoment θ (k + 2))
    refine ((a1.add a2).add (a3.add a4)).congr fun m => ?_
    simp only [hbE, badE, tm_add, tm_mul_right]
    rw [hUe m]
    simp only [hX, hLb, hP, hQ]
    rw [mul_pow, pow_right_comm (2 * w) m, one_pow]
    ring
  have tc : Small cE := by
    have a3 := (Sub.natPow (k + 3)).mul_small (snf ((2 * w) ^ (k + 3)) (by positivity))
    refine (((small_etaPow hw hs).add (sErr (k + 1))).add a3).congr fun m => ?_
    simp only [hcE, hX, hP]
    rw [mul_pow (m : ℝ), pow_right_comm (2 * w) m]
    ring
  have tv : Small vE := (small_err₂ hw0 hw he hs).add ((subL.mul_small sdl).const_mul _)
  have hbE0 : ∀ m, 0 ≤ bE m := fun m => tm_nonneg fun H => by
    unfold badE
    have i1 := ind_nonneg (Q m H)
    have i2 := ind_nonneg (¬P m H)
    have := hX0 m
    have := hU0 m
    have := hL0 m
    positivity
  have hr0 : ∀ m, 0 ≤ r m := fun m => by
    have := cUni_nonneg (T m) 0
    simp only [hr]; positivity
  have herr0 : ∀ j m, 0 ≤ errB θ m (T m) j (U m) (η m) (r m) := fun j m =>
    errB_nonneg h0 h1 m (T m) j (hU0 m) (hη0 m) (hr0 m)
  have hgE0 : ∀ m, 0 ≤ gE m := fun m => by
    have := hX0 m
    have := hD0 m
    have := hL0 m
    have := hdl0 m
    have := herr0 k m
    simp only [hgE]
    unfold goodE lossB err₁; positivity
  have hcE0 : ∀ m, 0 ≤ cE m := fun m => by
    have := hX0 m
    have := hη0 m
    have := herr0 (k + 1) m
    have : 0 ≤ tableMean fun H : Table m => ind (¬P m H) := tm_nonneg fun H => ind_nonneg _
    simp only [hcE]; positivity
  have hvE0 : ∀ m, 0 ≤ vE m := fun m => by
    have := hX0 m
    have := hD0 m
    have := hη0 m
    have := hL0 m
    have := hdl0 m
    have := varC_nonneg h1 k
    simp only [hvE]
    unfold err₂; positivity
  refine ⟨1 + varC θ k * limitMoment θ (k + 2), fun m => 3 * gE m + bE m + cE m + vE m +
    (agreeProb θ (k + 1))⁻¹ * (gE m + bE m), ?_, ?_, ?_⟩
  · have := varC_nonneg h1 k
    positivity
  · simpa using ((((tg.const_mul 3).add tb.tendsto).add tc.tendsto).add tv.tendsto).add
      ((tg.add tb.tendsto).const_mul (agreeProb θ (k + 1))⁻¹)
  have sWq : Small fun m => (W m : ℝ) ^ 2 * qq θ ^ m :=
    ((Sub.natPow (k + 4)).pow 2).mul_small (Small.geom (qq_pos h0) (qq_lt_one h1)) |>.congr
      fun m => by simp only [hW]; push_cast; rfl
  filter_upwards [hG, eventually_ge_atTop 1, sη.tendsto.eventually_le_const one_pos,
    sWq.tendsto.eventually_le_const one_pos] with m hGm hm1 hηm hWm n hn
  have hWm1 : 1 ≤ W m := Nat.one_le_pow _ _ hm1
  have hRT : 2 * R * m ≤ T m := Nat.mul_le_mul_right m (by omega)
  have key := fun H : Table m => every_table (k := k) (T := T m) (W := W m) h0 h1 H hn
    (ldk_le hw hn) (hXη m) (hD0 m) (hU0 m) (delE_nonneg (θ := θ) (k := k) (T := T m) (R := R)
      (e₁ := e₁) (hU0 m) (hD0 m) H) hηm hWm1 hWm (P := P m H) (Q := Q m H)
    (fun hF t ht x y => hF.1 t (hRT.trans ht) x y) (fun hF t y => hF.2 t y)
    fun hF hH => ⟨fun t ht x y => hGm H hH t ht x y,
      delE_spec h0 h1 (hD0 m) (hDU m) (hF.mono (by linarith) hee₁) hF.2⟩
  have hretle := tm_retS_le h0 h1 m (T m)
  have hret0 : 0 ≤ tableMean fun H : Table m => retS θ H (T m) :=
    tm_nonneg fun H => retS_nonneg h0 h1 H _
  have errle : ∀ j, errB θ m (T m) j (U m) (η m) (tableMean fun H : Table m => retS θ H (T m)) ≤
      errB θ m (T m) j (U m) (η m) (r m) := fun j => by
    have := hU0 m
    have := hη0 m
    unfold errB
    gcongr
  have gle : (tableMean fun H : Table m => goodE θ k m (T m) (W m) (X m) (U m) (D m) (η m) (Lb m)
      (delE θ k (T m) R e₁ (U m) (D m) H) (retS θ H (T m))) ≤ gE m := by
    rw [tm_goodE]
    simp only [hgE]
    unfold goodE
    have := errle k
    linarith
  have i1 := hgE0 m
  have i2 := hbE0 m
  have i3 := hcE0 m
  have i4 := hvE0 m
  have hb0 := agreeProb_pos h0 h1 (k + 1)
  have i5 : 0 ≤ (agreeProb θ (k + 1))⁻¹ * (gE m + bE m) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have a : |(tableMean fun H : Table m => EW θ H (unif m) n (YY m (k + 1) n)) -
        bet θ k * limitMoment θ (k + 2) * ldk k m n| ≤ gE m + bE m := by
      have hh := fun H => abs_le.1 (key H).1
      have u := tm_mono fun H => (hh H).2
      have l := tm_mono fun H => (hh H).1
      rw [tm_sub, tm_const, tm_add] at u
      rw [tm_sub, tm_const] at l
      have e : (tableMean fun H : Table m => -(goodE θ k m (T m) (W m) (X m) (U m) (D m) (η m) (Lb m)
          (delE θ k (T m) R e₁ (U m) (D m) H) (retS θ H (T m)) +
          badE θ k m (X m) (U m) (Lb m) (P m H) (Q m H))) = -1 * ((tableMean fun H : Table m =>
          goodE θ k m (T m) (W m) (X m) (U m) (D m) (η m) (Lb m)
          (delE θ k (T m) R e₁ (U m) (D m) H) (retS θ H (T m))) + bE m) := by
        rw [← tm_add, ← tm_mul_left]
        exact tm_congr fun H => by ring
      rw [e] at l
      rw [abs_le]
      constructor <;> linarith
    linarith
  · have u := tm_mono fun H => (key H).2.1
    rw [tm_add, tm_add, tm_const, tm_errB, tm_mul_right] at u
    have := errle (k + 1)
    have : (tableMean fun H : Table m => EW θ H (unif m) n (CC m (k + 1) n)) ≤ cE m := by
      simp only [hcE]; linarith
    linarith
  · have u := tm_mono fun H => (key H).2.2
    rw [tm_add, tm_add, tm_add, tm_add, tm_mul_left, tm_const, tm_const, tm_mul_left, tm_mul_left]
      at u
    simp only [hvE] at i4 ⊢
    linarith
  · have key' := fun H : Table m => every_table_CC (k := k) (T := T m) (W := W m) h0 h1 H hn
      (ldk_le hw hn) (hXη m) hWm1 (hD0 m) (hU0 m) (delE_nonneg (θ := θ) (k := k) (T := T m) (R := R)
        (e₁ := e₁) (hU0 m) (hD0 m) H) (P := P m H) (Q := Q m H)
      (fun hF t ht x y => hF.1 t (hRT.trans ht) x y) (fun hF t y => hF.2 t y)
      fun hF hH => ⟨fun t ht x y => hGm H hH t ht x y,
        delE_spec h0 h1 (hD0 m) (hDU m) (hF.mono (by linarith) hee₁) hF.2⟩
    have u := tm_mono key'
    rw [tm_mul_left, tm_add] at u
    have a : |(tableMean fun H : Table m => EW θ H (unif m) n (CC m k n)) -
        limitMoment θ (k + 2) / ((k + 2).factorial : ℝ) * ldk k m n| ≤
        tableMean fun H : Table m => |EW θ H (unif m) n (CC m k n) -
          limitMoment θ (k + 2) / ((k + 2).factorial : ℝ) * ldk k m n| := by
      set v := limitMoment θ (k + 2) / ((k + 2).factorial : ℝ) * ldk k m n
      rw [← tm_const (m := m) v, ← tm_sub, abs_le, ← neg_one_mul, ← tm_mul_left]
      simp only [tm_const]
      exact ⟨tm_mono fun H => by rw [neg_one_mul]; exact neg_abs_le _, tm_mono fun H => le_abs_self _⟩
    have b := (mul_le_mul_of_nonneg_left a hb0.le).trans (u.trans (add_le_add_left gle _))
    have c := mul_le_mul_of_nonneg_left b (inv_pos.2 hb0).le
    rw [inv_mul_cancel_left₀ hb0.ne'] at c
    have : (agreeProb θ (k + 1))⁻¹ * (gE m + tableMean fun H : Table m =>
        badE θ k m (X m) (U m) (Lb m) (P m H) (Q m H)) =
        (agreeProb θ (k + 1))⁻¹ * (gE m + bE m) := rfl
    linarith

end DetectionPrecedesProfit
