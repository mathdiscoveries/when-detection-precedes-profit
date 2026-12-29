/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.Windows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The variance of the count in separated windows

For a table whose windows are nearly independent, the mean of the count `YP` is at least the mean `eH`
that it would have for independent windows, up to a small error. Pairs of tuples that share no window
contribute at most `eH ^ 2`, up to a small error, to the second moment. The pairs that share windows
are collected in `shB`, by the number of shared windows, and `Overlap` bounds them.
-/

@[expose] public section

namespace DetectionPrecedesProfit

variable {m : ℕ} {θ : ℝ}

theorem sq_sum₃ {ι₁ ι₂ ι₃ : Type*} (A : Finset ι₁) (B : Finset ι₂) (C : Finset ι₃)
    (f : ι₁ → ι₂ → ι₃ → ℝ) : (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, f a b c) ^ 2 =
      ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ a' ∈ A, ∑ b' ∈ B, ∑ c' ∈ C, f a b c * f a' b' c' := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Finset.mul_sum]

/-! ## One window -/

theorem gM_nonneg (W : ℕ) (e : Sign) (y : Word m) (s : Str) : 0 ≤ gM W e y s := Nat.cast_nonneg _

theorem gT_nonneg (W : ℕ) (y : Word m) (s : Str) : 0 ≤ gT W y s := Nat.cast_nonneg _

theorem gT_le (W : ℕ) (y : Word m) (s : Str) : gT W y s ≤ W := by
  have h : cnt (fun i => win m s i = y) W ≤ W := cnt_le _ _
  exact Nat.cast_le.2 h

theorem gM_le_gT (W : ℕ) (e : Sign) (y : Word m) (s : Str) : gM W e y s ≤ gT W y s := by
  rw [gM, gT, cnt_eq_sum, cnt_eq_sum]
  exact Finset.sum_le_sum fun t _ => ind_mono fun h => h.1

theorem loc_gT (W : ℕ) (y : Word m) : Loc (m + W) (gT W y) :=
  (loc_cnt (a := fun s i => win m s i = y) fun i hi =>
    (loc_win (by omega)).comp (· = y)).comp fun c : ℕ => (c : ℝ)

theorem loc_gM (W : ℕ) (e : Sign) (y : Word m) : Loc (m + W) (gM W e y) :=
  (loc_cnt (a := fun s i => Mk (· = e) y s i) fun i hi =>
    loc_mk _ y (by omega)).comp fun c : ℕ => (c : ℝ)

theorem sum_gT (W : ℕ) (s : Str) : ∑ y : Word m, gT W y s = W := by
  simp only [gT, cnt_eq_sum]
  rw [Finset.sum_comm]
  have : ∀ t, ∑ y : Word m, ind (win m s t = y) = 1 := fun t => by
    have := sum_word_ind (win m s t) fun _ => (1 : ℝ)
    simpa only [mul_one] using this
  simp [this]

theorem vecMul_wordLaw (H : Table m) (T j : ℕ) :
    Matrix.vecMul (wordLaw θ H T) (chain θ H ^ j) = wordLaw θ H (T + j) := by
  rw [wordLaw, Matrix.vecMul_vecMul, ← pow_add]; rfl

/-- The mean number of visits to `y` in a window that starts with the law at time `T`. -/
noncomputable def gam (θ : ℝ) (H : Table m) (T W : ℕ) (y : Word m) : ℝ :=
  ∑ j ∈ Finset.range W, wordLaw θ H (T + j) y

theorem EW_gT (H : Table m) (T W : ℕ) (y : Word m) :
    EW θ H (wordLaw θ H T) W (gT W y) = gam θ H T W y := by
  have h : ∀ s, gT W y s = ∑ t ∈ Finset.range W, ind (win m s t = y) := fun s => cnt_eq_sum _ _
  rw [EW_congr H _ h, EW_sum, gam]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht := Finset.mem_range.1 ht
  rw [EW_loc H _ ht.le ((loc_win (by omega)).comp (· = y)).ind, EW_ind_win, vecMul_wordLaw]

theorem EW_mk (H : Table m) (a : Word m → ℝ) (t : ℕ) (e : Sign) (y : Word m) :
    EW θ H a (t + 1) (fun s => ind (Mk (· = e) y s t)) =
      pr θ (H y * e) * Matrix.vecMul a (chain θ H ^ t) y := by
  rw [EW_succ, ← EW_ind_win, ← EW_mul_left]
  refine EW_congr H a fun s => ?_
  simp only [Mk, win_update (Nat.le_of_eq (Nat.add_comm t m)), Function.update_self]
  by_cases hy : win m s t = y
  · simp only [hy, true_and, ind_true, mul_one]
    rw [← sum_ind_eq (H y) e]
    exact Finset.sum_congr rfl fun z _ => mul_comm _ _
  · rw [ind_false hy, mul_zero]
    exact Finset.sum_eq_zero fun z _ => by rw [ind_false fun h => hy h.1, mul_zero]

theorem EW_gM (H : Table m) (T W : ℕ) (e : Sign) (y : Word m) :
    EW θ H (wordLaw θ H T) W (gM W e y) = pr θ (H y * e) * gam θ H T W y := by
  have h : ∀ s, gM W e y s = ∑ t ∈ Finset.range W, ind (Mk (· = e) y s t) := fun s => cnt_eq_sum _ _
  rw [EW_congr H _ h, EW_sum, gam, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht := Finset.mem_range.1 ht
  rw [EW_loc H _ (n := t + 1) ht (loc_mk _ y (by omega)).ind, EW_mk, vecMul_wordLaw]

/-- The mean product of the visits to `y` and `z` in one window. -/
noncomputable def cov (θ : ℝ) (H : Table m) (T W : ℕ) (y z : Word m) : ℝ :=
  EW θ H (wordLaw θ H T) W fun s => gT W y s * gT W z s

section fixed

variable (h0 : 0 < θ) (h1 : θ < 1) (H : Table m) (T W : ℕ)
include h0 h1

theorem gam_nonneg (y : Word m) : 0 ≤ gam θ H T W y :=
  Finset.sum_nonneg fun _ _ => (wordLaw_mem h0 h1 H _ y).1

theorem cov_nonneg (y z : Word m) : 0 ≤ cov θ H T W y z :=
  EW_nonneg H _ h0 h1 (fun y => (wordLaw_mem h0 h1 H T y).1) fun _ =>
    mul_nonneg (gT_nonneg _ _ _) (gT_nonneg _ _ _)

theorem cov_le (y z : Word m) : cov θ H T W y z ≤ W * gam θ H T W y := by
  rw [← EW_gT, ← EW_mul_left]
  refine EW_mono H _ h0 h1 (fun y => (wordLaw_mem h0 h1 H T y).1) fun s => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (gT_le W z s) (gT_nonneg W y s)

omit h0 h1 in
theorem sum_cov : ∑ y, ∑ z, cov θ H T W y z = (W : ℝ) ^ 2 := by
  simp only [cov, ← EW_sum, ← Finset.mul_sum, sum_gT, ← Finset.sum_mul]
  have := EW_mul_left (θ := θ) H (wordLaw θ H T) W ((W : ℝ) * W) fun _ => 1
  simp only [mul_one, EW_one, wordLaw_sum] at this
  rw [this, sq]

/-! ## The product functions -/

omit h0 h1 in
theorem FF_nonneg (e : Sign) (y : Word m) (l : Σ _ : ℕ, Finset ℕ) (j : ℕ) (s : Str) :
    0 ≤ FF W e y l j s := by
  rw [FF]
  split_ifs
  · exact gT_nonneg _ _ _
  · exact gM_nonneg _ _ _ _
  · exact zero_le_one

omit h0 h1 in
/-- The functions of an index are bounded by the visits in its windows. -/
theorem FF_le (e : Sign) (y : Word m) (l : Σ _ : ℕ, Finset ℕ) (j : ℕ) (s : Str) :
    FF W e y l j s ≤ if j ∈ supp l then gT W y s else 1 := by
  rw [FF, supp]
  simp only [Finset.mem_insert]
  by_cases h : j = l.1
  · simp only [h, ite_true, true_or]; exact le_rfl
  by_cases h' : j ∈ l.2
  · simp only [h, h', ite_true, ite_false, false_or]; exact gM_le_gT _ _ _ _
  · simp only [h, h', ite_false, false_or]; exact le_rfl

omit h0 h1 in
theorem loc_FF (e : Sign) (y : Word m) (l : Σ _ : ℕ, Finset ℕ) (j : ℕ) :
    Loc (m + W) (FF W e y l j) := by
  rw [FF]
  split_ifs
  · exact loc_gT W y
  · exact loc_gM W e y
  · exact Loc.const _ _

omit h0 h1 in
theorem prod_ite_card {K : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range K) (b : ℝ) :
    ∏ j ∈ Finset.range K, (if j ∈ S then b else 1) = b ^ S.card := by
  rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 hS, Finset.prod_const]

/-- The mean of the product for one index, if the windows were independent. -/
noncomputable def eP (θ : ℝ) (H : Table m) (T W K : ℕ) (e : Sign) (y : Word m)
    (l : Σ _ : ℕ, Finset ℕ) : ℝ :=
  ∏ j ∈ Finset.range K, EW θ H (wordLaw θ H T) W (FF W e y l j)

/-- The mean of `YP`, if the windows were independent. -/
noncomputable def eH (θ : ℝ) (H : Table m) (T W K k : ℕ) : ℝ :=
  ∑ y : Word m, ∑ e : Sign, ∑ l ∈ Lam K k, eP θ H T W K e y l

omit h0 h1 in
theorem EW_wordLaw_one : (EW θ H (wordLaw θ H T) W fun _ => 1) = 1 := by
  rw [EW_one, wordLaw_sum]

omit h0 h1 in
theorem eP_eq {K k : ℕ} {l : Σ _ : ℕ, Finset ℕ} (h : l ∈ Lam K k) (e : Sign) (y : Word m) :
    eP θ H T W K e y l = pr θ (H y * e) ^ k * gam θ H T W y ^ (k + 1) := by
  rw [eP, prod_FF h e y (fun _ f => EW θ H (wordLaw θ H T) W f) fun _ => EW_wordLaw_one H T W]
  simp only [EW_gT, EW_gM, Finset.prod_const, (mem_Lam h).2.1]
  ring

omit h0 h1 in
/-- **The main term.** -/
theorem eH_eq (K k : ℕ) :
    eH θ H T W K k = agreeProb θ k * ((K.choose (k + 1) : ℝ) * ∑ y, gam θ H T W y ^ (k + 1)) := by
  have h : ∀ y : Word m, ∑ e : Sign, ∑ l ∈ Lam K k, eP θ H T W K e y l =
      agreeProb θ k * ((K.choose (k + 1) : ℝ) * gam θ H T W y ^ (k + 1)) := by
    intro y
    have : ∀ e : Sign, ∑ l ∈ Lam K k, eP θ H T W K e y l =
        (K.choose (k + 1) : ℝ) * (pr θ (H y * e) ^ k * gam θ H T W y ^ (k + 1)) := fun e => by
      rw [Finset.sum_congr rfl fun l hl => eP_eq H T W hl e y, Finset.sum_const, nsmul_eq_mul,
        card_Lam]
    simp only [this, sum_signs]
    rw [← pr_pow_add θ (H y) k]; ring
  rw [eH, Finset.sum_congr rfl fun y _ => h y, ← Finset.mul_sum, ← Finset.mul_sum]

theorem eP_nonneg (K : ℕ) (e : Sign) (y : Word m) (l : Σ _ : ℕ, Finset ℕ) :
    0 ≤ eP θ H T W K e y l :=
  Finset.prod_nonneg fun j _ => EW_nonneg H _ h0 h1 (fun y => (wordLaw_mem h0 h1 H T y).1)
    fun s => FF_nonneg W e y l j s

theorem eH_nonneg (K k : ℕ) : 0 ≤ eH θ H T W K k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    eP_nonneg h0 h1 H T W _ _ _ _

variable {D : ℝ} (hD0 : 0 ≤ D)
  (hD : ∀ x y, |(chain θ H ^ T) x y - wordLaw θ H T y| ≤ D) {n K : ℕ} (hn : K * (T + W) ≤ n)
include hD0 hD hn

/-- The lower bound for the mean of `YP`: `eH` minus the error of `windows_prod` for the windows. -/
theorem EW_YP_ge (hW : 1 ≤ W) (k : ℕ) :
    eH θ H T W K k - 2 ^ m * 2 * (K.choose (k + 1) : ℝ) * (K * (2 ^ m * D) * (W : ℝ) ^ (k + 1)) ≤
      EW θ H (unif m) n (YP m T W K k) := by
  have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have key : ∀ (y : Word m) (e : Sign), ∀ l ∈ Lam K k,
      eP θ H T W K e y l - K * (2 ^ m * D) * (W : ℝ) ^ (k + 1) ≤
        EW θ H (unif m) n fun s => ∏ j ∈ Finset.range K, FF W e y l j (dr T W j s) := by
    intro y e l hl
    have h := windows_prod h0 h1 H T W hD0 hD (FF W e y l) (fun j => if j ∈ supp l then (W : ℝ) else 1)
      (loc_FF W e y l) (FF_nonneg W e y l) (fun j s => (FF_le W e y l j s).trans (by
        split_ifs; exacts [gT_le W y s, le_rfl])) K
    rw [prod_ite_card (supp_subset hl), card_supp hl] at h
    rw [EW_loc H _ hn]
    · have := (abs_le.1 h).1
      rw [eP]; linarith
    · refine Loc.prod _ fun j hj => (((loc_FF W e y l j).drop _).mono ?_)
      have := Nat.mul_le_mul_right (T + W) (Finset.mem_range.1 hj : j + 1 ≤ K)
      rw [Nat.succ_mul] at this
      omega
  have e1 : EW θ H (unif m) n (YP m T W K k) = ∑ y : Word m, ∑ e : Sign, ∑ l ∈ Lam K k,
      EW θ H (unif m) n fun s => ∏ j ∈ Finset.range K, FF W e y l j (dr T W j s) := by
    unfold YP
    simp only [EW_sum]
  rw [e1, eH]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun e _ =>
    Finset.sum_le_sum fun l hl => key y e l hl)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_strings, nsmul_eq_mul,
    card_Lam, show Fintype.card Sign = 2 by decide]
  push_cast
  ring

omit hD0 hD hn in
/-- The mean of the product of two functions of one window. -/
theorem EW_FF_mul_le (e e' : Sign) (y z : Word m) (l l' : Σ _ : ℕ, Finset ℕ) (j : ℕ) :
    (EW θ H (wordLaw θ H T) W fun s => FF W e y l j s * FF W e' z l' j s) ≤
      (if j ∈ supp l ∩ supp l' then cov θ H T W y z else 1) *
        (if j ∈ supp l \ supp l' then gam θ H T W y else 1) *
        (if j ∈ supp l' \ supp l then gam θ H T W z else 1) := by
  have hν := fun y => (wordLaw_mem h0 h1 H T y).1
  have h : (EW θ H (wordLaw θ H T) W fun s => FF W e y l j s * FF W e' z l' j s) ≤
      EW θ H (wordLaw θ H T) W fun s => (if j ∈ supp l then gT W y s else 1) *
        (if j ∈ supp l' then gT W z s else 1) :=
    EW_mono H _ h0 h1 hν fun s => mul_le_mul (FF_le W e y l j s) (FF_le W e' z l' j s)
      (FF_nonneg W _ _ _ _ _) (by split_ifs; exacts [gT_nonneg _ _ _, zero_le_one])
  refine h.trans (le_of_eq ?_)
  simp only [Finset.mem_inter, Finset.mem_sdiff]
  by_cases a : j ∈ supp l <;> by_cases b : j ∈ supp l' <;>
    simp only [a, b, ite_true, ite_false, and_self, and_true, and_false,
      not_true, not_false_iff, one_mul, mul_one, EW_wordLaw_one]
  · rfl
  · exact EW_gT H T W y
  · exact EW_gT H T W z

/-- The bound for the pairs that share windows: `a` of them, out of `k + 1`. -/
noncomputable def shB (θ : ℝ) (H : Table m) (T W k : ℕ) (y z : Word m) (a : ℕ) : ℝ :=
  cov θ H T W y z ^ a * gam θ H T W y ^ (k + 1 - a) * gam θ H T W z ^ (k + 1 - a)

omit hD0 hD hn in
theorem shB_nonneg (k : ℕ) (y z : Word m) (a : ℕ) : 0 ≤ shB θ H T W k y z a := by
  have := cov_nonneg h0 h1 H T W y z
  have := gam_nonneg h0 h1 H T W y
  have := gam_nonneg h0 h1 H T W z
  unfold shB; positivity

omit hD0 hD hn in
theorem prod_pair_le {k : ℕ} {l l' : Σ _ : ℕ, Finset ℕ} (hl : l ∈ Lam K k) (hl' : l' ∈ Lam K k)
    (e e' : Sign) (y z : Word m) :
    (∏ j ∈ Finset.range K, EW θ H (wordLaw θ H T) W fun s => FF W e y l j s * FF W e' z l' j s) ≤
      eP θ H T W K e y l * eP θ H T W K e' z l' +
        ind (¬Disjoint (supp l) (supp l')) * shB θ H T W k y z (supp l ∩ supp l').card := by
  have hν := fun y => (wordLaw_mem h0 h1 H T y).1
  by_cases hd : Disjoint (supp l) (supp l')
  · rw [ind_false (not_not.2 hd), zero_mul, add_zero, eP, eP, ← Finset.prod_mul_distrib]
    refine le_of_eq (Finset.prod_congr rfl fun j _ => ?_)
    by_cases a : j ∈ supp l
    · have b := Finset.disjoint_left.1 hd a
      have : FF W e' z l' j = fun _ => 1 := by
        rw [supp, Finset.mem_insert, not_or] at b
        rw [FF, ite_eq_right b.1, ite_eq_right b.2]
      simp only [this, mul_one, EW_wordLaw_one]
    · have : FF W e y l j = fun _ => 1 := by
        rw [supp, Finset.mem_insert, not_or] at a
        rw [FF, ite_eq_right a.1, ite_eq_right a.2]
      simp only [this, one_mul, EW_wordLaw_one]
  · rw [ind_true hd, one_mul]
    refine le_add_of_nonneg_of_le (mul_nonneg (eP_nonneg h0 h1 H T W _ _ _ _)
      (eP_nonneg h0 h1 H T W _ _ _ _)) ?_
    refine (Finset.prod_le_prod₀ (fun j _ => EW_nonneg H _ h0 h1 hν fun s =>
      mul_nonneg (FF_nonneg W _ _ _ _ _) (FF_nonneg W _ _ _ _ _)) fun j _ =>
        EW_FF_mul_le h0 h1 H T W e e' y z l l' j).trans (le_of_eq ?_)
    have s1 := supp_subset hl
    have s2 := supp_subset hl'
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      prod_ite_card (Finset.inter_subset_left.trans s1),
      prod_ite_card (Finset.sdiff_subset.trans s1), prod_ite_card (Finset.sdiff_subset.trans s2),
      shB]
    have c1 := Finset.card_sdiff_add_card_inter (supp l) (supp l')
    have c2 := Finset.card_sdiff_add_card_inter (supp l') (supp l)
    rw [card_supp hl] at c1
    rw [card_supp hl', Finset.inter_comm] at c2
    rw [show (supp l \ supp l').card = k + 1 - (supp l ∩ supp l').card by omega,
      show (supp l' \ supp l).card = k + 1 - (supp l ∩ supp l').card by omega]

omit h0 h1 hD0 hD hn in
/-- Count the second index by the windows that it shares with the first. -/
theorem sum_shared_le {k : ℕ} {l : Σ _ : ℕ, Finset ℕ} (hl : l ∈ Lam K k) {q : ℕ → ℝ}
    (hq : ∀ a, 0 ≤ q a) :
    ∑ l' ∈ Lam K k, ind (¬Disjoint (supp l) (supp l')) * q (supp l ∩ supp l').card ≤
      ∑ a ∈ Finset.Ico 1 (k + 2), ((k + 1).choose a : ℝ) * ((K : ℝ) ^ (k + 1 - a) * q a) := by
  classical
  set S := supp l with hS
  set tgt : Finset (Σ _ : Finset ℕ, Finset ℕ) := S.powerset.sigma fun A =>
    Finset.powersetCard (k + 1 - A.card) (Finset.range K) with htgt
  let φ : (Σ _ : ℕ, Finset ℕ) → (Σ _ : Finset ℕ, Finset ℕ) := fun l' => ⟨S ∩ supp l', supp l' \ S⟩
  have hinj : Set.InjOn φ (Lam K k : Set (Σ _ : ℕ, Finset ℕ)) := by
    intro a ha b hb hab
    refine supp_inj (Finset.mem_coe.1 ha) (Finset.mem_coe.1 hb) ?_
    have h1 : S ∩ supp a = S ∩ supp b := congrArg Sigma.fst hab
    have h2 : supp a \ S = supp b \ S := by
      have := (Sigma.mk.inj hab).2
      exact eq_of_heq this
    rw [← Finset.sdiff_union_inter (supp a) S, ← Finset.sdiff_union_inter (supp b) S, h2,
      Finset.inter_comm, h1, Finset.inter_comm]
  have hmaps : ∀ l' ∈ Lam K k, φ l' ∈ tgt := by
    intro l' hl'
    refine Finset.mem_sigma.2 ⟨Finset.mem_powerset.2 Finset.inter_subset_left,
      Finset.mem_powersetCard.2 ⟨Finset.sdiff_subset.trans (supp_subset hl'), ?_⟩⟩
    have c2 := Finset.card_sdiff_add_card_inter (supp l') S
    rw [card_supp hl', Finset.inter_comm] at c2
    simp only [φ]
    omega
  let g : (Σ _ : Finset ℕ, Finset ℕ) → ℝ := fun P => ind (1 ≤ P.1.card) * q P.1.card
  have hg : ∀ P, 0 ≤ g P := fun P => mul_nonneg (ind_nonneg _) (hq _)
  calc _ = ∑ l' ∈ Lam K k, g (φ l') := by
        refine Finset.sum_congr rfl fun l' _ => ?_
        simp only [g, φ]
        congr 1
        refine congrArg ind (propext ?_)
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
        omega
    _ = ∑ P ∈ (Lam K k).image φ, g P := (Finset.sum_image fun a ha b hb h =>
        hinj (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) h).symm
    _ ≤ ∑ P ∈ tgt, g P := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.2 hmaps) fun P _ _ => hg P
    _ ≤ ∑ A ∈ S.powerset, (K : ℝ) ^ (k + 1 - A.card) * (ind (1 ≤ A.card) * q A.card) := by
        rw [htgt, Finset.sum_sigma]
        refine Finset.sum_le_sum fun A _ => ?_
        simp only [g, Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (choose_cast_le_pow le_rfl)
          (mul_nonneg (ind_nonneg _) (hq _))
    _ = ∑ a ∈ Finset.range (k + 2), ((k + 1).choose a : ℝ) *
          ((K : ℝ) ^ (k + 1 - a) * (ind (1 ≤ a) * q a)) := by
        rw [Finset.sum_powerset_apply_card fun a => (K : ℝ) ^ (k + 1 - a) * (ind (1 ≤ a) * q a),
          hS, card_supp hl]
        simp only [nsmul_eq_mul]
    _ = _ := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), ind_false (by omega)]
        simp only [zero_mul, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [ind_true (Finset.mem_Ico.1 ha).1, one_mul]

/-- **The second moment of `YP`.** -/
theorem EW_YP_sq_le (hW : 1 ≤ W) (k : ℕ) :
    (EW θ H (unif m) n fun s => YP m T W K k s ^ 2) ≤ eH θ H T W K k ^ 2 +
      4 * ((K : ℝ) ^ (k + 1) * ∑ a ∈ Finset.Ico 1 (k + 2), ((k + 1).choose a : ℝ) *
        ((K : ℝ) ^ (k + 1 - a) * ∑ y, ∑ z, shB θ H T W k y z a)) +
      (2 ^ m * 2 * (K.choose (k + 1) : ℝ)) ^ 2 * (K * (2 ^ m * D) * (W : ℝ) ^ (2 * (k + 1))) := by
  have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW
  set err := K * (2 ^ m * D) * (W : ℝ) ^ (2 * (k + 1)) with herr
  have key : ∀ (y : Word m) (e : Sign), ∀ l ∈ Lam K k, ∀ (z : Word m) (e' : Sign), ∀ l' ∈ Lam K k,
      (EW θ H (unif m) n fun s => (∏ j ∈ Finset.range K, FF W e y l j (dr T W j s)) *
        ∏ j ∈ Finset.range K, FF W e' z l' j (dr T W j s)) ≤
      eP θ H T W K e y l * eP θ H T W K e' z l' +
        ind (¬Disjoint (supp l) (supp l')) * shB θ H T W k y z (supp l ∩ supp l').card + err := by
    intro y e l hl z e' l' hl'
    have h := windows_prod h0 h1 H T W hD0 hD (fun j s => FF W e y l j s * FF W e' z l' j s)
      (fun j => (if j ∈ supp l then (W : ℝ) else 1) * if j ∈ supp l' then (W : ℝ) else 1)
      (fun j => (loc_FF W e y l j).mul (loc_FF W e' z l' j))
      (fun j s => mul_nonneg (FF_nonneg W e y l j s) (FF_nonneg W e' z l' j s))
      (fun j s => mul_le_mul
        ((FF_le W e y l j s).trans (by split_ifs; exacts [gT_le W y s, le_rfl]))
        ((FF_le W e' z l' j s).trans (by split_ifs; exacts [gT_le W z s, le_rfl]))
        (FF_nonneg W e' z l' j s) (by split_ifs <;> positivity)) K
    rw [Finset.prod_mul_distrib, prod_ite_card (supp_subset hl), prod_ite_card (supp_subset hl'),
      card_supp hl, card_supp hl', ← pow_add, ← two_mul] at h
    simp only [← Finset.prod_mul_distrib]
    rw [EW_loc H _ hn]
    · have := (abs_le.1 h).2
      have := prod_pair_le h0 h1 H T W hl hl' e e' y z
      linarith
    · refine Loc.prod _ fun j hj => ((((loc_FF W e y l j).mul (loc_FF W e' z l' j)).drop _).mono ?_)
      have := Nat.mul_le_mul_right (T + W) (Finset.mem_range.1 hj : j + 1 ≤ K)
      rw [Nat.succ_mul] at this
      omega
  have e1 : (EW θ H (unif m) n fun s => YP m T W K k s ^ 2) =
      ∑ y : Word m, ∑ e : Sign, ∑ l ∈ Lam K k, ∑ z : Word m, ∑ e' : Sign, ∑ l' ∈ Lam K k,
        EW θ H (unif m) n fun s => (∏ j ∈ Finset.range K, FF W e y l j (dr T W j s)) *
          ∏ j ∈ Finset.range K, FF W e' z l' j (dr T W j s) := by
    simp only [← EW_sum]
    refine EW_congr H _ fun s => ?_
    simp only [YP, sq_sum₃]
  rw [e1]
  refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun l hl =>
    Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun e' _ => Finset.sum_le_sum fun l' hl' =>
      key y e l hl z e' l' hl').trans ?_
  simp only [Finset.sum_add_distrib]
  refine add_le_add (add_le_add (le_of_eq ?_) ?_) (le_of_eq ?_)
  · rw [eH, sq_sum₃]
  · calc _ ≤ ∑ y : Word m, ∑ _e : Sign, ∑ _l ∈ Lam K k, ∑ z : Word m, ∑ _e' : Sign,
          ∑ a ∈ Finset.Ico 1 (k + 2), ((k + 1).choose a : ℝ) *
            ((K : ℝ) ^ (k + 1 - a) * shB θ H T W k y z a) :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun l hl =>
            Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun e' _ =>
              sum_shared_le hl (shB_nonneg h0 h1 H T W k y z)
      _ = 4 * ((K.choose (k + 1) : ℝ) * ∑ a ∈ Finset.Ico 1 (k + 2), ((k + 1).choose a : ℝ) *
            ((K : ℝ) ^ (k + 1 - a) * ∑ y, ∑ z, shB θ H T W k y z a)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_Lam,
            show Fintype.card Sign = 2 by decide, ← Finset.mul_sum]
          have : ∑ y : Word m, ∑ z : Word m, ∑ a ∈ Finset.Ico 1 (k + 2), ((k + 1).choose a : ℝ) *
              ((K : ℝ) ^ (k + 1 - a) * shB θ H T W k y z a) =
              ∑ a ∈ Finset.Ico 1 (k + 2), ((k + 1).choose a : ℝ) *
                ((K : ℝ) ^ (k + 1 - a) * ∑ y, ∑ z, shB θ H T W k y z a) := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_congr rfl fun y _ => Finset.sum_comm, Finset.sum_comm]
          rw [← this]
          push_cast
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (choose_cast_le_pow le_rfl) ?_)
            (by norm_num)
          exact Finset.sum_nonneg fun a _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
            (by positivity) (Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ =>
              shB_nonneg h0 h1 H T W k y z a))
  · simp only [Finset.sum_const, Finset.card_univ, card_strings, nsmul_eq_mul, card_Lam,
      show Fintype.card Sign = 2 by decide]
    push_cast
    ring

end fixed

end DetectionPrecedesProfit
