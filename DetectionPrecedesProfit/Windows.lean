/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DetectionPrecedesProfit.FirstMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separated time windows

The time is split into `K` blocks of `T + W` ticks. Each block has a gap of `T` ticks and then a
window of `W` ticks. For a table whose transition probabilities over `T` ticks are close to one law
`ν`, the windows are nearly independent, and each of them is nearly a walk of `W` ticks from `ν`.
For `1 ≤ k`, `YP` counts each increasing `(k + 1)`-tuple of times in distinct windows once if the
words agree and the first `k` ticks agree. At `k = 0` the sum over both signs gives
`YP m T W K 0 s = 2 * K * W` for `K` windows of width `W`.
-/

@[expose] public section

namespace DetectionPrecedesProfit

variable {m : ℕ} {θ : ℝ}

/-! ## Near independence -/

/-- The string that starts at window `i`. -/
def dr (T W i : ℕ) (s : Str) : Str := drop (i * (T + W) + T) s

theorem EW_start (H : Table m) (a : Word m → ℝ) (n : ℕ) (f : Str → ℝ) :
    EW θ H a n f = ∑ x, a x * EW θ H (single x) n f := by
  simp only [EW, ← SS_mul_left, ← SS_sum]
  refine SS_congr fun s => ?_
  simp only [single, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

theorem EW_le_const (h0 : 0 < θ) (h1 : θ < 1) (H : Table m) {a : Word m → ℝ} (ha : ∀ w, 0 ≤ a w)
    (ha1 : ∑ w, a w = 1) {n : ℕ} {f : Str → ℝ} {B : ℝ} (hf : ∀ s, f s ≤ B) : EW θ H a n f ≤ B := by
  have h := EW_mono H a h0 h1 ha (n := n) hf
  have e : (EW θ H a n fun _ => B) = B := by
    have := EW_mul_left (θ := θ) H a n B fun _ => 1
    rw [EW_one, ha1, mul_one] at this
    simpa only [mul_one] using this
  rwa [e] at h

theorem EW_drop (H : Table m) (z : Word m) (T W : ℕ) {f : Str → ℝ} (hf : Loc (m + W) f) :
    (EW θ H (single z) (T + W) fun s => f (drop T s)) =
      ∑ x, (chain θ H ^ T) z x * EW θ H (single x) W f := by
  have h := EW_markov (θ := θ) H (single z) T W (f := fun _ => 1) (Loc.const _ _) hf
  simp only [one_mul] at h
  rw [h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [chain_pow_eq_EW]
  congr 1
  refine EW_congr H _ fun s => ?_
  split_ifs with hx
  · exact (ind_true hx).symm
  · exact (ind_false hx).symm

/-- **Near independence of the windows**, for a product of one nonnegative
bounded function of each window. -/
theorem windows_prod (h0 : 0 < θ) (h1 : θ < 1) (H : Table m) (T W : ℕ) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ x y, |(chain θ H ^ T) x y - wordLaw θ H T y| ≤ D) (f : ℕ → Str → ℝ) (B : ℕ → ℝ)
    (hf : ∀ i, Loc (m + W) (f i)) (hf0 : ∀ i s, 0 ≤ f i s) (hfB : ∀ i s, f i s ≤ B i) (K : ℕ) :
    |EW θ H (unif m) (K * (T + W)) (fun s => ∏ i ∈ Finset.range K, f i (dr T W i s)) -
      ∏ i ∈ Finset.range K, EW θ H (wordLaw θ H T) W (f i)| ≤
      K * (2 ^ m * D) * ∏ i ∈ Finset.range K, B i := by
  have hν0 := fun y => (wordLaw_mem h0 h1 H T y).1
  have hB0 : ∀ i, 0 ≤ B i := fun i => (hf0 i fun _ => 1).trans (hfB i _)
  induction K with
  | zero => simp [EW_one, sum_unif]
  | succ K ih =>
    set P : Str → ℝ := fun s => ∏ i ∈ Finset.range K, f i (dr T W i s) with hP
    set φ : Word m → ℝ := fun x => EW θ H (single x) W (f K) with hφ
    have hφ0 : ∀ x, 0 ≤ φ x := fun x => EW_nonneg H _ h0 h1 (single_nonneg x) (hf0 K)
    have hφB : ∀ x, φ x ≤ B K := fun x =>
      EW_le_const h0 h1 H (single_nonneg x) (sum_single x) (hfB K)
    have hPl : Loc (m + K * (T + W)) P := by
      refine Loc.prod _ fun i hi => ?_
      have hi := Finset.mem_range.1 hi
      refine ((hf i).drop _).mono ?_
      have : (i + 1) * (T + W) ≤ K * (T + W) := Nat.mul_le_mul_right _ hi
      rw [Nat.succ_mul] at this
      omega
    have hP0 : ∀ s, 0 ≤ P s := fun s => Finset.prod_nonneg fun i _ => hf0 i _
    have hPB : EW θ H (unif m) (K * (T + W)) P ≤ ∏ i ∈ Finset.range K, B i :=
      EW_le_const h0 h1 H unif_nonneg sum_unif fun s =>
        Finset.prod_le_prod₀ (fun i _ => hf0 i _) fun i _ => hfB i _
    have e1 : EW θ H (unif m) ((K + 1) * (T + W))
        (fun s => ∏ i ∈ Finset.range (K + 1), f i (dr T W i s)) =
        EW θ H (unif m) (K * (T + W)) fun s => P s *
          ∑ x, (chain θ H ^ T) (win m s (K * (T + W))) x * φ x := by
      have h := EW_markov (θ := θ) H (unif m) (K * (T + W)) (T + W) hPl
        (g := fun s => f K (drop T s)) (((hf K).drop T).mono (by omega))
      rw [Nat.succ_mul, ← EW_sum_win H (unif m) (K * (T + W)) (K * (T + W)) P
        fun z => ∑ x, (chain θ H ^ T) z x * φ x]
      simp only [EW_drop H _ T W (hf K)] at h
      rw [← h]
      refine EW_congr H _ fun s => ?_
      rw [Finset.prod_range_succ]
      refine congrArg (P s * f K ·) ?_
      funext i
      exact congrArg s (by omega)
    have e2 : EW θ H (wordLaw θ H T) W (f K) = ∑ x, wordLaw θ H T x * φ x := EW_start H _ W _
    have hdiff : ∀ z, |∑ x, (chain θ H ^ T) z x * φ x - ∑ x, wordLaw θ H T x * φ x| ≤
        2 ^ m * D * B K := by
      intro z
      rw [← Finset.sum_sub_distrib]
      calc _ ≤ ∑ x : Word m, |(chain θ H ^ T) z x * φ x - wordLaw θ H T x * φ x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x : Word m, D * B K := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [← sub_mul, abs_mul, abs_of_nonneg (hφ0 x)]
            exact mul_le_mul (hD z x) (hφB x) (hφ0 x) hD0
        _ = _ := by simp; ring
    set E := ∑ x, wordLaw θ H T x * φ x with hE
    have hE0 : 0 ≤ E := Finset.sum_nonneg fun x _ => mul_nonneg (hν0 x) (hφ0 x)
    have hEB : E ≤ B K := by
      rw [← e2]; exact EW_le_const h0 h1 H hν0 (wordLaw_sum θ H T) (hfB K)
    have hstep : |EW θ H (unif m) (K * (T + W)) (fun s => P s *
        ∑ x, (chain θ H ^ T) (win m s (K * (T + W))) x * φ x) -
        EW θ H (unif m) (K * (T + W)) P * E| ≤
        (∏ i ∈ Finset.range K, B i) * (2 ^ m * D * B K) := by
      have hc : 0 ≤ 2 ^ m * D * B K := by have := hB0 K; positivity
      rw [← EW_mul_right, abs_le]
      have up := EW_mono H (unif m) h0 h1 unif_nonneg (n := K * (T + W)) (f := fun s => P s *
        ∑ x, (chain θ H ^ T) (win m s (K * (T + W))) x * φ x) (g := fun s => P s * E +
          P s * (2 ^ m * D * B K)) fun s => by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (hdiff (win m s (K * (T + W))))).2])
          (hP0 s)
      have lo := EW_mono H (unif m) h0 h1 unif_nonneg (n := K * (T + W)) (g := fun s => P s *
        ∑ x, (chain θ H ^ T) (win m s (K * (T + W))) x * φ x) (f := fun s => P s * E -
          P s * (2 ^ m * D * B K)) fun s => by
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (hdiff (win m s (K * (T + W))))).1])
          (hP0 s)
      rw [EW_add, EW_mul_right H _ _ (2 ^ m * D * B K)] at up
      rw [EW_sub, EW_mul_right H _ _ (2 ^ m * D * B K)] at lo
      have := mul_le_mul_of_nonneg_right hPB hc
      constructor <;> linarith
    rw [e1, Finset.prod_range_succ, Finset.prod_range_succ, e2]
    set X := EW θ H (unif m) (K * (T + W)) fun s => P s *
      ∑ x, (chain θ H ^ T) (win m s (K * (T + W))) x * φ x with hX
    set Q := ∏ i ∈ Finset.range K, EW θ H (wordLaw θ H T) W (f i) with hQ
    set BB := ∏ i ∈ Finset.range K, B i with hBB
    have hBB0 : 0 ≤ BB := Finset.prod_nonneg fun i _ => hB0 i
    calc |X - Q * E| = |(X - EW θ H (unif m) (K * (T + W)) P * E) +
          (EW θ H (unif m) (K * (T + W)) P - Q) * E| := by congr 1; ring
      _ ≤ BB * (2 ^ m * D * B K) + K * (2 ^ m * D) * BB * B K := by
          refine (abs_add_le _ _).trans (add_le_add hstep ?_)
          rw [abs_mul, abs_of_nonneg hE0]
          exact mul_le_mul ih hEB hE0 (by positivity)
      _ = _ := by push_cast; ring

/-! ## Counting in windows -/

theorem cnt_eq_sum (a : ℕ → Prop) (n : ℕ) : (cnt a n : ℝ) = ∑ t ∈ Finset.range n, ind (a t) := by
  classical
  induction n with
  | zero => simp [cnt_zero]
  | succ n ih =>
    rw [cnt_succ, Finset.sum_range_succ, ← ih]
    split_ifs with h
    · rw [ind_true h]; push_cast; rfl
    · rw [ind_false h]; push_cast; rfl

theorem cnt_add (a : ℕ → Prop) (x y : ℕ) : cnt a (x + y) = cnt a x + cnt (fun i => a (x + i)) y := by
  classical
  induction y with
  | zero => rfl
  | succ y ih => rw [← add_assoc, cnt_succ, ih, cnt_succ, add_assoc]

/-- The number of times in the first `W` ticks with word `y` and tick `e`. -/
noncomputable def gM (W : ℕ) (e : Sign) (y : Word m) (s : Str) : ℝ := (cnt (Mk (· = e) y s) W : ℝ)

/-- The number of times in the first `W` ticks with word `y`. -/
noncomputable def gT (W : ℕ) (y : Word m) (s : Str) : ℝ := (cnt (fun i => win m s i = y) W : ℝ)

/-- The index set: the last window `i`, and the set of the `k` earlier windows. -/
def Lam (K k : ℕ) : Finset (Σ _ : ℕ, Finset ℕ) :=
  (Finset.range K).sigma fun i => Finset.powersetCard k (Finset.range i)

/-- All windows of an index. -/
def supp (l : Σ _ : ℕ, Finset ℕ) : Finset ℕ := insert l.1 l.2

/-- The function of window `j` in the product for the index `l`. -/
noncomputable def FF (W : ℕ) (e : Sign) (y : Word m) (l : Σ _ : ℕ, Finset ℕ) (j : ℕ) : Str → ℝ :=
  if j = l.1 then gT W y else if j ∈ l.2 then gM W e y else fun _ => 1

/-- Count increasing `(k + 1)`-tuples of times in distinct windows with the same word and a choice
of common sign for the first `k` ticks. For `1 ≤ k` the sign is unique. At `k = 0` each singleton
in a window has both marks. -/
noncomputable def YP (m T W K k : ℕ) (s : Str) : ℝ :=
  ∑ y : Word m, ∑ e : Sign, ∑ l ∈ Lam K k, ∏ j ∈ Finset.range K, FF W e y l j (dr T W j s)

theorem card_Lam (K k : ℕ) : ((Lam K k).card : ℝ) = (K.choose (k + 1) : ℝ) := by
  rw [Lam, Finset.card_sigma, ← sum_choose]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.card_powersetCard, Finset.card_range]

theorem mem_Lam {K k : ℕ} {l : Σ _ : ℕ, Finset ℕ} (h : l ∈ Lam K k) :
    l.1 < K ∧ l.2.card = k ∧ ∀ j ∈ l.2, j < l.1 := by
  obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 h
  obtain ⟨h3, h4⟩ := Finset.mem_powersetCard.1 h2
  exact ⟨Finset.mem_range.1 h1, h4, fun j hj => Finset.mem_range.1 (h3 hj)⟩

theorem supp_subset {K k : ℕ} {l : Σ _ : ℕ, Finset ℕ} (h : l ∈ Lam K k) :
    supp l ⊆ Finset.range K := by
  obtain ⟨h1, _, h3⟩ := mem_Lam h
  intro j hj
  rcases Finset.mem_insert.1 hj with rfl | hj
  · exact Finset.mem_range.2 h1
  · exact Finset.mem_range.2 ((h3 j hj).trans h1)

theorem not_mem_of_Lam {K k : ℕ} {l : Σ _ : ℕ, Finset ℕ} (h : l ∈ Lam K k) : l.1 ∉ l.2 :=
  fun hj => lt_irrefl _ ((mem_Lam h).2.2 _ hj)

theorem card_supp {K k : ℕ} {l : Σ _ : ℕ, Finset ℕ} (h : l ∈ Lam K k) : (supp l).card = k + 1 := by
  rw [supp, Finset.card_insert_of_notMem (not_mem_of_Lam h), (mem_Lam h).2.1]

theorem supp_inj {K k : ℕ} {l l' : Σ _ : ℕ, Finset ℕ} (h : l ∈ Lam K k) (h' : l' ∈ Lam K k)
    (hs : supp l = supp l') : l = l' := by
  obtain ⟨_, _, h3⟩ := mem_Lam h
  obtain ⟨_, _, h3'⟩ := mem_Lam h'
  have e1 : l.1 = l'.1 := by
    have a : l.1 ∈ supp l' := hs ▸ Finset.mem_insert_self _ _
    have b : l'.1 ∈ supp l := hs ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 a with a | a
    · exact a
    rcases Finset.mem_insert.1 b with b | b
    · exact b.symm
    · exact absurd (h3 _ b) (not_lt.2 (h3' _ a).le)
  have e2 : l.2 = l'.2 := by
    have := congrArg (fun S => S.erase l.1) hs
    simp only [supp] at this
    rw [Finset.erase_insert (not_mem_of_Lam h), e1, Finset.erase_insert (not_mem_of_Lam h')] at this
    exact this
  obtain ⟨i, J⟩ := l
  obtain ⟨i', J'⟩ := l'
  simp only at e1 e2
  subst e1 e2
  rfl

/-- A product over all windows of functions that are `1` off the index. -/
theorem prod_FF {K k W : ℕ} {l : Σ _ : ℕ, Finset ℕ} (h : l ∈ Lam K k) (e : Sign) (y : Word m)
    (Φ : ℕ → (Str → ℝ) → ℝ) (hΦ : ∀ j, Φ j (fun _ => 1) = 1) :
    ∏ j ∈ Finset.range K, Φ j (FF W e y l j) =
      Φ l.1 (gT W y) * ∏ j ∈ l.2, Φ j (gM W e y) := by
  rw [← Finset.prod_subset (supp_subset h), supp, Finset.prod_insert (not_mem_of_Lam h)]
  · congr 1
    · rw [FF, ite_eq_left rfl]
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [FF, ite_eq_right fun h' : j = l.1 => not_mem_of_Lam h (by rw [← h']; exact hj), ite_eq_left hj]
  · intro j _ hj
    have hj := not_or.1 fun h => hj (Finset.mem_insert.2 h)
    rw [FF, ite_eq_right hj.1, ite_eq_right hj.2, hΦ]

/-! ## Tuples in distinct windows are tuples -/

theorem choose_add_mul_le (S G k : ℕ) : S.choose (k + 1) + G * S.choose k ≤ (S + G).choose (k + 1) := by
  induction G with
  | zero => simp
  | succ G ih =>
    rw [← add_assoc, Nat.choose_succ_succ', Nat.succ_mul]
    have := Nat.choose_le_choose k (Nat.le_add_right S G)
    omega

theorem sum_powersetCard_le (G : ℕ → ℕ) (i : ℕ) : ∀ k,
    ∑ J ∈ Finset.powersetCard k (Finset.range i), ∏ j ∈ J, G j ≤
      (∑ j ∈ Finset.range i, G j).choose k := by
  induction i with
  | zero =>
    intro k
    cases k with
    | zero => simp
    | succ k => simp
  | succ i ih =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      have hi : i ∉ Finset.range i := Finset.notMem_range_self
      have hn : ∀ J ∈ Finset.powersetCard k (Finset.range i), i ∉ J := fun J hJ h =>
        hi ((Finset.mem_powersetCard.1 hJ).1 h)
      rw [Finset.range_add_one, Finset.powersetCard_succ_insert hi, Finset.sum_union,
        Finset.sum_image, Finset.sum_insert hi]
      · have e : ∑ J ∈ Finset.powersetCard k (Finset.range i), ∏ j ∈ insert i J, G j =
            G i * ∑ J ∈ Finset.powersetCard k (Finset.range i), ∏ j ∈ J, G j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun J hJ => Finset.prod_insert (hn J hJ)
        rw [e, add_comm (G i)]
        exact (add_le_add (ih (k + 1)) (Nat.mul_le_mul_left _ (ih k))).trans (choose_add_mul_le _ _ _)
      · intro J hJ J' hJ' h
        have := congrArg (fun S => S.erase i) h
        rwa [Finset.erase_insert (hn J hJ), Finset.erase_insert (hn J' hJ')] at this
      · refine Finset.disjoint_left.2 fun J hJ hJ' => ?_
        obtain ⟨J', _, rfl⟩ := Finset.mem_image.1 hJ'
        exact hi ((Finset.mem_powersetCard.1 hJ).1 (Finset.mem_insert_self i J'))

theorem sum_windows_le {h : ℕ → ℝ} (hh : ∀ t, 0 ≤ h t) (T W K : ℕ) :
    ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range W, h (i * (T + W) + T + j) ≤
      ∑ t ∈ Finset.range (K * (T + W)), h t := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_add _ T W]
    have h1 : 0 ≤ ∑ t ∈ Finset.range T, h (K * (T + W) + t) := Finset.sum_nonneg fun _ _ => hh _
    simp only [← add_assoc]
    linarith

theorem sum_cnt_windows_le (a : ℕ → Prop) (T W i : ℕ) :
    ∑ j ∈ Finset.range i, cnt (fun t => a (j * (T + W) + T + t)) W ≤ cnt a (i * (T + W)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, Nat.succ_mul, ← add_assoc, cnt_add, cnt_add]
    omega

theorem YP_le_YY {T W K n : ℕ} (hn : K * (T + W) ≤ n) (k : ℕ) (s : Str) :
    YP m T W K k s ≤ YY m k n s := by
  have key : ∀ (y : Word m) (e : Sign), ∑ l ∈ Lam K k, ∏ j ∈ Finset.range K, FF W e y l j (dr T W j s) ≤
      QQ k n (· = e) y s := by
    intro y e
    set a := Mk (· = e) y s with ha
    set G : ℕ → ℕ := fun j => cnt (fun t => a (j * (T + W) + T + t)) W with hG
    have hgM : ∀ j, gM W e y (dr T W j s) = (G j : ℝ) := by
      intro j
      rw [gM, hG]
      congr 2
      funext t
      rw [ha, Mk, Mk, dr, win_drop, drop, show j * (T + W) + T + (m + t) =
        m + (j * (T + W) + T + t) by omega]
    have hgT : ∀ i, gT W y (dr T W i s) =
        ∑ t ∈ Finset.range W, ind (win m s (i * (T + W) + T + t) = y) := by
      intro i
      rw [gT, cnt_eq_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [dr, win_drop]
    calc _ = ∑ l ∈ Lam K k, gT W y (dr T W l.1 s) * ∏ j ∈ l.2, (G j : ℝ) := by
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [prod_FF hl e y (fun j f => f (dr T W j s)) fun _ => rfl]
          simp only [hgM]
      _ = ∑ i ∈ Finset.range K, gT W y (dr T W i s) *
            ((∑ J ∈ Finset.powersetCard k (Finset.range i), ∏ j ∈ J, G j : ℕ) : ℝ) := by
          rw [Lam, Finset.sum_sigma]
          push_cast
          exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ i ∈ Finset.range K, ∑ t ∈ Finset.range W, ind (win m s (i * (T + W) + T + t) = y) *
            ((cnt a (i * (T + W) + T + t)).choose k : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hgT, Finset.sum_mul]
          refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (ind_nonneg _)
          exact_mod_cast (sum_powersetCard_le G i k).trans (Nat.choose_le_choose k
            ((sum_cnt_windows_le a T W i).trans (cnt_mono a (by omega))))
      _ ≤ ∑ t ∈ Finset.range (K * (T + W)), ind (win m s t = y) * ((cnt a t).choose k : ℝ) :=
          sum_windows_le (h := fun t => ind (win m s t = y) * ((cnt a t).choose k : ℝ))
            (fun t => mul_nonneg (ind_nonneg _) (Nat.cast_nonneg _)) T W K
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hn)
            fun t _ _ => mul_nonneg (ind_nonneg _) (Nat.cast_nonneg _)
  rw [YP, YY_eq]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [sum_signs]
  exact add_le_add (key y 1) (key y (-1))

end DetectionPrecedesProfit
