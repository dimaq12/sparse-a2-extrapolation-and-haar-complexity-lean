import SparseA2Haar.Haar
import SparseA2Haar.Sparse

/-!
# Sparse domination of Haar shifts

Two pointwise dominations by sums over sparse families, for all truncations of a Haar shift of
complexity `(t, s)`: one by averages of `|f|`, with a constant growing linearly in `s + t + 1`, and one by
percentiles of the cancellative maximal function, with a constant growing like `√(s + 1)`.
-/

open Finset

namespace SparseA2Haar

variable {b n s t : ℕ}

/-- The averages of `f` over the cubes of the levels `q + 1, …, j` which have the same parent as a cube
containing `x` are bounded by `l`. -/
def Good (f : Pt b n → ℝ) (l : ℝ) (q j : ℕ) (x : Pt b n) : Prop :=
  ∀ i, q ≤ i → i < j → ∀ z ∈ cyl i x, |mean (cyl (i + 1) z) f| ≤ l

theorem good_loc (f : Pt b n → ℝ) (l : ℝ) {q j : ℕ} {x y : Pt b n} (hy : y ∈ cyl j x) :
    Good f l q (j + 1) y ↔ Good f l q (j + 1) x := by
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun hi => ?_
  rw [cyl_eq (cyl_anti (Nat.lt_succ_iff.1 hi) x hy)]

open Classical in
/-- The Haar coefficients of `f`, set to zero on the cubes which are not good. -/
noncomputable def goodC (H : HaarSystem b n) (f : Pt b n → ℝ) (l : ℝ) (q j : ℕ)
    (T : Finset (Pt b n)) : ℝ :=
  if ∀ x ∈ T, Good f l q (j + 1) x then ip f (H.h T) else 0

theorem goodC_of (H : HaarSystem b n) {f : Pt b n → ℝ} {l : ℝ} {q j : ℕ} {x : Pt b n}
    (hx : Good f l q (j + 1) x) : goodC H f l q j (cyl j x) = ip f (H.h (cyl j x)) :=
  if_pos fun _ hy => (good_loc f l hy).2 hx

theorem goodC_of_not (H : HaarSystem b n) {f : Pt b n → ℝ} {l : ℝ} {q j : ℕ} {x : Pt b n}
    (hx : ¬ Good f l q (j + 1) x) : goodC H f l q j (cyl j x) = 0 :=
  if_neg fun h => hx (h x (self_mem_cyl j x))

/-- The energy of the good coefficients on a cube. -/
theorem good_energy (H : HaarSystem b n) {f : Pt b n → ℝ} {l : ℝ} {q : ℕ} (z : Pt b n)
    (hroot : |mean (cyl q z) f| ≤ l) {M : ℕ} (hM : M ≤ n) :
    ∑ j ∈ Ico q M, ∑ x ∈ cyl q z, nc j (goodC H f l q j) x ^ 2 ≤ l ^ 2 * (cyl q z).card := by
  classical
  have hl : 0 ≤ l := (abs_nonneg _).trans hroot
  -- the averages of `f` at the current level on the good set, and `l` elsewhere
  let Φ : ℕ → Pt b n → ℝ := fun j x => if Good f l q j x then mean (cyl j x) f ^ 2 else l ^ 2
  have hΦ : ∀ j, q ≤ j → ∀ x ∈ cyl q z, Φ j x ≤ l ^ 2 := by
    intro j hj x hx
    simp only [Φ]
    split_ifs with hg
    · have : |mean (cyl j x) f| ≤ l := by
        rcases hj.eq_or_lt with rfl | hj
        · rwa [cyl_eq hx]
        · have := hg (j - 1) (by omega) (by omega) x (self_mem_cyl _ x)
          rwa [Nat.sub_add_cancel (by omega)] at this
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    · exact le_rfl
  have step : ∀ j, q ≤ j → j < n → ∑ x ∈ cyl q z, nc j (goodC H f l q j) x ^ 2
      ≤ ∑ x ∈ cyl q z, Φ (j + 1) x - ∑ x ∈ cyl q z, Φ j x := by
    intro j hqj hj
    let χ : Pt b n → ℝ := fun x => if Good f l q (j + 1) x then 1 else 0
    have hχ : Loc j χ := fun x y hy => by simp only [χ, good_loc f l hy]
    have h1 : ∀ x, nc j (goodC H f l q j) x ^ 2
        ≤ χ x * mean (cyl j x) (fun y => mean (cyl (j + 1) y) f ^ 2) - χ x * mean (cyl j x) f ^ 2 := by
      intro x
      by_cases hg : Good f l q (j + 1) x
      · have : nc j (goodC H f l q j) x = nc j (fun T => ip f (H.h T)) x := by
          unfold nc; rw [goodC_of H hg]
        simp only [χ, hg, ite_true, one_mul, this]
        exact nc_coef_sq_le H hj f x
      · have : nc j (goodC H f l q j) x = 0 := by unfold nc; rw [goodC_of_not H hg, zero_div]
        simp [χ, hg, this]
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [Finset.sum_sub_distrib, sum_loc_mean hqj z hχ, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    by_cases hg : Good f l q (j + 1) x
    · have hg' : Good f l q j x := fun i h1 h2 => hg i h1 (by omega)
      simp [χ, Φ, hg, hg']
    · have := hΦ j hqj x hx
      have e : Φ (j + 1) x = l ^ 2 := by simp only [Φ, hg, ite_false]
      simp only [χ, hg, ite_false, zero_mul, sub_zero, e]
      linarith
  have tel : ∀ M, q ≤ M → M ≤ n → ∑ j ∈ Ico q M, ∑ x ∈ cyl q z, nc j (goodC H f l q j) x ^ 2
      ≤ ∑ x ∈ cyl q z, Φ M x - ∑ x ∈ cyl q z, Φ q x := by
    intro M hqM
    induction M, hqM using Nat.le_induction with
    | base => simp
    | succ M hqM ih =>
      intro h
      rw [Finset.sum_Ico_succ_top hqM]
      linarith [ih (by omega), step M hqM (by omega)]
  by_cases hqM : q ≤ M
  · refine (tel M hqM hM).trans ?_
    have h1 : 0 ≤ ∑ x ∈ cyl q z, Φ q x := Finset.sum_nonneg fun x _ => by
      simp only [Φ]; split_ifs <;> positivity
    have h2 := Finset.sum_le_sum (hΦ M hqM)
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at h2
    linarith
  · rw [Finset.Ico_eq_empty (by omega)]; simp; positivity

/-- The good part of a shift: outside an exceptional set of at most a quarter of the volume, the
truncated sums and the square function of the sizes of the single scales are bounded. -/
theorem good_part {A : ShiftData b n s t} {κ : ℝ} (hκ : 0 ≤ κ) (hA : Tame A κ) {f : Pt b n → ℝ} {l : ℝ} {q : ℕ} (z : Pt b n)
    (hroot : |mean (cyl q z) f| ≤ l) :
    ∃ Ω ⊆ cyl q z, 4 * (Ω.card : ℝ) ≤ (cyl q z).card ∧ ∀ y ∈ cyl q z, y ∉ Ω →
      ∀ x, ∀ m, q < m → m ≤ scales n s t → y ∈ cyl (m - 1) x →
        |∑ k ∈ Ico q m, sliceC A k (goodC A.u f l q (k + t)) x| ≤ (√8 + √(8 * κ * (s + 1))) * l := by
  classical
  have hl : 0 ≤ l := (abs_nonneg _).trans hroot
  set N := scales n s t with hNdef
  let c : ℕ → Finset (Pt b n) → ℝ := fun k => goodC A.u f l q (k + t)
  let F : Pt b n → ℝ := fun x => ∑ k ∈ Ico q N, sliceC A k (c k) x
  let g : ℕ → Pt b n → ℝ := fun k x => √(κ * mean (cyl k x) fun y => nc (k + t) (c k) y ^ 2)
  let G : Pt b n → ℝ := fun x => ∑ k ∈ Ico q N, g k x ^ 2
  have hen : ∑ k ∈ Ico q N, ∑ x ∈ cyl q z, nc (k + t) (c k) x ^ 2 ≤ l ^ 2 * (cyl q z).card := by
    by_cases hqN : q < N
    swap
    · rw [Finset.Ico_eq_empty (by omega)]; simp; positivity
    refine le_trans ?_ (good_energy A.u z hroot (M := N + t) (by
      have := lt_of_lt_scales (n := n) (s := s) (t := t) (k := N - 1) (by omega); omega))
    rw [show ∑ k ∈ Ico q N, ∑ x ∈ cyl q z, nc (k + t) (c k) x ^ 2
        = ∑ j ∈ (Ico q N).map (addRightEmbedding t),
          ∑ x ∈ cyl q z, nc j (goodC A.u f l q j) x ^ 2 by rw [Finset.sum_map]; rfl]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Finset.map_add_right_Ico]
    exact Finset.Ico_subset_Ico_left (by omega)
  have hF : ∑ x ∈ cyl q z, F x ^ 2 ≤ l ^ 2 * (cyl q z).card :=
    (sum_truncated_sq_le hA le_rfl c z).trans hen
  have hG : ∑ x ∈ cyl q z, G x ≤ (κ * l ^ 2) * (cyl q z).card := by
    rw [Finset.sum_comm]
    have h1 : ∀ k ∈ Ico q N, ∑ x ∈ cyl q z, g k x ^ 2
        = κ * ∑ x ∈ cyl q z, nc (k + t) (c k) x ^ 2 := by
      intro k hk
      rw [← sum_mean (Finset.mem_Ico.1 hk).1 z fun y => nc (k + t) (c k) y ^ 2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      exact Real.sq_sqrt (mul_nonneg hκ (wmean_nonneg one_pos' fun _ _ => sq_nonneg _))
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left hen hκ
  let Ω₁ := (cyl q z).filter fun y => ∃ k, q ≤ k ∧ k ≤ n ∧ 8 * l ^ 2 < mean (cyl k y) fun x => F x ^ 2
  let Ω₂ := (cyl q z).filter fun y => ∃ k, q ≤ k ∧ k ≤ n ∧ 8 * (κ * l ^ 2) < mean (cyl k y) G
  have h1 : 8 * (Ω₁.card : ℝ) ≤ (cyl q z).card :=
    weak_type_stop z (fun x => sq_nonneg _) (by norm_num) (sq_nonneg l) hF
  have h2 : 8 * (Ω₂.card : ℝ) ≤ (cyl q z).card :=
    weak_type_stop z (fun x => Finset.sum_nonneg fun k _ => sq_nonneg _) (by norm_num)
      (by positivity) hG
  refine ⟨Ω₁ ∪ Ω₂, Finset.union_subset (filter_subset _ _) (filter_subset _ _), ?_, ?_⟩
  · have : ((Ω₁ ∪ Ω₂).card : ℝ) ≤ Ω₁.card + Ω₂.card := by exact_mod_cast Finset.card_union_le _ _
    linarith
  intro y hyQ hy x m hqm hmN hyx
  have hy1 : ∀ k, q ≤ k → k ≤ n → mean (cyl k y) (fun x => F x ^ 2) ≤ 8 * l ^ 2 := by
    intro k h1 h2; by_contra hc
    exact hy (mem_union_left _ (mem_filter.2 ⟨hyQ, k, h1, h2, not_le.1 hc⟩))
  have hNn : N ≤ n := Nat.sub_le _ _
  have hqn : q ≤ n := by omega
  have hy2 : G y ≤ 8 * (κ * l ^ 2) := by
    by_contra hc
    refine hy (mem_union_right _ (mem_filter.2 ⟨hyQ, n, hqn, le_rfl, ?_⟩))
    rw [show mean (cyl n y) G = G y from wmean_last one_pos' G y]
    exact not_le.1 hc
  -- split the scales into those constant on the last cube and a window of at most `s + 1` scales
  set m' := max q (m - 1 - s) with hm'
  have hm'm : m' ≤ m := by omega
  rw [← Finset.sum_Ico_consecutive _ (le_max_left q (m - 1 - s)) hm'm]
  have hlt := fun k (hk : k < m) => lt_of_lt_scales (n := n) (s := s) (t := t) (lt_of_lt_of_le hk hmN)
  have hfirst : |∑ k ∈ Ico q m', sliceC A k (c k) x| ≤ √8 * l := by
    have hsn : m' + s ≤ n := by
      have := (hlt (m - 1) (by omega)).1; omega
    have e1 : ∑ k ∈ Ico q m', sliceC A k (c k) x = ∑ k ∈ Ico q m', sliceC A k (c k) y := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk := Finset.mem_Ico.1 hk
      exact (loc_sliceC A (hlt k (by omega)).1 (c k) x y (cyl_anti (by omega) x hyx)).symm
    have e2 : mean (cyl (m' + s) y) F = ∑ k ∈ Ico q m', sliceC A k (c k) y := by
      have : mean (cyl (m' + s) y) F
          = ∑ k ∈ Ico q N, mean (cyl (m' + s) y) (sliceC A k (c k)) := wmean_sum _ _ _
      rw [this, ← Finset.sum_Ico_consecutive _ (le_max_left q (m - 1 - s)) (hm'm.trans hmN),
        Finset.sum_eq_zero (s := Ico m' N) fun k hk => ?_, add_zero]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk := Finset.mem_Ico.1 hk
        exact wmean_loc one_pos' ((loc_sliceC A (hlt k (by omega)).1 (c k)).mono (by omega)) y
      · have hk := Finset.mem_Ico.1 hk
        exact mean_sliceC A (lt_of_lt_scales hk.2).1 _ (by omega) y
    rw [e1, ← e2]
    have h3 := (wmean_sq_le (one_pos' (b := b) (n := n)) (m' + s) y F).trans
      (hy1 (m' + s) (by omega) hsn)
    have h4 := Real.abs_le_sqrt h3
    rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq hl] at h4
  have hsecond : |∑ k ∈ Ico m' m, sliceC A k (c k) x| ≤ √(8 * κ * (s + 1)) * l := by
    have e1 : |∑ k ∈ Ico m' m, sliceC A k (c k) x| ≤ ∑ k ∈ Ico m' m, g k y := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hk := Finset.mem_Ico.1 hk
      have : |sliceC A k (c k) x| ≤ g k x :=
        Real.abs_le_sqrt (hA.2 k (hlt k hk.2).1 (hlt k hk.2).2 (c k) x)
      simp only [g] at this ⊢
      rwa [← cyl_eq (cyl_anti (show k ≤ m - 1 by omega) x hyx)] at this
    have e2 : (∑ k ∈ Ico m' m, g k y) ^ 2 ≤ (8 * κ * (s + 1)) * l ^ 2 := by
      have h5 := sq_sum_le_card_mul_sum_sq (s := Ico m' m) (f := fun k => g k y)
      have h6 : ∑ k ∈ Ico m' m, g k y ^ 2 ≤ G y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (le_max_left _ _) hmN)
          fun _ _ _ => sq_nonneg _
      have h7 : ((Ico m' m).card : ℝ) ≤ s + 1 := by
        rw [Nat.card_Ico]; exact_mod_cast (show m - m' ≤ s + 1 by omega)
      have h8 : 0 ≤ ∑ k ∈ Ico m' m, g k y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc _ ≤ ((Ico m' m).card : ℝ) * ∑ k ∈ Ico m' m, g k y ^ 2 := h5
        _ ≤ (s + 1) * (8 * (κ * l ^ 2)) := mul_le_mul h7 (h6.trans hy2) h8 (by positivity)
        _ = _ := by ring
    have h9 := (le_abs_self _).trans (Real.abs_le_sqrt e2)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hl] at h9
    exact e1.trans h9
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ √8 * l + √(8 * κ * (s + 1)) * l := add_le_add hfirst hsecond
    _ = _ := by ring

/-- If the cube of level `k` containing `y` has a subcube of level `k + t` which is not good, then the
bad set, in which some average exceeds `l`, has a substantial density in a cube containing `y`. -/
theorem density_of_not_good {f : Pt b n → ℝ} {l : ℝ} {q k : ℕ} {z y x : Pt b n} (hy : y ∈ cyl q z)
    (hx : x ∈ cyl k y) (hqk : q ≤ k) {i : ℕ} (hqi : q ≤ i) (hin : i < n) {w : Pt b n}
    (hw : w ∈ cyl i x) (hbad : l < |mean (cyl (i + 1) w) f|) (B : Finset (Pt b n))
    (hB : ∀ y ∈ cyl q z, ∀ j, q ≤ j → j ≤ n → l < |mean (cyl j y) f| → y ∈ B) :
    (1 : ℝ) / b ^ (i + 1 - min k i) ≤ mean (cyl (min k i) y) fun v => if v ∈ B then 1 else 0 := by
  set p := min k i with hp
  have hwp : w ∈ cyl p y := by
    rw [← cyl_eq (cyl_anti (min_le_left k i) y hx)]; exact cyl_anti (min_le_right k i) x hw
  have hsub : cyl (i + 1) w ⊆ cyl p y := cyl_sub (by omega) hwp
  have hsubB : cyl (i + 1) w ⊆ B := fun v hv => by
    have hvQ : v ∈ cyl q z := by
      rw [← cyl_eq hy]; exact cyl_anti (le_min hqk hqi) y (hsub hv)
    exact hB v hvQ (i + 1) (by omega) (by omega) (by rwa [cyl_eq hv])
  have hb : (0 : ℝ) < b := by
    have : 0 < b := (Nat.zero_le _).trans_lt (x ⟨i, hin⟩).isLt
    exact_mod_cast this
  rw [mean_eq, le_div_iff₀ (card_cyl_pos p y)]
  have h1 : ((cyl (i + 1) w).card : ℝ) ≤ ∑ v ∈ cyl p y, if v ∈ B then (1 : ℝ) else 0 := by
    rw [← nsmul_one, ← Finset.sum_const, Finset.sum_congr rfl fun v hv => (if_pos (hsubB hv)).symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => by split_ifs <;> norm_num
  refine le_trans (le_of_eq ?_) h1
  rw [card_cyl (by omega), card_cyl (by omega), Nat.cast_pow, Nat.cast_pow, one_div_mul_eq_div,
    div_eq_iff (by positivity), ← pow_add]
  congr 1; omega

section percentile

/-- The upper percentile of a function on a cube: the infimum of the numbers which are exceeded on
a set of volume at most `r |Q|`. -/
noncomputable def pct (r : ℝ) (Q : Finset (Pt b n)) (g : Pt b n → ℝ) : ℝ :=
  sInf {l : ℝ | ((Q.filter fun x => l < g x).card : ℝ) ≤ r * Q.card}

/-- The localised cancellative maximal function: the largest modulus of the averages of `f` over the
cubes contained in `Q` and containing `x`. -/
noncomputable def locMax (Q : Finset (Pt b n)) (f : Pt b n → ℝ) (x : Pt b n) : ℝ :=
  ⨆ R : {R : Finset (Pt b n) // R ∈ allCubes b n}, if x ∈ R.1 ∧ R.1 ⊆ Q then |mean R.1 f| else 0

theorem locMax_nonneg (Q : Finset (Pt b n)) (f : Pt b n → ℝ) (x : Pt b n) : 0 ≤ locMax Q f x :=
  Real.iSup_nonneg fun R => by split_ifs <;> positivity

theorem le_locMax {Q R : Finset (Pt b n)} (hR : R ∈ allCubes b n) (hRQ : R ⊆ Q) (f : Pt b n → ℝ)
    {x : Pt b n} (hx : x ∈ R) : |mean R f| ≤ locMax Q f x := by
  have h := le_ciSup (f := fun R : {R : Finset (Pt b n) // R ∈ allCubes b n} =>
    if x ∈ R.1 ∧ R.1 ⊆ Q then |mean R.1 f| else 0) (Set.finite_range _).bddAbove ⟨R, hR⟩
  simpa [hx, hRQ, locMax] using h

theorem locMax_le {Q : Finset (Pt b n)} {f : Pt b n → ℝ} {x : Pt b n} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ R ∈ allCubes b n, x ∈ R → R ⊆ Q → |mean R f| ≤ a) : locMax Q f x ≤ a :=
  Real.iSup_le (fun R => by
    split_ifs with hx
    · exact h R.1 R.2 hx.1 hx.2
    · exact ha) ha

theorem pct_nonneg {r : ℝ} (hr : r < 1) {Q : Finset (Pt b n)} (hQ : Q.Nonempty) {g : Pt b n → ℝ}
    (hg : ∀ x ∈ Q, 0 ≤ g x) : 0 ≤ pct r Q g := by
  refine Real.sInf_nonneg fun l hl => ?_
  by_contra hc
  have h1 : Q.filter (fun x => l < g x) = Q :=
    Finset.filter_true_of_mem fun x hx => (not_le.1 hc).trans_le (hg x hx)
  rw [Set.mem_setOf_eq, h1] at hl
  have : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  nlinarith

theorem pct_le {r : ℝ} (hr : r < 1) {Q : Finset (Pt b n)} (hQ : Q.Nonempty) {g : Pt b n → ℝ}
    (hg : ∀ x ∈ Q, 0 ≤ g x) {l : ℝ} (hl : ((Q.filter fun x => l < g x).card : ℝ) ≤ r * Q.card) :
    pct r Q g ≤ l := by
  refine csInf_le ⟨0, fun a ha => ?_⟩ hl
  by_contra hc
  have h1 : Q.filter (fun x => a < g x) = Q :=
    Finset.filter_true_of_mem fun x hx => (not_le.1 hc).trans_le (hg x hx)
  rw [Set.mem_setOf_eq, h1] at ha
  have : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  nlinarith

/-- The infimum defining the percentile is attained. -/
theorem card_pct_lt_le {r : ℝ} (hr : 0 ≤ r) (Q : Finset (Pt b n)) (g : Pt b n → ℝ) :
    ((Q.filter fun x => pct r Q g < g x).card : ℝ) ≤ r * Q.card := by
  rcases (Q.filter fun x => pct r Q g < g x).eq_empty_or_nonempty with h | h
  · rw [h]; simp; positivity
  obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image _ g h
  have hne : {l : ℝ | ((Q.filter fun x => l < g x).card : ℝ) ≤ r * Q.card}.Nonempty := by
    obtain ⟨M, hM⟩ := (Set.finite_range g).bddAbove
    refine ⟨M, ?_⟩
    rw [Set.mem_setOf_eq, Finset.filter_eq_empty_iff.2 fun x _ => not_lt.2 (hM ⟨x, rfl⟩)]
    simp; positivity
  obtain ⟨l, hl, hlt⟩ := exists_lt_of_csInf_lt hne (mem_filter.1 hx₀).2
  refine le_trans ?_ hl
  exact_mod_cast Finset.card_le_card fun x hx =>
    mem_filter.2 ⟨(mem_filter.1 hx).1, hlt.trans_le (hmin x hx)⟩

end percentile

/-- The domination by percentiles for shifts with tame scales. -/
theorem tame_domination {A : ShiftData b n s t} {κ : ℝ} (hκ : 0 ≤ κ) (hA : Tame A κ) (f : Pt b n → ℝ) :
    ∃ S : Finset (Finset (Pt b n)), Sparse (1 / 2) S ∧ ∀ x, ∀ m ≤ scales n s t,
      |∑ k ∈ range m, slice A k f x| ≤ (√8 + √(8 * κ * (s + 1))) *
        ∑ Q ∈ S, if x ∈ Q then pct (1 / (4 * b ^ (t + 1))) Q (locMax Q f) else 0 := by
  classical
  rcases isEmpty_or_nonempty (Pt b n) with he | ⟨⟨z₀⟩⟩
  · exact ⟨∅, ⟨by simp, fun _ => ∅, by simp, by simp⟩, fun x => isEmptyElim x⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨∅, ⟨by simp, fun _ => ∅, by simp, by simp⟩, fun x m hm => ?_⟩
    have : m = 0 := by unfold scales at hm; omega
    subst this; simp
  have hb1 : 1 ≤ b := (Nat.zero_le _).trans_lt (z₀ ⟨0, hn⟩).isLt
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hbt : (1 : ℝ) ≤ (b : ℝ) ^ (t + 1) := one_le_pow₀ hb
  set r : ℝ := 1 / (4 * b ^ (t + 1)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by positivity)]; linarith
  set C : ℝ := √8 + √(8 * κ * (s + 1)) with hC
  have hC0 : 0 ≤ C := by positivity
  have hne : ∀ Q ∈ allCubes b n, Q.Nonempty := fun Q hQ => by
    obtain ⟨k, _, x, rfl⟩ := mem_allCubes.1 hQ; exact ⟨x, self_mem_cyl k x⟩
  have hrec := stopping_recursion (fun k => slice A k f) (scales n s t) (Nat.sub_le _ _)
    (fun Q => C * pct r Q (locMax Q f))
    (fun Q hQ => mul_nonneg hC0 (pct_nonneg hr1 (hne Q hQ) fun x _ => locMax_nonneg _ _ _)) ?_
    0 (Nat.zero_le n) z₀
  · obtain ⟨S, hS, _, h⟩ := hrec
    refine ⟨S, hS, fun x m hm => ?_⟩
    have := h x (by rw [cyl_zero]; exact mem_univ x) m (Nat.zero_le m) hm
    rw [← Finset.range_eq_Ico] at this
    refine this.trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun Q _ => by split_ifs <;> simp
  intro q hq z
  set l := pct r (cyl q z) (locMax (cyl q z) f) with hl
  have hQne : (cyl q z).Nonempty := ⟨z, self_mem_cyl q z⟩
  have hQpos := card_cyl_pos q z
  let B := (cyl q z).filter fun x => l < locMax (cyl q z) f x
  have hBcard : (B.card : ℝ) ≤ r * (cyl q z).card := card_pct_lt_le hr0 _ _
  have hB : ∀ y ∈ cyl q z, ∀ j, q ≤ j → j ≤ n → l < |mean (cyl j y) f| → y ∈ B := by
    intro y hy j hqj hj h
    refine mem_filter.2 ⟨hy, h.trans_le ?_⟩
    exact le_locMax (cyl_mem_allCubes hj y) (cyl_sub hqj hy) f (self_mem_cyl j y)
  have hroot : |mean (cyl q z) f| ≤ l := by
    by_contra hc
    have h1 : cyl q z ⊆ B := fun y hy => hB y hy q le_rfl hq (by rw [cyl_eq hy]; exact not_le.1 hc)
    have h2 : ((cyl q z).card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card h1
    nlinarith
  obtain ⟨Ω₁, hΩ₁, hc1, hest⟩ := good_part hκ hA z hroot
  let χ : Pt b n → ℝ := fun v => if v ∈ B then 1 else 0
  let Ω₂ := (cyl q z).filter fun y => ∃ k, q ≤ k ∧ k ≤ n ∧ 1 / (b : ℝ) ^ (t + 1) ≤ mean (cyl k y) χ
  have hc2 : 4 * (Ω₂.card : ℝ) ≤ (cyl q z).card := by
    have h1 := weak_type_le (q := q) z (F := χ) (fun x => by simp only [χ]; split_ifs <;> norm_num)
      (c := 1 / (b : ℝ) ^ (t + 1))
    have h2 : ∑ x ∈ cyl q z, χ x = B.card := by
      simp only [χ]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_one, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.2 (filter_subset _ _)]
    rw [h2] at h1
    have h3 := h1.trans hBcard
    rw [hr, one_div_mul_eq_div, div_le_iff₀ (by positivity)] at h3
    have : 1 / (4 * (b : ℝ) ^ (t + 1)) * (cyl q z).card * b ^ (t + 1) = (cyl q z).card / 4 := by
      field_simp
    rw [this] at h3
    linarith
  refine ⟨Ω₁ ∪ Ω₂, Finset.union_subset hΩ₁ (filter_subset _ _), ?_, ?_⟩
  · have : ((Ω₁ ∪ Ω₂).card : ℝ) ≤ Ω₁.card + Ω₂.card := by exact_mod_cast Finset.card_union_le _ _
    have : (2 : ℝ) * (Ω₁ ∪ Ω₂).card ≤ (cyl q z).card := by linarith
    exact_mod_cast this
  intro x hx m hqm hmN hnot
  obtain ⟨y, hyx, hy⟩ := Finset.not_subset.1 hnot
  rw [mem_union, not_or] at hy
  have hyQ : y ∈ cyl q z := by rw [← cyl_eq hx]; exact cyl_anti (by omega) x hyx
  have key : ∀ k ∈ Ico q m, slice A k f x = sliceC A k (goodC A.u f l q (k + t)) x := by
    intro k hk
    have hk := Finset.mem_Ico.1 hk
    obtain ⟨hks, hkt⟩ := lt_of_lt_scales (lt_of_lt_of_le hk.2 hmN)
    unfold slice
    rw [sliceC_eq A hks, sliceC_eq A hks]
    congr 1
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨hT1, hT2⟩ := mem_filter.1 hT
    obtain ⟨v, rfl⟩ := mem_cubes.1 hT1
    congr 1
    refine (goodC_of A.u ?_).symm
    intro i hqi hi w hw
    by_contra hc
    have hyk : y ∈ cyl k x := cyl_anti (by omega) x hyx
    have hv : v ∈ cyl k y := by rw [cyl_eq hyk]; exact hT2 (self_mem_cyl _ v)
    have hd := density_of_not_good hyQ hv hk.1 hqi (by omega) hw (not_le.1 hc) B hB
    refine hy.2 (mem_filter.2 ⟨hyQ, min k i, le_min hk.1 hqi, by omega, le_trans ?_ hd⟩)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hb (by omega))
  rw [Finset.sum_congr rfl key]
  exact hest y hyQ hy.1 x m hqm hmN hyx

/-- **Cancellative sparse domination of Haar shifts, normalised coefficients.**  All truncations of a Haar
shift of complexity `(t, s)` are dominated, with a constant of order `√(s + 1)` and independent of `t`, by a
sparse sum of percentiles of the cancellative maximal function, of order `r = 1 / (4 b ^ (t + 1))`. -/
theorem cancellative_domination (A : Shift b n s t) (f : Pt b n → ℝ) :
    ∃ S : Finset (Finset (Pt b n)), Sparse (1 / 2) S ∧ ∀ x, ∀ m ≤ scales n s t,
      |∑ k ∈ range m, slice A.toShiftData k f x| ≤ (√8 + √(8 * b * (s + 1))) *
        ∑ Q ∈ S, if x ∈ Q then pct (1 / (4 * b ^ (t + 1))) Q (locMax Q f) else 0 :=
  tame_domination (Nat.cast_nonneg b) A.tame f

/-- **Cancellative sparse domination of Haar shifts, normalisation by the norm on `L²`.**  For a shift of
complexity `(t, s)` which is a contraction on `L²` the constant is of order `b ^ (s / 2) √(s + 1)`, again
independently of `t`. -/
theorem contractive_domination (A : ShiftData b n s t)
    (hA : ∀ f : Pt b n → ℝ, ∑ x, shift A f x ^ 2 ≤ ∑ x, f x ^ 2) (f : Pt b n → ℝ) :
    ∃ S : Finset (Finset (Pt b n)), Sparse (1 / 2) S ∧ ∀ x, ∀ m ≤ scales n s t,
      |∑ k ∈ range m, slice A k f x| ≤ (√8 + √(8 * b ^ (s + 1) * (s + 1))) *
        ∑ Q ∈ S, if x ∈ Q then pct (1 / (4 * b ^ (t + 1))) Q (locMax Q f) else 0 :=
  tame_domination (by positivity) (tame_of_contraction A hA) f

/-- The point `x` leaves the good set exactly at the level `i`. -/
def First (f : Pt b n → ℝ) (l : ℝ) (q i : ℕ) (x : Pt b n) : Prop :=
  Good f l q i x ∧ ¬ Good f l q (i + 1) x

theorem first_loc (f : Pt b n → ℝ) (l : ℝ) {q i : ℕ} {x y : Pt b n} (hy : y ∈ cyl i x) :
    First f l q i y ↔ First f l q i x := by
  refine and_congr ?_ (not_congr (good_loc f l hy))
  cases i with
  | zero => exact ⟨fun _ i _ h => absurd h (Nat.not_lt_zero i), fun _ i _ h => absurd h (Nat.not_lt_zero i)⟩
  | succ i => exact good_loc f l (cyl_anti (Nat.le_succ i) x hy)

theorem exists_first {f : Pt b n → ℝ} {l : ℝ} {q j : ℕ} {x : Pt b n} (h : ¬ Good f l q (j + 1) x) :
    ∃ i, q ≤ i ∧ i ≤ j ∧ First f l q i x := by
  classical
  have hex : ∃ i, ¬ Good f l q (i + 1) x := ⟨j, h⟩
  refine ⟨Nat.find hex, ?_, Nat.find_min' hex h, ?_, Nat.find_spec hex⟩
  · by_contra hc
    exact Nat.find_spec hex fun i h1 h2 => absurd h2 (by omega)
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0]; exact fun i _ h => absurd h (Nat.not_lt_zero i)
    · have := not_not.1 (Nat.find_min hex (Nat.sub_lt h0 one_pos))
      rwa [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this

open Classical in
theorem sum_first_le_one (f : Pt b n → ℝ) (l : ℝ) (q M : ℕ) (x : Pt b n) :
    ∑ i ∈ range M, (if First f l q i x then (1 : ℝ) else 0) ≤ 1 := by
  let g : ℕ → ℝ := fun i => if Good f l q i x then 1 else 0
  have h : ∀ i ∈ range M, (if First f l q i x then (1 : ℝ) else 0) = g i - g (i + 1) := by
    intro i _
    have hm : Good f l q (i + 1) x → Good f l q i x := fun h j h1 h2 => h j h1 (by omega)
    by_cases h1 : Good f l q i x <;> by_cases h2 : Good f l q (i + 1) x
    · simp [First, g, h1, h2]
    · simp [First, g, h1, h2]
    · exact absurd (hm h2) h1
    · simp [First, g, h1, h2]
  rw [Finset.sum_congr rfl h, Finset.sum_range_sub']
  simp only [g]
  split_ifs <;> norm_num

theorem sliceC_add (A : ShiftData b n s t) (k : ℕ) (c d : Finset (Pt b n) → ℝ) (x : Pt b n) :
    sliceC A k (fun T => c T + d T) x = sliceC A k c x + sliceC A k d x := by
  simp only [sliceC, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun T _ =>
    Finset.sum_congr rfl fun S _ => by ring

/-- **Sparse domination of Haar shifts by averages.**  The constant grows linearly in `t` and like the
square root of `s`. -/
theorem size_domination (A : Shift b n s t) (f : Pt b n → ℝ) :
    ∃ S : Finset (Finset (Pt b n)), Sparse (1 / 2) S ∧ ∀ x, ∀ m ≤ scales n s t,
      |∑ k ∈ range m, slice A.toShiftData k f x|
        ≤ 8 * b * (t + √8 + √(8 * b * (s + 1))) * sparseOp S f x := by
  classical
  rcases isEmpty_or_nonempty (Pt b n) with he | ⟨⟨z₀⟩⟩
  · exact ⟨∅, ⟨by simp, fun _ => ∅, by simp, by simp⟩, fun x => isEmptyElim x⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨∅, ⟨by simp, fun _ => ∅, by simp, by simp⟩, fun x m hm => ?_⟩
    have : m = 0 := by unfold scales at hm; omega
    subst this; simp [sparseOp]
  have hb1 : 1 ≤ b := (Nat.zero_le _).trans_lt (z₀ ⟨0, hn⟩).isLt
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  set C : ℝ := 8 * b * (t + √8 + √(8 * b * (s + 1))) with hC
  have hC0 : 0 ≤ C := by positivity
  have hmn : ∀ Q : Finset (Pt b n), 0 ≤ mean Q fun y => |f y| := fun Q =>
    wmean_nonneg one_pos' fun _ _ => abs_nonneg _
  have hrec := stopping_recursion (fun k => slice A.toShiftData k f) (scales n s t) (Nat.sub_le _ _)
    (fun Q => C * mean Q fun y => |f y|) (fun Q _ => mul_nonneg hC0 (hmn Q)) ?_
    0 (Nat.zero_le n) z₀
  · obtain ⟨S, hS, _, h⟩ := hrec
    refine ⟨S, hS, fun x m hm => ?_⟩
    have := h x (by rw [cyl_zero]; exact mem_univ x) m (Nat.zero_le m) hm
    rw [← Finset.range_eq_Ico] at this
    refine this.trans_eq ?_
    rw [sparseOp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun Q _ => by split_ifs <;> simp
  intro q hq z
  set a := mean (cyl q z) (fun y => |f y|) with ha
  have ha0 : 0 ≤ a := hmn _
  set l := 8 * b * a with hl
  set N := scales n s t with hN
  have hQpos := card_cyl_pos q z
  have hfa : ∑ x ∈ cyl q z, |f x| = a * (cyl q z).card := (mean_mul_card z _).symm
  let B := (cyl q z).filter fun x => ∃ j, q ≤ j ∧ j ≤ n ∧ 8 * b * a < mean (cyl j x) fun y => |f y|
  have hBcard : 8 * b * (B.card : ℝ) ≤ (cyl q z).card :=
    weak_type_stop z (fun x => abs_nonneg _) (by positivity) ha0 hfa.le
  have hB : ∀ y ∈ cyl q z, ∀ j, q ≤ j → j ≤ n → l < |mean (cyl j y) f| → y ∈ B :=
    fun y hy j hqj hj h =>
      mem_filter.2 ⟨hy, j, hqj, hj, h.trans_le (abs_wmean_le one_pos' _ _)⟩
  have hroot : |mean (cyl q z) f| ≤ l := by
    refine (abs_wmean_le one_pos' _ _).trans ?_
    change a ≤ 8 * b * a
    nlinarith
  obtain ⟨Ω₁, hΩ₁, hc1, hest⟩ := good_part (Nat.cast_nonneg b) A.tame z hroot
  let χ : Pt b n → ℝ := fun v => if v ∈ B then 1 else 0
  let Ω₂ := (cyl q z).filter fun y => ∃ k, q ≤ k ∧ k ≤ n ∧ 1 / (b : ℝ) ≤ mean (cyl k y) χ
  have hc2 : 8 * (Ω₂.card : ℝ) ≤ (cyl q z).card := by
    have h1 := weak_type_le (q := q) z (F := χ) (fun x => by simp only [χ]; split_ifs <;> norm_num)
      (c := 1 / (b : ℝ))
    have h2 : ∑ x ∈ cyl q z, χ x = B.card := by
      simp only [χ]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_one, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.2 (filter_subset _ _)]
    rw [h2, one_div_mul_eq_div, div_le_iff₀ (by positivity)] at h1
    calc 8 * (Ω₂.card : ℝ) ≤ 8 * (B.card * b) := by linarith
      _ = 8 * b * B.card := by ring
      _ ≤ _ := hBcard
  -- the contribution of the bad coefficients between a large cube and its first bad subcube
  let d : ℕ → Pt b n → ℝ := fun i v => if First f l q i v then 1 else 0
  have hd0 : ∀ i v, 0 ≤ d i v := fun i v => by simp only [d]; split_ifs <;> norm_num
  let e : ℕ → Pt b n → ℝ := fun k v =>
    ∑ j ∈ range t, d (k + 1 + j) v * (√b * mean (cyl (k + t) v) fun y => |f y|)
  have he0 : ∀ k v, 0 ≤ e k v := fun k v => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hd0 _ _) (mul_nonneg (Real.sqrt_nonneg _) (hmn _))
  let V : Pt b n → ℝ := fun y => ∑ k ∈ Ico q N, mean (cyl k y) (e k)
  have hV0 : ∀ y, 0 ≤ V y := fun y => Finset.sum_nonneg fun k _ =>
    wmean_nonneg one_pos' fun v _ => he0 k v
  have hVsum : ∑ y ∈ cyl q z, V y ≤ (√b * t * a) * (cyl q z).card := by
    let φ : ℕ → ℝ := fun i => ∑ y ∈ cyl q z, d i y * |f y|
    have hφ : ∀ i, 0 ≤ φ i := fun i => Finset.sum_nonneg fun y _ => mul_nonneg (hd0 _ _) (abs_nonneg _)
    have h1 : ∀ k ∈ Ico q N, ∑ y ∈ cyl q z, mean (cyl k y) (e k)
        = ∑ j ∈ range t, √b * φ (k + 1 + j) := by
      intro k hk
      have hk := Finset.mem_Ico.1 hk
      rw [sum_mean hk.1 z (e k), Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      have hloc : Loc (k + t) (d (k + 1 + j)) := fun x y hy => by
        simp only [d, first_loc f l (cyl_anti (show k + 1 + j ≤ k + t by omega) x hy)]
      have h2 := sum_loc_mean (show q ≤ k + t by omega) z hloc fun y => |f y|
      simp only [φ]
      rw [← h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    have h3 : ∀ j ∈ range t, ∑ k ∈ Ico q N, √b * φ (k + 1 + j) ≤ √b * (a * (cyl q z).card) := by
      intro j _
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      calc ∑ k ∈ Ico q N, φ (k + 1 + j)
          = ∑ i ∈ (Ico q N).map (addRightEmbedding (1 + j)), φ i := by
            rw [Finset.sum_map]; exact Finset.sum_congr rfl fun k _ => by
              rw [addRightEmbedding_apply, add_assoc]
        _ ≤ ∑ i ∈ range (N + (1 + j)), φ i := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hφ i
            rw [Finset.map_add_right_Ico, Finset.range_eq_Ico]
            exact Finset.Ico_subset_Ico_left (Nat.zero_le _)
        _ = ∑ y ∈ cyl q z, (∑ i ∈ range (N + (1 + j)), d i y) * |f y| := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
        _ ≤ ∑ y ∈ cyl q z, |f y| := Finset.sum_le_sum fun y _ =>
            mul_le_of_le_one_left (abs_nonneg _) (sum_first_le_one f l q _ y)
        _ = _ := hfa
    calc ∑ y ∈ cyl q z, V y = ∑ k ∈ Ico q N, ∑ j ∈ range t, √b * φ (k + 1 + j) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl h1
      _ = ∑ j ∈ range t, ∑ k ∈ Ico q N, √b * φ (k + 1 + j) := Finset.sum_comm
      _ ≤ ∑ _j ∈ range t, √b * (a * (cyl q z).card) := Finset.sum_le_sum h3
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  let Ω₃ := (cyl q z).filter fun y => ∃ k, q ≤ k ∧ k ≤ n ∧ 8 * (√b * t * a) < mean (cyl k y) V
  have hc3 : 8 * (Ω₃.card : ℝ) ≤ (cyl q z).card :=
    weak_type_stop z hV0 (by norm_num) (by positivity) hVsum
  refine ⟨Ω₁ ∪ (Ω₂ ∪ Ω₃), Finset.union_subset hΩ₁ (Finset.union_subset (filter_subset _ _)
    (filter_subset _ _)), ?_, ?_⟩
  · have h1 : ((Ω₁ ∪ (Ω₂ ∪ Ω₃)).card : ℝ) ≤ Ω₁.card + (Ω₂ ∪ Ω₃).card := by
      exact_mod_cast Finset.card_union_le _ _
    have h2 : ((Ω₂ ∪ Ω₃).card : ℝ) ≤ Ω₂.card + Ω₃.card := by exact_mod_cast Finset.card_union_le _ _
    have : (2 : ℝ) * (Ω₁ ∪ (Ω₂ ∪ Ω₃)).card ≤ (cyl q z).card := by linarith
    exact_mod_cast this
  intro x hx m hqm hmN hnot
  obtain ⟨y, hyx, hy⟩ := Finset.not_subset.1 hnot
  rw [mem_union, mem_union, not_or, not_or] at hy
  have hyQ : y ∈ cyl q z := by rw [← cyl_eq hx]; exact cyl_anti (by omega) x hyx
  have hVy : V y ≤ 8 * (√b * t * a) := by
    by_contra hc
    refine hy.2.2 (mem_filter.2 ⟨hyQ, n, hq, le_rfl, ?_⟩)
    rw [show mean (cyl n y) V = V y from wmean_last one_pos' V y]
    exact not_le.1 hc
  let c : ℕ → Finset (Pt b n) → ℝ := fun k => goodC A.u f l q (k + t)
  let c' : ℕ → Finset (Pt b n) → ℝ := fun k T => ip f (A.u.h T) - c k T
  have hsplit : ∀ k, slice A.toShiftData k f x = sliceC A.toShiftData k (c k) x + sliceC A.toShiftData k (c' k) x := fun k => by
    rw [← sliceC_add]; unfold slice; congr 1; funext T; simp [c']
  have hbad : ∀ k ∈ Ico q m, |sliceC A.toShiftData k (c' k) x| ≤ √b * mean (cyl k y) (e k) := by
    intro k hk
    have hk := Finset.mem_Ico.1 hk
    obtain ⟨hks, hkt⟩ := lt_of_lt_scales (lt_of_lt_of_le hk.2 hmN)
    refine (abs_sliceC_le A hks hkt (c' k) x).trans ?_
    rw [← cyl_eq (cyl_anti (show k ≤ m - 1 by omega) x hyx)]
    refine mul_le_mul_of_nonneg_left (wmean_mono one_pos' fun v hv => ?_) (Real.sqrt_nonneg _)
    by_cases hg : Good f l q (k + t + 1) v
    · have : nc (k + t) (c' k) v = 0 := by
        simp only [nc, c', c]; rw [goodC_of A.u hg, sub_self, zero_div]
      rw [this, abs_zero]; exact he0 k v
    · have h1 : nc (k + t) (c' k) v = nc (k + t) (fun T => ip f (A.u.h T)) v := by
        simp only [nc, c', c]; rw [goodC_of_not A.u hg, sub_zero]
      rw [h1]
      refine (nc_coef_le A.u hkt f v).trans ?_
      obtain ⟨i, hqi, hik, hfi⟩ := exists_first hg
      have hki : k < i := by
        by_contra hc
        have hc := not_lt.1 hc
        have hng := hfi.2
        unfold Good at hng
        push_neg at hng
        obtain ⟨i', h1, h2, w, hw, hbig⟩ := hng
        have hd := density_of_not_good hyQ hv hk.1 h1 (by omega) hw hbig B hB
        refine hy.2.1 (mem_filter.2 ⟨hyQ, min k i', le_min hk.1 h1, by omega, le_trans ?_ hd⟩)
        rw [show i' + 1 - min k i' = 1 by omega, pow_one]
      have hj : i - (k + 1) ∈ range t := Finset.mem_range.2 (by omega)
      have h2 := Finset.single_le_sum (f := fun j => d (k + 1 + j) v *
        (√b * mean (cyl (k + t) v) fun y => |f y|)) (fun j _ => mul_nonneg (hd0 _ _)
          (mul_nonneg (Real.sqrt_nonneg _) (hmn _))) hj
      have h3 : d (k + 1 + (i - (k + 1))) v = 1 := by
        rw [show k + 1 + (i - (k + 1)) = i by omega]; simp only [d, hfi, ite_true]
      simp only [h3, one_mul] at h2
      exact h2
  have hbadsum : |∑ k ∈ Ico q m, sliceC A.toShiftData k (c' k) x| ≤ 8 * b * t * a := by
    calc _ ≤ ∑ k ∈ Ico q m, |sliceC A.toShiftData k (c' k) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Ico q m, √b * mean (cyl k y) (e k) := Finset.sum_le_sum hbad
      _ ≤ √b * V y := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hmN)
            fun k _ _ => wmean_nonneg one_pos' fun v _ => he0 k v
      _ ≤ √b * (8 * (√b * t * a)) := mul_le_mul_of_nonneg_left hVy (Real.sqrt_nonneg _)
      _ = 8 * (√b * √b) * t * a := by ring
      _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg b)]
  rw [Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_add_distrib]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ (√8 + √(8 * b * (s + 1))) * l + 8 * b * t * a :=
        add_le_add (hest y hyQ hy.1 x m hqm hmN hyx) hbadsum
    _ = C * a := by rw [hl, hC]; ring

/-- The same with the constant written as a multiple of `s + t + 1`. -/
theorem linear_domination (A : Shift b n s t) (f : Pt b n → ℝ) :
    ∃ S : Finset (Finset (Pt b n)), Sparse (1 / 2) S ∧ ∀ x,
      |shift A.toShiftData f x| ≤ 48 * b ^ 2 * (s + t + 1) * sparseOp S f x := by
  obtain ⟨S, hS, h⟩ := size_domination A f
  refine ⟨S, hS, fun x => (h x _ le_rfl).trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · rcases Nat.eq_zero_or_pos b with rfl | hb1
    · simp
    have hb : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h8 : √8 ≤ 2.9 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h1 : √(8 * b * (s + 1)) ≤ 2.9 * b * (s + 1) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h2 : (b : ℝ) * (s + 1) ≤ (b * (s + 1)) ^ 2 := by
        have : (1 : ℝ) ≤ b * (s + 1) := by nlinarith
        nlinarith
      nlinarith
    have h3 : t + √8 + √(8 * b * (s + 1)) ≤ 6 * b * (s + t + 1) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hb) hs, mul_nonneg (sub_nonneg.2 hb) ht]
    calc 8 * (b : ℝ) * (t + √8 + √(8 * b * (s + 1))) ≤ 8 * b * (6 * b * (s + t + 1)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  · refine Finset.sum_nonneg fun Q _ => ?_
    split_ifs
    · exact wmean_nonneg one_pos' fun _ _ => abs_nonneg _
    · exact le_rfl

end SparseA2Haar
