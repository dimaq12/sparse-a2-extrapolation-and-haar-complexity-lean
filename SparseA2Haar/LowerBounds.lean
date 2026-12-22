import SparseA2Haar.Domination

/-!
# Necessity of the parameters in the cancellative domination

The percentile parameter must be smaller than `b ^ (-t)`, and for fixed percentile and sparseness the
constant must grow at least like `√s`.
-/

open Finset

namespace SparseA2Haar

variable {b n : ℕ}

/-- The sign attached to a letter: `1` for the first, `-1` for the second, `0` for the others. -/
def rho (d : ℕ) : ℝ := if d = 0 then 1 else if d = 1 then -1 else 0

/-- The letter of `x` in position `k`. -/
def dig (k : ℕ) (x : Pt b n) : ℕ := if h : k < n then (x ⟨k, h⟩).val else 0

theorem dig_eq {k : ℕ} {x y : Pt b n} (hy : y ∈ cyl (k + 1) x) : dig k y = dig k x := by
  unfold dig
  split_ifs with h
  · rw [mem_cyl.1 hy ⟨k, h⟩ (Nat.lt_succ_self k)]
  · rfl

theorem loc_rho (k : ℕ) : Loc (k + 1) fun x : Pt b n => rho (dig k x) := fun x y hy => by
  simp only [dig_eq hy]

theorem sum_dig {k : ℕ} (hk : k < n) (g : ℕ → ℝ) (x : Pt b n) :
    ∑ y ∈ cyl k x, g (dig k y) = (b : ℝ) ^ (n - k - 1) * ∑ d : Fin b, g d.val := by
  classical
  have hm : ∀ y ∈ cyl k x, y ⟨k, hk⟩ ∈ (univ : Finset (Fin b)) := fun _ _ => mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have e : (cyl k x).filter (fun y => y ⟨k, hk⟩ = d) = cyl (k + 1) (Function.update x ⟨k, hk⟩ d) := by
    ext y
    simp only [mem_filter, mem_cyl]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases hik : i = ⟨k, hk⟩
      · subst hik; simpa using h2
      · rw [Function.update_of_ne hik]
        refine h1 i ?_
        have : i.val ≠ k := fun h => hik (Fin.ext h)
        omega
    · intro h
      refine ⟨fun i hi => ?_, by simpa using h ⟨k, hk⟩ (Nat.lt_succ_self k)⟩
      have := h i (by omega)
      rwa [Function.update_of_ne fun h => by rw [h] at hi; exact lt_irrefl _ hi] at this
  have h1 : ∀ y ∈ (cyl k x).filter (fun y => y ⟨k, hk⟩ = d), g (dig k y) = g d.val := fun y hy => by
    simp only [dig, hk, dif_pos, (mem_filter.1 hy).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, e, card_cyl hk, nsmul_eq_mul]
  push_cast; rw [Nat.sub_sub]

theorem sum_rho (hb : 2 ≤ b) : ∑ d : Fin b, rho d.val = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hb
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [rho]

theorem sum_rho_sq (hb : 2 ≤ b) : ∑ d : Fin b, rho d.val ^ 2 = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hb
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [rho]; norm_num

theorem sum_rho_cyl (hb : 2 ≤ b) {k : ℕ} (hk : k < n) (x : Pt b n) :
    ∑ y ∈ cyl k x, rho (dig k y) = 0 := by rw [sum_dig hk rho, sum_rho hb, mul_zero]

/-- Functions constant on the cubes of level `j` are orthogonal to the sign of the letter `j`. -/
theorem sum_loc_mul_rho (hb : 2 ≤ b) {q j : ℕ} (hq : q ≤ j) (hj : j < n) (x : Pt b n)
    {a : Pt b n → ℝ} (ha : Loc j a) : ∑ y ∈ cyl q x, a y * rho (dig j y) = 0 := by
  rw [← sum_loc_mean hq x ha]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [mean_eq, sum_rho_cyl hb hj, zero_div, mul_zero]

open Classical in
/-- The Haar system taking the values `1` and `-1`, up to normalisation, on the first two children. -/
noncomputable def stdHaar (hb : 2 ≤ b) : HaarSystem b n where
  h T y := if y ∈ T then √(b / (2 * T.card)) * rho (dig (n - Nat.log b T.card) y) else 0
  supp k _ x y hy := if_neg hy
  const k hk x y z hz := by
    have hl : n - Nat.log b (cyl k x).card = k := by
      rw [card_cyl hk.le, Nat.log_pow (by omega)]; omega
    have hm : z ∈ cyl k x ↔ y ∈ cyl k x := by
      have := cyl_eq (cyl_anti (Nat.le_succ k) y hz)
      constructor
      · intro h; rw [← cyl_eq h, this]; exact self_mem_cyl k y
      · intro h; rw [← cyl_eq h, ← this]; exact self_mem_cyl k z
    simp only [hl, hm, dig_eq hz]
  mean_zero k hk x := by
    have hl : n - Nat.log b (cyl k x).card = k := by
      rw [card_cyl hk.le, Nat.log_pow (by omega)]; omega
    rw [Finset.sum_congr rfl fun y hy => if_pos hy, hl, ← Finset.mul_sum, sum_rho_cyl hb hk, mul_zero]
  norm_one k hk x := by
    have hl : n - Nat.log b (cyl k x).card = k := by
      rw [card_cyl hk.le, Nat.log_pow (by omega)]; omega
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    rw [Finset.sum_congr rfl fun y hy => by rw [if_pos hy], hl]
    simp only [mul_pow]
    rw [← Finset.mul_sum, sum_dig hk (fun d => rho d ^ 2), sum_rho_sq hb, Real.sq_sqrt (by positivity),
      card_cyl hk.le]
    push_cast
    have : (b : ℝ) ^ (n - k) = b * b ^ (n - k - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this]; field_simp

theorem stdHaar_apply (hb : 2 ≤ b) {k : ℕ} (hk : k < n) {x y : Pt b n} (hy : y ∈ cyl k x) :
    (stdHaar hb : HaarSystem b n).h (cyl k x) y = √(b / (2 * (cyl k x).card)) * rho (dig k y) := by
  have hl : n - Nat.log b (cyl k x).card = k := by
    rw [card_cyl hk.le, Nat.log_pow (by omega)]; omega
  change (if y ∈ cyl k x then _ else _) = _
  rw [if_pos hy, hl]

/-- The shift with the largest coefficients allowed. -/
noncomputable def maxShift (hb : 2 ≤ b) (n s t : ℕ) : Shift b n s t where
  u := stdHaar hb
  v := stdHaar hb
  α R T S := √T.card * √S.card / R.card
  bound k _ _ x y z _ _ := by rw [abs_of_nonneg (by positivity)]

/-- **The percentile parameter must decay.**  For all `s, t` there are a shift of complexity `(t, s)` and a
function such that every domination by a sum of percentiles of order `r` of the cancellative maximal function,
over any family of cubes and with any constant, forces `r < b ^ (-t)`. -/
theorem percentile_necessary (hb : 2 ≤ b) (s t : ℕ) :
    ∃ (A : Shift b (max s t + 1) s t) (f : Pt b (max s t + 1) → ℝ), ∀ (r C : ℝ), 0 ≤ C →
      ∀ S : Finset (Finset (Pt b (max s t + 1))), S ⊆ allCubes b (max s t + 1) →
      (∀ x, |shift A.toShiftData f x| ≤ C * ∑ Q ∈ S, if x ∈ Q then pct r Q (locMax Q f) else 0) →
      r < 1 / b ^ t := by
  classical
  set n := max s t + 1 with hn
  have hs : s < n := by have := le_max_left s t; omega
  have ht : t < n := by have := le_max_right s t; omega
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  let o : Pt b n := fun _ => ⟨0, by omega⟩
  let x₁ : Pt b n := fun i => if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let H : HaarSystem b n := stdHaar hb
  let A := maxShift hb n s t
  let f : Pt b n → ℝ := H.h (cyl t o)
  refine ⟨A, f, fun r C hC S hS hdom => ?_⟩
  by_contra hr
  have hr := not_lt.1 hr
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  -- the shift does not vanish at `x₁`
  have hne : shift A.toShiftData f x₁ ≠ 0 := by
    have hsc : scales n s t = 1 := by unfold scales; omega
    unfold shift slice
    rw [hsc, Finset.sum_range_one, sliceC_eq A.toShiftData (by omega)]
    refine mul_ne_zero (ne_of_gt ?_) ?_
    · unfold outC
      have hip : ∀ T ∈ (cubes b n (0 + t)).filter (· ⊆ cyl 0 x₁),
          0 ≤ A.α (cyl 0 x₁) T (cyl (0 + s) x₁) * ip f (A.u.h T) := by
        intro T hT
        refine mul_nonneg (by change 0 ≤ √_ * √_ / _; positivity) ?_
        obtain ⟨y, rfl⟩ := mem_cubes.1 (mem_filter.1 hT).1
        rw [zero_add]
        refine Finset.sum_nonneg fun v _ => ?_
        change 0 ≤ H.h (cyl t o) v * H.h (cyl t y) v
        by_cases h1 : v ∈ cyl t o
        · by_cases h2 : v ∈ cyl t y
          · rw [← cyl_eq h1, ← cyl_eq h2]; exact mul_self_nonneg _
          · rw [H.supp t ht y v h2, mul_zero]
        · rw [H.supp t ht o v h1, zero_mul]
      refine Finset.sum_pos' hip ⟨cyl t o, mem_filter.2 ⟨by rw [zero_add]; exact cyl_mem_cubes t o,
        by rw [cyl_zero]; exact Finset.subset_univ _⟩, ?_⟩
      refine mul_pos ?_ ?_
      · change 0 < √((cyl t o).card : ℝ) * √((cyl (0 + s) x₁).card : ℝ) / ((cyl 0 x₁).card : ℝ)
        have h1 := card_cyl_pos t o
        have h2 := card_cyl_pos (0 + s) x₁
        have h3 := card_cyl_pos 0 x₁
        positivity
      · have : ip f (A.u.h (cyl t o)) = 1 := by
          rw [← H.norm_one t ht o]
          unfold ip
          rw [← Finset.sum_subset (Finset.subset_univ (cyl t o))]
          · exact Finset.sum_congr rfl fun y _ => (sq _).symm
          · intro y _ hy; change H.h (cyl t o) y * _ = 0; rw [H.supp t ht o y hy, zero_mul]
        beta_reduce
        rw [this]; exact one_pos
    · change H.h (cyl (0 + s) x₁) x₁ ≠ 0
      rw [zero_add, stdHaar_apply hb hs (self_mem_cyl s x₁)]
      have h1 := card_cyl_pos s x₁
      refine mul_ne_zero (Real.sqrt_pos.2 (by positivity)).ne' ?_
      by_cases h0 : s = 0 <;> simp [dig, hs, x₁, h0, rho]
  -- outside the support of `f` the maximal function vanishes
  have hmax : ∀ Q : Finset (Pt b n), ∀ y, y ∉ cyl t o → locMax Q f y ≤ 0 := by
    intro Q y hy
    refine locMax_le le_rfl fun R hR hyR _ => ?_
    obtain ⟨i, _, z, rfl⟩ := mem_allCubes.1 hR
    have : ∑ v ∈ cyl i z, f v = 0 := by
      by_cases hd : ∃ v ∈ cyl i z, v ∈ cyl t o
      · obtain ⟨v, h1, h2⟩ := hd
        have hit : i ≤ t := by
          by_contra hc
          refine hy ?_
          rw [← cyl_eq h2]
          exact cyl_anti (not_le.1 hc).le v (by rw [cyl_eq h1]; exact hyR)
        have hsub : cyl t o ⊆ cyl i z := by rw [← cyl_eq h1, ← cyl_eq h2]; exact cyl_anti hit v
        rw [← Finset.sum_subset hsub fun v _ hv => H.supp t ht o v hv]
        exact H.mean_zero t ht o
      · push_neg at hd
        exact Finset.sum_eq_zero fun v hv => H.supp t ht o v (hd v hv)
    rw [mean_eq, this, zero_div, abs_zero]
  have hterm : ∀ Q ∈ S, (if x₁ ∈ Q then pct r Q (locMax Q f) else 0) ≤ 0 := by
    intro Q hQ
    split_ifs with hx
    swap
    · exact le_rfl
    obtain ⟨j, hj, z, rfl⟩ := mem_allCubes.1 (hS hQ)
    rcases le_or_gt 1 r with hr1 | hr1
    · have : {l : ℝ | (((cyl j z).filter fun x => l < locMax (cyl j z) f x).card : ℝ)
          ≤ r * (cyl j z).card} = Set.univ := by
        refine Set.eq_univ_of_forall fun l => ?_
        have h1 : (((cyl j z).filter fun x => l < locMax (cyl j z) f x).card : ℝ) ≤ (cyl j z).card := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        have h2 := card_cyl_pos j z
        simp only [Set.mem_setOf_eq]; nlinarith
      rw [pct, this, Real.sInf_univ]
    have ht1 : 1 ≤ t := by
      by_contra hc
      rw [show t = 0 by omega, pow_zero, div_one] at hr
      linarith
    refine pct_le hr1 ⟨z, self_mem_cyl j z⟩ (fun x _ => locMax_nonneg _ _ _) ?_
    have hsub : ((cyl j z).filter fun x => 0 < locMax (cyl j z) f x) ⊆ cyl t o := by
      intro y hy
      by_contra hc
      exact absurd (mem_filter.1 hy).2 (not_lt.2 (hmax _ y hc))
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · have h1 : (((cyl 0 z).filter fun x => 0 < locMax (cyl 0 z) f x).card : ℝ) ≤ (cyl t o).card := by
        exact_mod_cast Finset.card_le_card hsub
      refine h1.trans ?_
      rw [card_cyl ht.le, card_cyl (Nat.zero_le n), Nat.sub_zero]
      push_cast
      have h2 : (b : ℝ) ^ n = b ^ t * b ^ (n - t) := by rw [← pow_add]; congr 1; omega
      calc (b : ℝ) ^ (n - t) = 1 / b ^ t * b ^ n := by rw [h2]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hr (by positivity)
    · have : ((cyl j z).filter fun x => 0 < locMax (cyl j z) f x) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
        have h1 := mem_cyl.1 (hsub hy) ⟨0, by omega⟩ (show 0 < t by omega)
        have h2 := mem_filter.1 hy
        rw [← cyl_eq hx] at h2
        have h3 := mem_cyl.1 h2.1 ⟨0, by omega⟩ (by simpa using hj1)
        rw [h1] at h3
        simp [o, x₁] at h3
      rw [this]; simp; positivity
  have h1 := (hdom x₁).trans (mul_nonpos_of_nonneg_of_nonpos hC (Finset.sum_nonpos hterm))
  exact hne (abs_nonpos_iff.1 h1)

/-- The random walk with steps `δ`. -/
def walk (δ : ℝ) (m : ℕ) (x : Pt 2 n) : ℝ := ∑ i ∈ range m, δ * rho (dig i x)

theorem loc_walk (δ : ℝ) (m : ℕ) : Loc m (walk (n := n) δ m) := fun x y hy =>
  Finset.sum_congr rfl fun i hi => by
    have := loc_rho i x y (cyl_anti (Finset.mem_range.1 hi) x hy)
    simp only at this
    rw [this]

theorem rho_sq (k : ℕ) (x : Pt 2 n) : rho (dig k x) ^ 2 = 1 := by
  have : dig k x < 2 := by
    unfold dig; split_ifs
    · exact (x _).isLt
    · norm_num
  interval_cases dig k x <;> norm_num [rho]

theorem sum_walk_sq (δ : ℝ) {q m : ℕ} (hq : q ≤ m) (hm : m ≤ n) (x : Pt 2 n) :
    ∑ y ∈ cyl q x, walk δ m y ^ 2 = (walk δ q x ^ 2 + δ ^ 2 * (m - q)) * (cyl q x).card := by
  induction m, hq using Nat.le_induction with
  | base =>
    rw [Finset.sum_congr rfl fun y hy => by rw [loc_walk δ q x y hy], Finset.sum_const, nsmul_eq_mul]
    ring
  | succ m hq ih =>
    have e : ∀ y : Pt 2 n, walk δ (m + 1) y ^ 2
        = walk δ m y ^ 2 + 2 * δ * (walk δ m y * rho (dig m y)) + δ ^ 2 := by
      intro y
      have h1 : walk δ (m + 1) y = walk δ m y + δ * rho (dig m y) := Finset.sum_range_succ _ _
      have h2 := rho_sq m y
      rw [h1]; linear_combination δ ^ 2 * h2
    simp only [e, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, sum_loc_mul_rho le_rfl hq (by omega) x (loc_walk δ m), ih (by omega),
      Finset.sum_const, nsmul_eq_mul]
    push_cast; ring

/-- The test function: the walk, stopped at zero with probability one half after `s` steps. -/
def testF (δ : ℝ) (s : ℕ) (x : Pt 2 n) : ℝ := walk δ s x * (1 - rho (dig s x))

theorem sum_testF_sq (δ : ℝ) {q s : ℕ} (hq : q ≤ s) (hs : s < n) (x : Pt 2 n) :
    ∑ y ∈ cyl q x, testF δ s y ^ 2 = 2 * (walk δ q x ^ 2 + δ ^ 2 * (s - q)) * (cyl q x).card := by
  have e : ∀ y : Pt 2 n, testF δ s y ^ 2
      = 2 * walk δ s y ^ 2 - 2 * (walk δ s y ^ 2 * rho (dig s y)) := by
    intro y
    have h2 := rho_sq s y
    unfold testF; linear_combination walk δ s y ^ 2 * h2
  simp only [e, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_walk_sq δ hq hs.le,
    sum_loc_mul_rho le_rfl hq hs x (a := fun y => walk δ s y ^ 2)
      (fun u v hv => by simp only [loc_walk δ s u v hv])]
  ring

theorem sum_testF_mul_rho (δ : ℝ) {k s : ℕ} (hk : k < s) (hs : s < n) (x : Pt 2 n) :
    ∑ y ∈ cyl k x, testF δ s y * rho (dig k y) = δ * (cyl k x).card := by
  have e : ∀ y : Pt 2 n, testF δ s y * rho (dig k y)
      = walk δ s y * rho (dig k y) - (walk δ s y * rho (dig k y)) * rho (dig s y) := by
    intro y; unfold testF; ring
  have hl : Loc s fun y : Pt 2 n => walk δ s y * rho (dig k y) := fun u v hv => by
    have h1 := (loc_rho (b := 2) (n := n) k).mono (show k + 1 ≤ s by omega) u v hv
    simp only at h1 ⊢
    rw [loc_walk δ s u v hv, h1]
  simp only [e, Finset.sum_sub_distrib]
  rw [sum_loc_mul_rho le_rfl hk.le hs x hl, sub_zero]
  have e2 : ∀ y : Pt 2 n, walk δ s y * rho (dig k y)
      = ∑ i ∈ range s, δ * (rho (dig i y) * rho (dig k y)) := by
    intro y; unfold walk; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e2]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hk)]
  · rw [← Finset.mul_sum, Finset.sum_congr rfl fun y _ => by rw [← sq, rho_sq], Finset.sum_const,
      nsmul_one]
  · intro i hi hik
    have hi := Finset.mem_range.1 hi
    rw [← Finset.mul_sum]
    rcases lt_or_gt_of_ne hik with h | h
    · rw [sum_loc_mul_rho le_rfl le_rfl (by omega) x ((loc_rho i).mono h), mul_zero]
    · simp only [mul_comm (rho (dig i _))]
      rw [sum_loc_mul_rho le_rfl h.le (by omega) x ((loc_rho k).mono h), mul_zero]

/-- The shift of the test function. -/
theorem shift_testF (δ : ℝ) (s : ℕ) (hs : 1 ≤ s) (x : Pt 2 (2 * s)) :
    shift (maxShift le_rfl (2 * s) s 0).toShiftData (testF δ s) x = ∑ k ∈ range s, δ * rho (dig (k + s) x) := by
  have hsc : scales (2 * s) s 0 = s := by unfold scales; rw [Nat.max_eq_left (Nat.zero_le s)]; omega
  unfold shift slice
  rw [hsc]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  rw [sliceC_eq _ (by omega)]
  have hR := card_cyl_pos k x
  have hS := card_cyl_pos (k + s) x
  have hcoef : ip (testF δ s) ((stdHaar le_rfl : HaarSystem 2 (2 * s)).h (cyl k x))
      = δ * √(cyl k x).card := by
    unfold ip
    rw [← Finset.sum_subset (Finset.subset_univ (cyl k x)) fun y _ hy => by
      rw [HaarSystem.supp _ k (by omega) x y hy, mul_zero]]
    rw [Finset.sum_congr rfl fun y hy => by rw [stdHaar_apply le_rfl (by omega) hy, mul_left_comm],
      ← Finset.mul_sum, sum_testF_mul_rho δ hk (by omega) x]
    have : (((2 : ℕ) : ℝ) / (2 * (cyl k x).card)) = 1 / (cyl k x).card := by push_cast; field_simp
    rw [this, Real.sqrt_div zero_le_one, Real.sqrt_one]
    have h1 := Real.mul_self_sqrt hR.le
    have h2 := Real.sqrt_pos.2 hR
    field_simp
    linear_combination -δ * h1
  have hout : outC (maxShift le_rfl (2 * s) s 0).toShiftData k
      (fun T => ip (testF δ s) ((maxShift le_rfl (2 * s) s 0).u.h T)) x
      = √(cyl (k + s) x).card * δ := by
    unfold outC
    have hmem : cyl k x ∈ (cubes 2 (2 * s) (k + 0)).filter (· ⊆ cyl k x) :=
      mem_filter.2 ⟨by rw [add_zero]; exact cyl_mem_cubes k x, Finset.Subset.refl _⟩
    rw [Finset.sum_eq_single_of_mem (cyl k x) hmem]
    · change √((cyl k x).card : ℝ) * √((cyl (k + s) x).card : ℝ) / ((cyl k x).card : ℝ) *
        ip (testF δ s) ((stdHaar le_rfl : HaarSystem 2 (2 * s)).h (cyl k x)) = _
      rw [hcoef]
      have h1 := Real.mul_self_sqrt hR.le
      field_simp
      linear_combination δ * h1
    · intro T hT hne
      obtain ⟨hT1, hT2⟩ := mem_filter.1 hT
      obtain ⟨y, rfl⟩ := mem_cubes.1 hT1
      exact absurd (cyl_eq (hT2 (self_mem_cyl _ y))) hne
  rw [hout]
  change _ * (stdHaar le_rfl : HaarSystem 2 (2 * s)).h (cyl (k + s) x) x = _
  rw [stdHaar_apply le_rfl (by omega) (self_mem_cyl _ x)]
  have : (((2 : ℕ) : ℝ) / (2 * (cyl (k + s) x).card)) = 1 / (cyl (k + s) x).card := by
    push_cast; field_simp
  rw [this, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have h2 := Real.sqrt_pos.2 hS
  field_simp

/-- **The constant must grow like `√s`.**  For every `s ≥ 1` there is a shift of complexity `(0, s)` on a
binary tree such that every cancellative sparse domination with percentile `r` and sparseness `η` has a constant at
least `(3 / 16) η √r √s`. -/
theorem sqrt_necessary (s : ℕ) (hs : 1 ≤ s) :
    ∃ A : Shift 2 (2 * s) s 0, ∀ (η r C : ℝ), 0 < η → 0 < r → r < 1 → 0 ≤ C →
      (∀ f : Pt 2 (2 * s) → ℝ, ∃ S : Finset (Finset (Pt 2 (2 * s))), Sparse η S ∧
        ∀ x, |shift A.toShiftData f x| ≤ C * ∑ Q ∈ S, if x ∈ Q then pct r Q (locMax Q f) else 0) →
      3 / 16 * η * √r * √s ≤ C := by
  classical
  refine ⟨maxShift le_rfl (2 * s) s 0, fun η r C hη hr hr1 hC hdom => ?_⟩
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hrs := Real.sqrt_pos.2 hs0
  have hrr := Real.sqrt_pos.2 hr
  set δ : ℝ := 1 / (2 * √s) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ2 : δ ^ 2 * s = 1 / 4 := by
    rw [hδ, div_pow, mul_pow, Real.sq_sqrt hs0.le]; field_simp; norm_num
  have hδs : δ * s = √s / 2 := by
    rw [hδ]; have := Real.mul_self_sqrt hs0.le; field_simp; linear_combination -this
  obtain ⟨S, hS, hd⟩ := hdom (testF δ s)
  let o : Pt 2 (2 * s) := fun _ => 0
  let X : Finset (Pt 2 (2 * s)) := cyl 0 o
  have hXpos := card_cyl_pos 0 o
  let bad := X.filter fun y => ∃ k, 0 ≤ k ∧ k ≤ 2 * s ∧ 1 ≤ mean (cyl k y) fun v => walk δ s v ^ 2
  have hbad : (bad.card : ℝ) ≤ X.card / 4 := by
    have h1 := weak_type_le (q := 0) o (F := fun v => walk δ s v ^ 2) (fun _ => sq_nonneg _) (c := 1)
    rw [sum_walk_sq δ (Nat.zero_le s) (by omega), one_mul] at h1
    have h0 : walk δ 0 o = 0 := by simp [walk]
    rw [h0, Nat.cast_zero, sub_zero, hδ2] at h1
    refine h1.trans_eq ?_
    change _ * (X.card : ℝ) = _; ring
  -- the estimate at good points
  have hgood : ∀ y ∈ X \ bad, √s / 2 ≤ C * ∑ Q ∈ S, if y ∈ Q then 2 / √r else 0 := by
    intro y hy
    obtain ⟨hyX, hyb⟩ := Finset.mem_sdiff.1 hy
    have hw : ∀ j ≤ s, walk δ j y ^ 2 ≤ 1 := by
      intro j hj
      by_contra hc
      have hc := not_le.1 hc
      refine hyb (mem_filter.2 ⟨hyX, j, Nat.zero_le j, by omega, ?_⟩)
      rw [mean_eq, sum_walk_sq δ hj (by omega), mul_div_assoc, div_self (card_cyl_pos j y).ne', mul_one]
      have : 0 ≤ δ ^ 2 * ((s : ℝ) - j) :=
        mul_nonneg (sq_nonneg _) (sub_nonneg.2 (by exact_mod_cast hj))
      linarith
    let x : Pt 2 (2 * s) := fun i => if i.val < s then y i else 0
    have hxy : x ∈ cyl s y := mem_cyl.2 fun i hi => if_pos hi
    have hdig : ∀ j, s ≤ j → dig j x = 0 := by
      intro j hj
      unfold dig
      split_ifs
      · simp [x, Nat.not_lt.2 hj]
      · rfl
    have h1 : shift (maxShift le_rfl (2 * s) s 0).toShiftData (testF δ s) x = √s / 2 := by
      rw [shift_testF δ s hs x, Finset.sum_congr rfl fun k _ => by rw [hdig (k + s) (by omega)],
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hδs]
      simp [rho]; ring
    have h2 := hd x
    rw [h1, abs_of_pos (by positivity)] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Q hQ => ?_) hC)
    have h2r : 0 ≤ 2 / √r := by positivity
    by_cases hxQ : x ∈ Q
    swap
    · rw [if_neg hxQ]; split_ifs
      · exact h2r
      · exact le_rfl
    rw [if_pos hxQ]
    obtain ⟨j, hj, z, rfl⟩ := mem_allCubes.1 (hS.1 hQ)
    rw [← cyl_eq hxQ]
    have hne : (cyl j x).Nonempty := ⟨x, self_mem_cyl j x⟩
    rcases Nat.lt_or_ge s j with hsj | hjs
    · -- the test function vanishes on small cubes
      have h0 : ∀ v ∈ cyl j x, testF δ s v = 0 := by
        intro v hv
        have : dig s v = 0 := by rw [dig_eq (cyl_anti hsj x hv)]; exact hdig s le_rfl
        simp [testF, this, rho]
      have h3 : pct r (cyl j x) (locMax (cyl j x) (testF δ s)) ≤ 0 := by
        refine pct_le hr1 hne (fun _ _ => locMax_nonneg _ _ _) ?_
        rw [Finset.filter_eq_empty_iff.2]
        · simp; positivity
        · intro v _
          refine not_lt.2 (locMax_le le_rfl fun R _ _ hRQ => ?_)
          rw [mean_eq, Finset.sum_eq_zero fun u hu => h0 u (hRQ hu), zero_div, abs_zero]
      refine h3.trans ?_
      split_ifs
      · exact h2r
      · exact le_rfl
    · have hyj : y ∈ cyl j x := mem_cyl_comm.1 (cyl_anti hjs y hxy)
      rw [if_pos hyj]
      refine pct_le hr1 hne (fun _ _ => locMax_nonneg _ _ _) ?_
      have h4 := weak_type_le (q := j) x (F := fun v => testF δ s v ^ 2) (fun _ => sq_nonneg _)
        (c := 4 / r)
      have h5 : ∑ v ∈ cyl j x, testF δ s v ^ 2 ≤ 4 * (cyl j x).card := by
        rw [sum_testF_sq δ hjs (by omega)]
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have h6 : walk δ j x = walk δ j y := loc_walk δ j y x (cyl_anti hjs y hxy)
        rw [h6]
        have h7 := hw j hjs
        have h8 : δ ^ 2 * ((s : ℝ) - j) ≤ 1 / 4 := by
          rw [← hδ2]
          exact mul_le_mul_of_nonneg_left (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)
            (sq_nonneg _)
        linarith
      have h9 : ((cyl j x).filter fun v => 2 / √r < locMax (cyl j x) (testF δ s) v).card
          ≤ ((cyl j x).filter fun v => ∃ k, j ≤ k ∧ k ≤ 2 * s ∧
            4 / r ≤ mean (cyl k v) fun u => testF δ s u ^ 2).card := by
        refine Finset.card_le_card fun v hv => ?_
        obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
        refine mem_filter.2 ⟨hv1, ?_⟩
        by_contra hc
        push_neg at hc
        refine absurd hv2 (not_lt.2 (locMax_le h2r fun R hR hvR hRQ => ?_))
        obtain ⟨k, hk, u, rfl⟩ := mem_allCubes.1 hR
        rw [← cyl_eq hvR] at hRQ ⊢
        have hle : mean (cyl k v) (fun u => testF δ s u ^ 2) ≤ 4 / r := by
          rcases Nat.lt_or_ge k j with hkj | hkj
          · -- then both cubes coincide in size only if `k = j`
            have e1 := Finset.card_le_card hRQ
            rw [card_cyl hk, card_cyl hj] at e1
            have := (Nat.pow_le_pow_iff_right (le_refl 2)).1 e1
            omega
          · exact (hc k hkj hk).le
        have h10 := (wmean_sq_le (one_pos' (b := 2) (n := 2 * s)) k v (testF δ s)).trans hle
        have h11 := Real.abs_le_sqrt h10
        rwa [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)] at h11
      have h12 := h4.trans h5
      rw [div_mul_eq_mul_div, div_le_iff₀ hr] at h12
      have h13 : (((cyl j x).filter fun v => 2 / √r < locMax (cyl j x) (testF δ s) v).card : ℝ) ≤ _ :=
        Nat.cast_le.2 h9
      linarith
  -- average over the good points
  have hsum : ∑ y ∈ X, ∑ Q ∈ S, (if y ∈ Q then 2 / √r else 0) = 2 / √r * ∑ Q ∈ S, (Q.card : ℝ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 3
    change (cyl 0 o).filter (· ∈ Q) = Q
    rw [cyl_zero]; ext; simp
  have hcar := hS.carleson X
  rw [Finset.filter_true_of_mem fun Q _ => by change Q ⊆ cyl 0 o; rw [cyl_zero]; exact subset_univ Q]
    at hcar
  have hsub : bad ⊆ X := filter_subset _ _
  have h1 : ((X \ bad).card : ℝ) * (√s / 2) ≤ C * (2 / √r * ∑ Q ∈ S, (Q.card : ℝ)) := by
    rw [← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum _ _ _ hgood).trans ?_
    rw [← Finset.mul_sum, ← hsum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      fun y _ _ => Finset.sum_nonneg fun Q _ => ?_) hC
    split_ifs <;> positivity
  have hXp : (0 : ℝ) < X.card := hXpos
  have h2 : 3 / 4 * (X.card : ℝ) ≤ (X \ bad).card := by
    rw [Finset.cast_card_sdiff hsub]; linarith
  have h3 : 3 / 4 * (X.card : ℝ) * (√s / 2) * η ≤ C * (2 / √r) * X.card := by
    calc _ ≤ ((X \ bad).card : ℝ) * (√s / 2) * η :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) hη.le
      _ ≤ C * (2 / √r * ∑ Q ∈ S, (Q.card : ℝ)) * η := mul_le_mul_of_nonneg_right h1 hη.le
      _ = C * (2 / √r) * (η * ∑ Q ∈ S, (Q.card : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcar (by positivity)
  have h4 : 3 / 4 * (√s / 2) * η ≤ C * (2 / √r) := by
    refine le_of_mul_le_mul_right ?_ hXp
    calc _ = 3 / 4 * (X.card : ℝ) * (√s / 2) * η := by ring
      _ ≤ _ := h3
  rw [show C * (2 / √r) = C * 2 / √r by ring, le_div_iff₀ hrr] at h4
  linarith

/-- The leftmost point. -/
def zeroPt (n : ℕ) : Pt 2 n := fun _ => 0

open Classical in
/-- The shift of complexity `(0, s)` with a single non-zero coefficient, equal to one. -/
noncomputable def oneShift (s : ℕ) : ShiftData 2 (s + 1) s 0 where
  u := stdHaar le_rfl
  v := stdHaar le_rfl
  α _ _ S := if S = cyl s (zeroPt (s + 1)) then 1 else 0

open Classical in
theorem oneShift_apply (s : ℕ) (f : Pt 2 (s + 1) → ℝ) (x : Pt 2 (s + 1)) :
    shift (oneShift s) f x = ip f ((stdHaar le_rfl : HaarSystem 2 (s + 1)).h (cyl 0 x)) *
      if cyl s x = cyl s (zeroPt (s + 1)) then
        (stdHaar le_rfl : HaarSystem 2 (s + 1)).h (cyl s x) x else 0 := by
  have hsc : scales (s + 1) s 0 = 1 := by unfold scales; rw [Nat.max_eq_left (Nat.zero_le s)]; omega
  unfold shift slice
  rw [hsc, Finset.sum_range_one, sliceC_eq _ (by omega)]
  have hout : outC (oneShift s) 0 (fun T => ip f ((oneShift s).u.h T)) x
      = (if cyl s x = cyl s (zeroPt (s + 1)) then
          1 else 0) *
        ip f ((stdHaar le_rfl : HaarSystem 2 (s + 1)).h (cyl 0 x)) := by
    unfold outC
    have hmem : cyl 0 x ∈ (cubes 2 (s + 1) (0 + 0)).filter (· ⊆ cyl 0 x) :=
      mem_filter.2 ⟨cyl_mem_cubes 0 x, Finset.Subset.refl _⟩
    rw [Finset.sum_eq_single_of_mem (cyl 0 x) hmem]
    · rw [zero_add]; rfl
    · intro T hT hne
      obtain ⟨y, rfl⟩ := mem_cubes.1 (mem_filter.1 hT).1
      exact absurd (by rw [add_zero, cyl_zero, cyl_zero]) hne
  rw [hout, zero_add]
  change _ * (stdHaar le_rfl : HaarSystem 2 (s + 1)).h (cyl s x) x = _
  split_ifs with h <;> simp

/-- **The normalisation of the coefficients cannot be replaced by the norm on `L²`.**  For every `s` there is
an operator with one Haar coefficient equal to one, thus a contraction on `L²`, such that every
cancellative sparse domination of it has a constant at least `2 ^ (s / 2) / (s + 2)`. -/
theorem normalisation_necessary (s : ℕ) :
    ∃ A : ShiftData 2 (s + 1) s 0,
      (∀ f : Pt 2 (s + 1) → ℝ, ∑ x, (shift A f x) ^ 2 ≤ ∑ x, f x ^ 2) ∧
      ∀ r C : ℝ, r < 1 → 0 ≤ C →
        (∀ f : Pt 2 (s + 1) → ℝ, ∃ S ⊆ allCubes 2 (s + 1), ∀ x,
          |shift A f x| ≤ C * ∑ Q ∈ S, if x ∈ Q then pct r Q (locMax Q f) else 0) →
        √2 ^ s ≤ C * (s + 2) := by
  classical
  set o := zeroPt (s + 1) with ho
  let H : HaarSystem 2 (s + 1) := stdHaar le_rfl
  refine ⟨oneShift s, fun f => ?_, fun r C hr hC hdom => ?_⟩
  · have e : ∀ x, (shift (oneShift s) f x) ^ 2
        = ip f (H.h (cyl 0 o)) ^ 2 * if x ∈ cyl s o then H.h (cyl s o) x ^ 2 else 0 := by
      intro x
      rw [oneShift_apply, cyl_zero, ← cyl_zero o, mul_pow]
      congr 1
      by_cases hx : x ∈ cyl s o
      · rw [if_pos (cyl_eq hx), if_pos hx, cyl_eq hx]
      · rw [if_neg fun h => hx (by rw [← h]; exact self_mem_cyl s x), if_neg hx]; norm_num
    rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.mul_sum, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, H.norm_one s (Nat.lt_succ_self s) o, mul_one]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq univ f (H.h (cyl 0 o))
    have h2 := H.norm_one 0 (Nat.succ_pos s) o
    rw [cyl_zero] at h2
    rw [cyl_zero] at h1 ⊢
    rwa [h2, mul_one] at h1
  · obtain ⟨S, hS, hd⟩ := hdom fun x => rho (dig 0 x)
    have h0 := hd o
    have hdig : ∀ k, dig k o = 0 := fun k => by unfold dig; split_ifs <;> simp [o, zeroPt]
    have hval : shift (oneShift s) (fun x => rho (dig 0 x)) o = √2 ^ s := by
      rw [oneShift_apply, if_pos rfl, stdHaar_apply le_rfl (Nat.lt_succ_self s) (self_mem_cyl s o), hdig]
      have hcs : (((2 : ℕ) : ℝ) / (2 * (cyl s o).card)) = 1 / 2 := by
        rw [card_cyl (Nat.le_succ s), show s.succ - s = 1 by omega]; norm_num
      have hip : ip (fun x => rho (dig 0 x)) (H.h (cyl 0 o)) = √2 ^ (s + 1) := by
        have hX := card_cyl_pos 0 o
        have h1 : ∀ x : Pt 2 (s + 1), rho (dig 0 x) * H.h (cyl 0 o) x = √(1 / (cyl 0 o).card) := by
          intro x
          rw [stdHaar_apply le_rfl (Nat.succ_pos s) (by rw [cyl_zero]; exact mem_univ x), mul_left_comm,
            ← sq, rho_sq, mul_one]
          congr 1; push_cast; field_simp
        unfold ip
        rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_const, nsmul_eq_mul, ← cyl_zero o,
          Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div, Real.div_sqrt,
          card_cyl (Nat.zero_le _), Nat.sub_zero]
        push_cast
        rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
          Real.mul_self_sqrt (by norm_num)]
      change ip _ (H.h (cyl 0 o)) * _ = _
      rw [hip, hcs, pow_succ]
      have h5 : √2 * √(1 / 2) = (1 : ℝ) := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      simp only [rho, ite_true, mul_one]
      rw [mul_assoc, h5, mul_one]
    rw [hval, abs_of_pos (by positivity)] at h0
    refine h0.trans (mul_le_mul_of_nonneg_left ?_ hC)
    have hone : ∀ Q ∈ S, (if o ∈ Q then pct r Q (locMax Q fun x => rho (dig 0 x)) else 0)
        ≤ if o ∈ Q then 1 else 0 := by
      intro Q _
      split_ifs with hoQ
      · refine pct_le hr ⟨o, hoQ⟩ (fun _ _ => locMax_nonneg _ _ _) ?_
        rw [Finset.filter_eq_empty_iff.2]
        · have hr0 : 0 ≤ r ∨ r < 0 := le_or_gt 0 r
          rcases hr0 with hr0 | hr0
          · simp; positivity
          · exfalso
            have hz := hd o
            have : ∀ P ∈ S, (if o ∈ P then pct r P (locMax P fun x => rho (dig 0 x)) else 0) ≤ 0 := by
              intro P hP
              split_ifs with hoP
              · have hPp : (0 : ℝ) < P.card := by exact_mod_cast Finset.card_pos.2 ⟨o, hoP⟩
                have : {l : ℝ | ((P.filter fun x => l < locMax P (fun x => rho (dig 0 x)) x).card : ℝ)
                    ≤ r * P.card} = ∅ := by
                  refine Set.eq_empty_of_forall_notMem fun l hl => ?_
                  have h1 : (0 : ℝ) ≤ _ := Nat.cast_nonneg
                    (P.filter fun x => l < locMax P (fun x => rho (dig 0 x)) x).card
                  have h2 := mul_neg_of_neg_of_pos hr0 hPp
                  exact absurd (h1.trans hl) (not_le.2 h2)
                rw [pct, this, Real.sInf_empty]
              · exact le_rfl
            rw [hval, abs_of_pos (by positivity)] at hz
            have h3 := mul_nonpos_of_nonneg_of_nonpos hC (Finset.sum_nonpos this)
            have h4 : (0 : ℝ) < √2 ^ s := by positivity
            linarith
        · intro x _
          refine not_lt.2 (locMax_le zero_le_one fun R hR _ _ => ?_)
          obtain ⟨k, _, y, rfl⟩ := mem_allCubes.1 hR
          refine (abs_wmean_le one_pos' _ _).trans ?_
          refine (wmean_mono one_pos' (g := fun _ => 1) fun v _ => ?_).trans_eq (wmean_const one_pos' k y 1)
          have := rho_sq 0 v
          exact (Real.abs_le_sqrt this.le).trans_eq Real.sqrt_one
      · exact le_rfl
    refine (Finset.sum_le_sum hone).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_one]
    have hsub : S.filter (o ∈ ·) ⊆ (range (s + 2)).image fun k => cyl k o := by
      intro Q hQ
      obtain ⟨h1, h2⟩ := mem_filter.1 hQ
      obtain ⟨k, hk, y, rfl⟩ := mem_allCubes.1 (hS h1)
      exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), cyl_eq h2⟩
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range] at this
    exact_mod_cast this

end SparseA2Haar
