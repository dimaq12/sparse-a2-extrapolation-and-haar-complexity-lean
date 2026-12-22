import SparseA2Haar.Maximal

/-!
# Quantitative Rubio de Francia extrapolation

The Rubio de Francia algorithm for the maximal operator of the tree and extrapolation from linear
bounds on `L²(w)` to bounds on `L^p(w)` with the power `max 1 (1 / (p - 1))`.
-/

open Finset

namespace SparseA2Haar

variable {b n : ℕ}

theorem wnorm_nonneg {p : ℝ} {w : Pt b n → ℝ} (hw : ∀ x, 0 < w x) (f : Pt b n → ℝ) :
    0 ≤ wnorm p w f :=
  Real.rpow_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw x).le) _

theorem wnorm_rpow {p : ℝ} (hp : 0 < p) {w : Pt b n → ℝ} (hw : ∀ x, 0 < w x) (f : Pt b n → ℝ) :
    wnorm p w f ^ p = ∑ x, |f x| ^ p * w x := by
  unfold wnorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun x _ =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw x).le), one_div_mul_cancel hp.ne', Real.rpow_one]

theorem wnorm_le_of {p : ℝ} (hp : 0 < p) {w : Pt b n → ℝ} (hw : ∀ x, 0 < w x) {f : Pt b n → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (h : ∑ x, |f x| ^ p * w x ≤ a ^ p) : wnorm p w f ≤ a := by
  rw [← wnorm_rpow hp hw] at h
  exact (Real.rpow_le_rpow_iff (wnorm_nonneg hw f) ha hp).1 h

theorem wnorm_mono {p : ℝ} (hp : 0 < p) {w : Pt b n → ℝ} (hw : ∀ x, 0 < w x) {f g : Pt b n → ℝ}
    (h : ∀ x, |f x| ≤ |g x|) : wnorm p w f ≤ wnorm p w g :=
  wnorm_le_of hp hw (wnorm_nonneg hw g) (by
    rw [wnorm_rpow hp hw]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) (h x) hp.le) (hw x).le)

theorem wnorm_const_mul {p : ℝ} (hp : 0 < p) {w : Pt b n → ℝ} (hw : ∀ x, 0 < w x) (c : ℝ)
    (f : Pt b n → ℝ) : wnorm p w (fun x => c * f x) = |c| * wnorm p w f := by
  have h0 : 0 ≤ ∑ x, |f x| ^ p * w x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw x).le
  unfold wnorm
  simp only [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_assoc]
  rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) h0,
    ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

theorem wnorm_add_le {p : ℝ} (hp : 1 ≤ p) {w : Pt b n → ℝ} (hw : ∀ x, 0 < w x) (f g : Pt b n → ℝ) :
    wnorm p w (fun x => f x + g x) ≤ wnorm p w f + wnorm p w g := by
  have hp0 : 0 < p := by linarith
  have h := Real.Lp_add_le univ (fun x => f x * w x ^ (1 / p)) (fun x => g x * w x ^ (1 / p)) hp
  have e : ∀ u : Pt b n → ℝ, ∀ x, |u x * w x ^ (1 / p)| ^ p = |u x| ^ p * w x := fun u x => by
    have h1 := Real.rpow_nonneg (hw x).le (1 / p)
    rw [abs_mul, abs_of_nonneg h1, Real.mul_rpow (abs_nonneg _) h1, ← Real.rpow_mul (hw x).le,
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  simp only [← add_mul] at h
  simp only [e f, e g, e fun x => f x + g x] at h
  exact h

/-- The class `A₁`: averages are controlled by values. -/
def A1 (u : Pt b n → ℝ) (L : ℝ) : Prop := ∀ k ≤ n, ∀ x, mean (cyl k x) u ≤ L * u x

/-- The iterates of the maximal operator. -/
noncomputable def maxIter (h : Pt b n → ℝ) : ℕ → Pt b n → ℝ
  | 0 => h
  | k + 1 => dmax (fun _ => 1) (maxIter h k)

/-- The Rubio de Francia algorithm `∑ M^k h / (2B)^k`. -/
noncomputable def rubio (B : ℝ) (h : Pt b n → ℝ) (x : Pt b n) : ℝ :=
  ∑' k, maxIter h k x / (2 * B) ^ k

/-- **The Rubio de Francia algorithm.**  If the maximal operator is bounded by `B` on `L^p(w)`, then `R h`
majorises `h`, has norm at most twice that of `h`, and lies in `A₁` with constant `2B`. -/
theorem rubio_spec {p : ℝ} (hp : 1 < p) {w : Pt b n → ℝ} (hw : ∀ x, 0 < w x) {B : ℝ} (hB : 0 < B)
    (hM : ∀ f : Pt b n → ℝ, wnorm p w (dmax (fun _ => 1) f) ≤ B * wnorm p w f)
    {h : Pt b n → ℝ} (hh : ∀ x, 0 ≤ h x) :
    (∀ x, h x ≤ rubio B h x) ∧ wnorm p w (rubio B h) ≤ 2 * wnorm p w h ∧
      A1 (rubio B h) (2 * B) := by
  have hp0 : 0 < p := by linarith
  let a : ℕ → Pt b n → ℝ := fun k x => maxIter h k x / (2 * B) ^ k
  have hI : ∀ k x, 0 ≤ maxIter h k x := fun k x => by
    cases k with
    | zero => exact hh x
    | succ k => exact dmax_nonneg one_pos' _ x
  have ha : ∀ k x, 0 ≤ a k x := fun k x => div_nonneg (hI k x) (by positivity)
  have hnorm : ∀ k, wnorm p w (maxIter h k) ≤ B ^ k * wnorm p w h := fun k => by
    induction k with
    | zero => simp [maxIter]
    | succ k ih =>
      calc _ ≤ B * wnorm p w (maxIter h k) := hM _
        _ ≤ B * (B ^ k * wnorm p w h) := mul_le_mul_of_nonneg_left ih hB.le
        _ = _ := by ring
  have hanorm : ∀ k, wnorm p w (a k) ≤ (1 / 2) ^ k * wnorm p w h := fun k => by
    have e : a k = fun x => (1 / (2 * B) ^ k) * maxIter h k x := by funext x; simp only [a]; ring
    rw [e, wnorm_const_mul hp0 hw, abs_of_nonneg (by positivity)]
    calc _ ≤ 1 / (2 * B) ^ k * (B ^ k * wnorm p w h) :=
          mul_le_mul_of_nonneg_left (hnorm k) (by positivity)
      _ = _ := by rw [mul_pow, one_div_pow]; field_simp
  have hsum : ∀ x, Summable fun k => a k x := fun x => by
    have hwp := Real.rpow_pos_of_pos (hw x) (1 / p)
    refine Summable.of_nonneg_of_le (fun k => ha k x) (fun k => ?_)
      ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_right
        (wnorm p w h / w x ^ (1 / p)))
    have h1 : a k x * w x ^ (1 / p) ≤ wnorm p w (a k) := by
      have h2 : |a k x| ^ p * w x ≤ ∑ y, |a k y| ^ p * w y :=
        Finset.single_le_sum (f := fun y => |a k y| ^ p * w y)
          (fun y _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw y).le) (mem_univ x)
      have h3 := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw x).le) h2
        (one_div_nonneg.2 hp0.le)
      rwa [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (hw x).le, ← Real.rpow_mul (abs_nonneg _),
        mul_one_div_cancel hp0.ne', Real.rpow_one, abs_of_nonneg (ha k x)] at h3
    rw [← mul_div_assoc, le_div_iff₀ hwp]
    exact h1.trans (hanorm k)
  refine ⟨fun x => ?_, ?_, ?_⟩
  · have := (hsum x).sum_le_tsum {0} fun k _ => ha k x
    simpa [a, maxIter, rubio] using this
  · have hpart : ∀ N, wnorm p w (fun x => ∑ k ∈ range N, a k x) ≤ 2 * wnorm p w h := by
      intro N
      have h1 : wnorm p w (fun x => ∑ k ∈ range N, a k x)
          ≤ (∑ k ∈ range N, (1 / 2 : ℝ) ^ k) * wnorm p w h := by
        induction N with
        | zero => simp [wnorm, Real.zero_rpow hp0.ne', Real.zero_rpow (inv_ne_zero hp0.ne')]
        | succ N ih =>
          simp only [Finset.sum_range_succ, add_mul]
          exact (wnorm_add_le hp.le hw _ _).trans (add_le_add ih (hanorm N))
      have h2 : ∑ k ∈ range N, (1 / 2 : ℝ) ^ k ≤ 2 := by
        have := (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).sum_le_tsum
          (range N) fun k _ => by positivity
        rwa [tsum_geometric_of_lt_one (by norm_num) (by norm_num),
          show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num] at this
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (wnorm_nonneg hw h))
    have hlim : Filter.Tendsto (fun N => wnorm p w fun x => ∑ k ∈ range N, a k x) Filter.atTop
        (nhds (wnorm p w (rubio B h))) := by
      unfold wnorm
      refine Filter.Tendsto.rpow_const (tendsto_finsetSum _ fun x _ => ?_)
        (Or.inr (one_div_nonneg.2 hp0.le))
      refine Filter.Tendsto.mul_const _ ?_
      exact ((hsum x).hasSum.tendsto_sum_nat.abs).rpow_const (Or.inr hp0.le)
    exact le_of_tendsto hlim (Filter.Eventually.of_forall hpart)
  · intro k hk x
    have h1 : mean (cyl k x) (rubio B h) = ∑' j, mean (cyl k x) (a j) := by
      have : HasSum (fun j => mean (cyl k x) (a j)) (mean (cyl k x) (rubio B h)) := by
        simp only [mean_eq]
        exact (hasSum_sum fun y _ => (hsum y).hasSum).div_const _
      exact this.tsum_eq.symm
    have h2 : ∀ j, mean (cyl k x) (a j) ≤ 2 * B * a (j + 1) x := by
      intro j
      have e : mean (cyl k x) (a j) = 1 / (2 * B) ^ j * mean (cyl k x) (maxIter h j) := by
        unfold mean
        rw [← wmean_const_mul]; exact wmean_congr fun y _ => by simp only [a]; ring
      have h3 : mean (cyl k x) (maxIter h j) ≤ maxIter h (j + 1) x := by
        have := le_dmax (fun _ => (1 : ℝ)) (maxIter h j) hk x
        simp only [abs_of_nonneg (hI j _)] at this
        exact this
      rw [e]
      calc _ ≤ 1 / (2 * B) ^ j * maxIter h (j + 1) x := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by simp only [a]; field_simp; ring
    have hs1 : Summable fun j => 2 * B * a (j + 1) x := ((summable_nat_add_iff 1).2 (hsum x)).mul_left _
    have hs2 : Summable fun j => mean (cyl k x) (a j) :=
      Summable.of_nonneg_of_le (fun j => wmean_nonneg one_pos' fun y _ => ha j y) h2 hs1
    rw [h1]
    calc _ ≤ ∑' j, 2 * B * a (j + 1) x := hs2.tsum_le_tsum h2 hs1
      _ = 2 * B * ∑' j, a (j + 1) x := tsum_mul_left
      _ ≤ 2 * B * ∑' j, a j x := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [(hsum x).tsum_eq_zero_add]
          linarith [ha 0 x]

/-- The geometric mean of two averages. -/
theorem mean_geom_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {u v : Pt b n → ℝ} (hu : ∀ x, 0 < u x)
    (hv : ∀ x, 0 < v x) (k : ℕ) (x : Pt b n) :
    mean (cyl k x) (fun y => u y ^ θ * v y ^ (1 - θ))
      ≤ mean (cyl k x) u ^ θ * mean (cyl k x) v ^ (1 - θ) := by
  have hU := mean_pos hu k x
  have hV := mean_pos hv k x
  set U := mean (cyl k x) u
  set V := mean (cyl k x) v
  have hUθ := Real.rpow_pos_of_pos hU θ
  have hVθ := Real.rpow_pos_of_pos hV (1 - θ)
  have pw : ∀ y, u y ^ θ * v y ^ (1 - θ)
      ≤ (U ^ θ * V ^ (1 - θ) * (θ / U)) * u y + (U ^ θ * V ^ (1 - θ) * ((1 - θ) / V)) * v y := by
    intro y
    have := Real.geom_mean_le_arith_mean2_weighted h0 (sub_nonneg.2 h1) (div_nonneg (hu y).le hU.le)
      (div_nonneg (hv y).le hV.le) (by ring)
    rw [Real.div_rpow (hu y).le hU.le, Real.div_rpow (hv y).le hV.le, div_mul_div_comm,
      div_le_iff₀ (by positivity)] at this
    refine this.trans_eq (by ring)
  have := wmean_mono (one_pos' (b := b) (n := n)) (Q := cyl k x) fun y _ => pw y
  rw [wmean_add, wmean_const_mul, wmean_const_mul] at this
  refine this.trans_eq ?_
  change _ * U + _ * V = _
  field_simp; ring

theorem apc_two_le [Nonempty (Pt b n)] {W : Pt b n → ℝ} {a : ℝ}
    (h : ∀ k ≤ n, ∀ x : Pt b n, mean (cyl k x) W * mean (cyl k x) (fun y => (W y)⁻¹) ≤ a) :
    apc 2 W ≤ a := by
  refine apc_le fun k hk x => ?_
  have e : (fun y => W y ^ (-(1 / ((2 : ℝ) - 1)))) = fun y => (W y)⁻¹ := by
    funext y; norm_num [Real.rpow_neg_one]
  rw [e, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  exact h k hk x

/-- The auxiliary weight for `p < 2`. -/
theorem apc_mul_rpow [Nonempty (Pt b n)] {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) {w u : Pt b n → ℝ}
    (hw : ∀ x, 0 < w x) (hu : ∀ x, 0 < u x) {L : ℝ} (hL : 0 < L) (hA : A1 u L) :
    apc 2 (fun x => w x * u x ^ (p - 2)) ≤ apc p w * L ^ (2 - p) := by
  have hp1 : 0 < p - 1 := by linarith
  refine apc_two_le fun k hk x => ?_
  let σ : Pt b n → ℝ := fun y => w y ^ (-(1 / (p - 1)))
  have hσ : ∀ x, 0 < σ x := fun x => Real.rpow_pos_of_pos (hw x) _
  have hm := mean_pos hu k x
  set m := mean (cyl k x) u with hmdef
  have hmL : 0 < m / L := div_pos hm hL
  have h1 : mean (cyl k x) (fun y => w y * u y ^ (p - 2)) ≤ (m / L) ^ (p - 2) * mean (cyl k x) w := by
    unfold mean
    rw [← wmean_const_mul]
    refine wmean_mono one_pos' fun y hy => ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hw y).le
    refine Real.rpow_le_rpow_of_nonpos hmL ?_ (by linarith)
    rw [div_le_iff₀ hL, hmdef, ← cyl_eq hy, mul_comm]
    exact hA k hk y
  have h2 : mean (cyl k x) (fun y => (w y * u y ^ (p - 2))⁻¹)
      ≤ mean (cyl k x) σ ^ (p - 1) * m ^ (2 - p) := by
    have := mean_geom_le hp1.le (by linarith) hσ hu k x
    rw [show 1 - (p - 1) = 2 - p by ring] at this
    refine le_trans (le_of_eq (wmean_congr fun y _ => ?_)) this
    simp only [σ]
    rw [mul_inv, ← Real.rpow_neg (hu y).le, neg_sub, ← Real.rpow_mul (hw y).le, neg_mul,
      one_div_mul_cancel hp1.ne', Real.rpow_neg_one]
  have h3 := le_apc p w hk x
  have hw0 := mean_pos hw k x
  have hσ0 := Real.rpow_pos_of_pos (mean_pos hσ k x) (p - 1)
  have e : (m / L) ^ (p - 2) * m ^ (2 - p) = L ^ (2 - p) := by
    rw [show p - 2 = -(2 - p) by ring, Real.rpow_neg hmL.le, ← Real.inv_rpow hmL.le,
      ← Real.mul_rpow (inv_nonneg.2 hmL.le) hm.le]
    congr 1; field_simp
  calc _ ≤ ((m / L) ^ (p - 2) * mean (cyl k x) w) * (mean (cyl k x) σ ^ (p - 1) * m ^ (2 - p)) := by
        refine mul_le_mul h1 h2 (wmean_nonneg one_pos' fun y _ => ?_) ?_
        · exact inv_nonneg.2 (mul_nonneg (hw y).le (Real.rpow_nonneg (hu y).le _))
        · exact mul_nonneg (Real.rpow_nonneg hmL.le _) hw0.le
    _ = (mean (cyl k x) w * mean (cyl k x) σ ^ (p - 1)) * ((m / L) ^ (p - 2) * m ^ (2 - p)) := by ring
    _ ≤ _ := by rw [e]; exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hL.le _)

/-- The auxiliary weight for `p > 2`. -/
theorem apc_geom [Nonempty (Pt b n)] {p : ℝ} (hp : 2 ≤ p) {w u : Pt b n → ℝ}
    (hw : ∀ x, 0 < w x) (hu : ∀ x, 0 < u x) {L : ℝ} (hL : 0 < L) (hA : A1 u L) :
    apc 2 (fun x => u x ^ ((p - 2) / (p - 1)) * w x ^ (1 / (p - 1)))
      ≤ L ^ ((p - 2) / (p - 1)) * apc p w ^ (1 / (p - 1)) := by
  have hp1 : 0 < p - 1 := by linarith
  set θ := (p - 2) / (p - 1) with hθ
  have h0 : 0 ≤ θ := div_nonneg (by linarith) hp1.le
  have h1' : 1 - θ = 1 / (p - 1) := by rw [hθ]; field_simp; ring
  have h1 : θ ≤ 1 := by have := one_div_pos.2 hp1; linarith
  refine apc_two_le fun k hk x => ?_
  let σ : Pt b n → ℝ := fun y => w y ^ (-(1 / (p - 1)))
  have hσ : ∀ x, 0 < σ x := fun x => Real.rpow_pos_of_pos (hw x) _
  have hm := mean_pos hu k x
  have hw0 := mean_pos hw k x
  have hs0 := mean_pos hσ k x
  set m := mean (cyl k x) u with hmdef
  have hmL : 0 < m / L := div_pos hm hL
  have a1 : mean (cyl k x) (fun y => u y ^ θ * w y ^ (1 / (p - 1)))
      ≤ m ^ θ * mean (cyl k x) w ^ (1 / (p - 1)) := by
    have := mean_geom_le h0 h1 hu hw k x
    rwa [h1'] at this
  have a2 : mean (cyl k x) (fun y => (u y ^ θ * w y ^ (1 / (p - 1)))⁻¹)
      ≤ (m / L) ^ (-θ) * mean (cyl k x) σ := by
    unfold mean
    rw [← wmean_const_mul]
    refine wmean_mono one_pos' fun y hy => ?_
    rw [mul_inv, ← Real.rpow_neg (hu y).le, ← Real.rpow_neg (hw y).le]
    refine mul_le_mul_of_nonneg_right ?_ (hσ y).le
    refine Real.rpow_le_rpow_of_nonpos hmL ?_ (by linarith)
    rw [div_le_iff₀ hL, hmdef, ← cyl_eq hy, mul_comm]
    exact hA k hk y
  have h3 := Real.rpow_le_rpow (mul_nonneg hw0.le (Real.rpow_nonneg hs0.le _)) (le_apc p w hk x)
    (one_div_nonneg.2 hp1.le)
  rw [Real.mul_rpow hw0.le (Real.rpow_nonneg hs0.le _), ← Real.rpow_mul hs0.le,
    mul_one_div_cancel hp1.ne', Real.rpow_one] at h3
  have e : m ^ θ * (m / L) ^ (-θ) = L ^ θ := by
    rw [Real.rpow_neg hmL.le, ← Real.inv_rpow hmL.le, ← Real.mul_rpow hm.le (inv_nonneg.2 hmL.le)]
    congr 1; field_simp
  calc _ ≤ (m ^ θ * mean (cyl k x) w ^ (1 / (p - 1))) * ((m / L) ^ (-θ) * mean (cyl k x) σ) := by
        refine mul_le_mul a1 a2 (wmean_nonneg one_pos' fun y _ => ?_) ?_
        · exact inv_nonneg.2 (mul_nonneg (Real.rpow_nonneg (hu y).le _) (Real.rpow_nonneg (hw y).le _))
        · exact mul_nonneg (Real.rpow_nonneg hm.le _) (Real.rpow_nonneg hw0.le _)
    _ = (m ^ θ * (m / L) ^ (-θ)) * (mean (cyl k x) w ^ (1 / (p - 1)) * mean (cyl k x) σ) := by ring
    _ ≤ _ := by rw [e]; exact mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hL.le _)

/-- The constant of the extrapolation theorem. -/
noncomputable def extraConst (p : ℝ) : ℝ :=
  if p ≤ 2 then 2 ^ (1 - p / 2) * (2 * maxConst p) ^ (2 - p)
  else 2 ^ ((p - 2) / (2 * (p - 1))) * (2 * maxConst (p / (p - 1))) ^ ((p - 2) / (p - 1))

theorem wnorm_dmax_le {p : ℝ} (hp : 1 < p) {w : Pt b n → ℝ} (hw : ∀ x, 0 < w x) (f : Pt b n → ℝ) :
    wnorm p w (dmax (fun _ => 1) f) ≤ maxConst p * apc p w ^ (1 / (p - 1)) * wnorm p w f := by
  have hp0 : 0 < p := by linarith
  rcases isEmpty_or_nonempty (Pt b n) with h | hne
  · simp [wnorm, Real.zero_rpow (inv_ne_zero hp0.ne')]
  have hK : 0 ≤ maxConst p * apc p w ^ (1 / (p - 1)) :=
    mul_nonneg (maxConst_pos hp).le (Real.rpow_nonneg (zero_le_one.trans (one_le_apc hp hw)) _)
  refine wnorm_le_of hp0 hw (mul_nonneg hK (wnorm_nonneg hw f)) ?_
  rw [Real.mul_rpow hK (wnorm_nonneg hw f), wnorm_rpow hp0 hw]
  refine le_trans (le_of_eq ?_) (dmax_weighted hp hw f)
  exact Finset.sum_congr rfl fun x _ => by rw [abs_of_nonneg (dmax_nonneg one_pos' f x)]

/-- Extrapolation for pairs of functions, `1 < p < 2`. -/
theorem extrapolation_low {p : ℝ} (hp : 1 < p) (hp2 : p < 2) {F G : Pt b n → ℝ} {N : ℝ} (hN : 0 ≤ N)
    (h : ∀ w : Pt b n → ℝ, (∀ x, 0 < w x) → wnorm 2 w F ≤ N * apc 2 w * wnorm 2 w G)
    {w : Pt b n → ℝ} (hw : ∀ x, 0 < w x) :
    wnorm p w F ≤ N * (2 ^ (1 - p / 2) * (2 * maxConst p) ^ (2 - p)) * apc p w ^ (1 / (p - 1))
      * wnorm p w G := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  rcases isEmpty_or_nonempty (Pt b n) with he | hne
  · simp [wnorm, Real.zero_rpow (inv_ne_zero hp0.ne')]
  set K := apc p w with hK
  have hK0 : 0 < K := zero_lt_one.trans_le (one_le_apc hp hw)
  have hc := maxConst_pos hp
  have hKp := Real.rpow_pos_of_pos hK0 (1 / (p - 1))
  by_cases hG : ∀ x, G x = 0
  · have h1 := h (fun _ => 1) one_pos'
    have h2 : wnorm 2 (fun _ => 1) G = 0 := by
      simp [wnorm, hG]
    rw [h2, mul_zero] at h1
    have h3 : ∑ x, |F x| ^ (2 : ℝ) * 1 = 0 := by
      rw [← wnorm_rpow (p := 2) (by norm_num) one_pos' F, le_antisymm h1 (wnorm_nonneg one_pos' F)]
      simp
    have h4 : ∀ x, F x = 0 := fun x => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => by positivity).1 h3 x (mem_univ x)
      simpa using this
    have h5 : wnorm p w F = 0 := by simp [wnorm, h4, Real.zero_rpow hp0.ne', Real.zero_rpow (inv_ne_zero hp0.ne')]
    rw [h5]
    have := wnorm_nonneg (p := p) hw G
    positivity
  push_neg at hG
  obtain ⟨x₀, hx₀⟩ := hG
  set B := maxConst p * K ^ (1 / (p - 1)) with hB
  have hB0 : 0 < B := mul_pos hc hKp
  obtain ⟨r1, r2, r3⟩ := rubio_spec hp hw hB0 (wnorm_dmax_le hp hw) (h := fun x => |G x|)
    fun x => abs_nonneg _
  set u := rubio B fun x => |G x| with hu
  have hu0 : ∀ x, 0 ≤ u x := fun x => (abs_nonneg _).trans (r1 x)
  have hupos : ∀ x, 0 < u x := by
    intro x
    have h1 : 0 < mean (cyl 0 x) u := by
      rw [mean_eq, cyl_zero]
      refine div_pos ?_ (by rw [← cyl_zero x]; exact card_cyl_pos 0 x)
      exact Finset.sum_pos' (fun y _ => hu0 y) ⟨x₀, mem_univ _, (abs_pos.2 hx₀).trans_le (r1 x₀)⟩
    have h2 := h1.trans_le (r3 0 (Nat.zero_le n) x)
    exact pos_of_mul_pos_right h2 (by positivity)
  let W : Pt b n → ℝ := fun x => w x * u x ^ (p - 2)
  have hW : ∀ x, 0 < W x := fun x => mul_pos (hw x) (Real.rpow_pos_of_pos (hupos x) _)
  have hWA : apc 2 W ≤ K * (2 * B) ^ (2 - p) :=
    apc_mul_rpow hp hp2.le hw hupos (by positivity) r3
  have hGW : ∑ x, |G x| ^ (2 : ℝ) * W x ≤ ∑ x, |G x| ^ p * w x := by
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [W]
    rcases (abs_nonneg (G x)).eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (two_ne_zero : (2 : ℝ) ≠ 0), Real.zero_rpow hp0.ne', zero_mul, zero_mul]
    · have h1 : u x ^ (p - 2) ≤ |G x| ^ (p - 2) := Real.rpow_le_rpow_of_nonpos h0 (r1 x) (by linarith)
      calc |G x| ^ (2 : ℝ) * (w x * u x ^ (p - 2)) ≤ |G x| ^ (2 : ℝ) * (w x * |G x| ^ (p - 2)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (hw x).le) (by positivity)
        _ = (|G x| ^ (2 : ℝ) * |G x| ^ (p - 2)) * w x := by ring
        _ = _ := by rw [← Real.rpow_add h0]; congr 2; ring
  set g := wnorm p w G with hg
  have hg0 : 0 ≤ g := wnorm_nonneg hw G
  have hGW' : wnorm 2 W G ≤ g ^ (p / 2) := by
    refine wnorm_le_of (by norm_num) hW (Real.rpow_nonneg hg0 _) (hGW.trans_eq ?_)
    rw [← Real.rpow_mul hg0, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), wnorm_rpow hp0 hw]
  have hF2 : wnorm 2 W F ≤ N * (K * (2 * B) ^ (2 - p)) * g ^ (p / 2) :=
    (h W hW).trans (mul_le_mul (mul_le_mul_of_nonneg_left hWA hN) hGW' (wnorm_nonneg hW G)
      (by positivity))
  -- Hölder with the exponents `2 / p` and `2 / (2 - p)`
  have h2p : 0 < 2 - p := by linarith
  have hhc : (2 / p).HolderConjugate (2 / (2 - p)) := by
    rw [Real.holderConjugate_iff]
    exact ⟨(one_lt_div hp0).2 hp2, by field_simp; ring⟩
  have hol := holder_w hhc (w := w) (f := fun x => |F x| ^ p * u x ^ ((p - 2) * p / 2))
    (g := fun x => u x ^ ((2 - p) * p / 2)) hw
    (fun x => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hu0 x) _))
    (fun x => Real.rpow_nonneg (hu0 x) _)
  have e1 : ∀ x, |F x| ^ p * u x ^ ((p - 2) * p / 2) * u x ^ ((2 - p) * p / 2) = |F x| ^ p := by
    intro x
    rw [mul_assoc, ← Real.rpow_add (hupos x), show (p - 2) * p / 2 + (2 - p) * p / 2 = 0 by ring,
      Real.rpow_zero, mul_one]
  have e2 : ∀ x, (|F x| ^ p * u x ^ ((p - 2) * p / 2)) ^ (2 / p) * w x = |F x| ^ (2 : ℝ) * W x := by
    intro x
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hu0 x) _),
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (hu0 x), mul_div_cancel₀ _ hp0.ne',
      show (p - 2) * p / 2 * (2 / p) = p - 2 by field_simp]
    simp only [W]; ring
  have e3 : ∀ x, (u x ^ ((2 - p) * p / 2)) ^ (2 / (2 - p)) * w x = |u x| ^ p * w x := by
    intro x
    rw [← Real.rpow_mul (hu0 x), abs_of_nonneg (hu0 x)]
    congr 2; field_simp
  simp only [e1, e2, e3] at hol
  rw [← wnorm_rpow (by norm_num : (0 : ℝ) < 2) hW F, ← wnorm_rpow hp0 hw u, ← wnorm_rpow hp0 hw F,
    ← Real.rpow_mul (wnorm_nonneg hW F), ← Real.rpow_mul (wnorm_nonneg hw u)] at hol
  have hr2 : wnorm p w u ≤ 2 * g := by
    refine r2.trans_eq ?_
    congr 1; simp only [hg, wnorm, abs_abs]
  have hfin : wnorm p w F ^ p
      ≤ (N * (K * (2 * B) ^ (2 - p)) * g ^ (p / 2) * (2 * g) ^ (1 - p / 2)) ^ p := by
    refine hol.trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity : 0 ≤ 2 * g)]
    refine mul_le_mul ?_ ?_ (Real.rpow_nonneg (wnorm_nonneg hw u) _) (by positivity)
    · rw [show (2 : ℝ) * (1 / (2 / p)) = p by field_simp]
      exact Real.rpow_le_rpow (wnorm_nonneg hW F) hF2 hp0.le
    · rw [show p * (1 / (2 / (2 - p))) = (1 - p / 2) * p by field_simp]
      exact Real.rpow_le_rpow (wnorm_nonneg hw u) hr2 (mul_nonneg (by linarith) hp0.le)
  have hfin := (Real.rpow_le_rpow_iff (wnorm_nonneg hw F) (by positivity) hp0).1 hfin
  refine hfin.trans_eq ?_
  have e4 : g ^ (p / 2) * g ^ (1 - p / 2) = g := by
    rcases hg0.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by positivity), zero_mul]
    · rw [← Real.rpow_add h0]; simp
  have e5 : K * (K ^ (1 / (p - 1))) ^ (2 - p) = K ^ (1 / (p - 1)) := by
    nth_rewrite 1 [← Real.rpow_one K]
    rw [← Real.rpow_mul hK0.le, ← Real.rpow_add hK0]
    congr 1; field_simp; ring
  rw [hB, ← mul_assoc 2, Real.mul_rpow (by positivity) hKp.le, Real.mul_rpow (by norm_num) hg0]
  calc _ = N * (2 ^ (1 - p / 2) * (2 * maxConst p) ^ (2 - p))
        * (K * (K ^ (1 / (p - 1))) ^ (2 - p)) * (g ^ (p / 2) * g ^ (1 - p / 2)) := by ring
    _ = _ := by rw [e4, e5]

/-- The characteristic of the dual weight. -/
theorem apc_dual [Nonempty (Pt b n)] {p : ℝ} (hp : 1 < p) {w : Pt b n → ℝ} (hw : ∀ x, 0 < w x) :
    apc (p / (p - 1)) (fun x => w x ^ (1 - p / (p - 1))) ≤ apc p w ^ (1 / (p - 1)) := by
  have hp1 : 0 < p - 1 := by linarith
  have e0 : p / (p - 1) - 1 = 1 / (p - 1) := by field_simp; ring
  have e1 : 1 - p / (p - 1) = -(1 / (p - 1)) := by field_simp; ring
  refine apc_le fun k hk x => ?_
  let σ : Pt b n → ℝ := fun y => w y ^ (-(1 / (p - 1)))
  have hσ : ∀ x, 0 < σ x := fun x => Real.rpow_pos_of_pos (hw x) _
  have hw0 := mean_pos hw k x
  have hs0 := mean_pos hσ k x
  have e2 : (fun y => (w y ^ (1 - p / (p - 1))) ^ (-(1 / (p / (p - 1) - 1)))) = w := by
    funext y
    rw [← Real.rpow_mul (hw y).le, e0, e1]
    rw [show -(1 / (p - 1)) * -(1 / (1 / (p - 1))) = 1 by field_simp, Real.rpow_one]
  rw [e2, e0, e1]
  have h3 := Real.rpow_le_rpow (mul_nonneg hw0.le (Real.rpow_nonneg hs0.le _)) (le_apc p w hk x)
    (one_div_nonneg.2 hp1.le)
  rw [Real.mul_rpow hw0.le (Real.rpow_nonneg hs0.le _), ← Real.rpow_mul hs0.le,
    mul_one_div_cancel hp1.ne', Real.rpow_one, mul_comm] at h3
  exact h3

/-- Extrapolation for pairs of functions, `p > 2`. -/
theorem extrapolation_high {p : ℝ} (hp2 : 2 < p) {F G : Pt b n → ℝ} {N : ℝ} (hN : 0 ≤ N)
    (h : ∀ w : Pt b n → ℝ, (∀ x, 0 < w x) → wnorm 2 w F ≤ N * apc 2 w * wnorm 2 w G)
    {w : Pt b n → ℝ} (hw : ∀ x, 0 < w x) :
    wnorm p w F ≤ N * (2 ^ ((p - 2) / (2 * (p - 1))) *
      (2 * maxConst (p / (p - 1))) ^ ((p - 2) / (p - 1))) * apc p w * wnorm p w G := by
  have hp : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have h2p : 0 < p - 2 := by linarith
  rcases isEmpty_or_nonempty (Pt b n) with he | hne
  · simp [wnorm, Real.zero_rpow (inv_ne_zero hp0.ne')]
  set K := apc p w with hK
  have hK1 : 1 ≤ K := one_le_apc hp hw
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  set q := p / (p - 1) with hq
  have hq1 : 1 < q := (one_lt_div hp1).2 (by linarith)
  have hq0 : 0 < q := by linarith
  have hc := maxConst_pos hq1
  set θ := (p - 2) / (p - 1) with hθ
  have hθ0 : 0 < θ := div_pos h2p hp1
  set g := wnorm p w G with hg
  have hg0 : 0 ≤ g := wnorm_nonneg hw G
  by_cases hF : ∀ x, F x = 0
  · have h5 : wnorm p w F = 0 := by simp [wnorm, hF, Real.zero_rpow hp0.ne', Real.zero_rpow (inv_ne_zero hp0.ne')]
    rw [h5]; positivity
  push_neg at hF
  obtain ⟨x₀, hx₀⟩ := hF
  -- the algorithm on the dual space
  let σ : Pt b n → ℝ := fun x => w x ^ (1 - q)
  have hσ : ∀ x, 0 < σ x := fun x => Real.rpow_pos_of_pos (hw x) _
  set B := maxConst q * K with hB
  have hB0 : 0 < B := mul_pos hc hK0
  have hMσ : ∀ f : Pt b n → ℝ, wnorm q σ (dmax (fun _ => 1) f) ≤ B * wnorm q σ f := by
    intro f
    refine (wnorm_dmax_le hq1 hσ f).trans (mul_le_mul_of_nonneg_right ?_ (wnorm_nonneg hσ f))
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    have e0 : 1 / (q - 1) = p - 1 := by rw [hq]; field_simp; ring
    have h1 := Real.rpow_le_rpow (zero_le_one.trans (one_le_apc hq1 hσ)) (apc_dual hp hw) hp1.le
    rwa [← Real.rpow_mul hK0.le, one_div_mul_cancel hp1.ne', Real.rpow_one, ← e0] at h1
  let H : Pt b n → ℝ := fun x => |F x| ^ (p - 1) * w x
  have hH : ∀ x, 0 ≤ H x := fun x => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw x).le
  obtain ⟨r1, r2, r3⟩ := rubio_spec hq1 hσ hB0 hMσ hH
  set u := rubio B H with hu
  have hu0 : ∀ x, 0 ≤ u x := fun x => (hH x).trans (r1 x)
  have hupos : ∀ x, 0 < u x := by
    intro x
    have h1 : 0 < mean (cyl 0 x) u := by
      rw [mean_eq, cyl_zero]
      refine div_pos ?_ (by rw [← cyl_zero x]; exact card_cyl_pos 0 x)
      exact Finset.sum_pos' (fun y _ => hu0 y) ⟨x₀, mem_univ _,
        (mul_pos (Real.rpow_pos_of_pos (abs_pos.2 hx₀) _) (hw x₀)).trans_le (r1 x₀)⟩
    have h2 := h1.trans_le (r3 0 (Nat.zero_le n) x)
    exact pos_of_mul_pos_right h2 (by positivity)
  let W : Pt b n → ℝ := fun x => u x ^ θ * w x ^ (1 / (p - 1))
  have hW : ∀ x, 0 < W x := fun x =>
    mul_pos (Real.rpow_pos_of_pos (hupos x) _) (Real.rpow_pos_of_pos (hw x) _)
  have hWA : apc 2 W ≤ (2 * B) ^ θ * K ^ (1 / (p - 1)) := apc_geom hp2.le hw hupos (by positivity) r3
  have hsum1 : θ + 1 / (p - 1) = 1 := by rw [hθ]; field_simp; ring
  -- `|F|^p w ≤ |F|^2 W`
  have hFW : ∑ x, |F x| ^ p * w x ≤ ∑ x, |F x| ^ (2 : ℝ) * W x := by
    refine Finset.sum_le_sum fun x _ => ?_
    rcases (abs_nonneg (F x)).eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (two_ne_zero : (2 : ℝ) ≠ 0), Real.zero_rpow hp0.ne', zero_mul, zero_mul]
    · have h1 : H x ^ θ ≤ u x ^ θ := Real.rpow_le_rpow (hH x) (r1 x) hθ0.le
      have h2 : H x ^ θ * w x ^ (1 / (p - 1)) = |F x| ^ (p - 2) * w x := by
        simp only [H]
        rw [Real.mul_rpow (Real.rpow_nonneg h0.le _) (hw x).le, ← Real.rpow_mul h0.le, mul_assoc,
          ← Real.rpow_add (hw x), hsum1, Real.rpow_one, hθ, mul_div_cancel₀ _ hp1.ne']
      calc |F x| ^ p * w x = |F x| ^ (2 : ℝ) * (|F x| ^ (p - 2) * w x) := by
            rw [← mul_assoc, ← Real.rpow_add h0]; congr 2; ring
        _ ≤ _ := by
            rw [← h2]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (hw x).le _)) (by positivity)
  set X := ∑ x, |F x| ^ p * w x with hX
  have hX0 : 0 < X := by
    refine Finset.sum_pos' (fun x _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw x).le)
      ⟨x₀, mem_univ _, mul_pos (Real.rpow_pos_of_pos (abs_pos.2 hx₀) _) (hw x₀)⟩
  -- the norm of the majorant on the dual space
  have hup : ∑ x, u x ^ q * σ x ≤ 2 ^ q * X := by
    have h1 := Real.rpow_le_rpow (wnorm_nonneg hσ u) r2 hq0.le
    rw [Real.mul_rpow (by norm_num) (wnorm_nonneg hσ H), wnorm_rpow hq0 hσ, wnorm_rpow hq0 hσ] at h1
    have e1 : ∀ x, |u x| ^ q * σ x = u x ^ q * σ x := fun x => by rw [abs_of_nonneg (hu0 x)]
    have e2 : ∀ x, |H x| ^ q * σ x = |F x| ^ p * w x := fun x => by
      rw [abs_of_nonneg (hH x)]
      simp only [H, σ]
      rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (hw x).le, ← Real.rpow_mul (abs_nonneg _),
        mul_assoc, ← Real.rpow_add (hw x), hq, mul_div_cancel₀ _ hp1.ne']
      rw [show p / (p - 1) + (1 - p / (p - 1)) = 1 by ring, Real.rpow_one]
    simpa only [e1, e2] using h1
  -- Hölder with the exponents `p / 2` and `p / (p - 2)`
  have hhc : (p / 2).HolderConjugate (p / (p - 2)) := by
    rw [Real.holderConjugate_iff]
    exact ⟨(one_lt_div (by norm_num)).2 hp2, by field_simp; ring⟩
  have hol := holder_w hhc (w := w) (f := fun x => |G x| ^ (2 : ℝ))
    (g := fun x => u x ^ θ * w x ^ (-θ)) hw (fun x => Real.rpow_nonneg (abs_nonneg _) _)
    (fun x => mul_nonneg (Real.rpow_nonneg (hu0 x) _) (Real.rpow_nonneg (hw x).le _))
  have e1 : ∀ x, |G x| ^ (2 : ℝ) * (u x ^ θ * w x ^ (-θ)) * w x = |G x| ^ (2 : ℝ) * W x := by
    intro x
    have : w x ^ (-θ) * w x = w x ^ (1 / (p - 1)) := by
      nth_rewrite 2 [← Real.rpow_one (w x)]
      rw [← Real.rpow_add (hw x)]; congr 1; linarith
    simp only [W]; rw [← this]; ring
  have e2 : ∀ x, (|G x| ^ (2 : ℝ)) ^ (p / 2) * w x = |G x| ^ p * w x := fun x => by
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have e3 : ∀ x, (u x ^ θ * w x ^ (-θ)) ^ (p / (p - 2)) * w x = u x ^ q * σ x := fun x => by
    have t : θ * (p / (p - 2)) = q := by rw [hθ, hq]; field_simp
    rw [Real.mul_rpow (Real.rpow_nonneg (hu0 x) _) (Real.rpow_nonneg (hw x).le _),
      ← Real.rpow_mul (hu0 x), ← Real.rpow_mul (hw x).le, neg_mul, t, mul_assoc]
    congr 1
    simp only [σ]
    nth_rewrite 2 [← Real.rpow_one (w x)]
    rw [← Real.rpow_add (hw x)]; congr 1; ring
  simp only [e1, e2, e3] at hol
  have hGW : ∑ x, |G x| ^ (2 : ℝ) * W x ≤ g ^ (2 : ℝ) * (2 ^ θ * X ^ (1 / (p / (p - 2)))) := by
    refine hol.trans (mul_le_mul (le_of_eq ?_) ?_ (Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
      mul_nonneg (Real.rpow_nonneg (hu0 x) _) (hσ x).le) _) (by positivity))
    · rw [← wnorm_rpow hp0 hw, ← Real.rpow_mul hg0]; congr 1; field_simp
    · have h1 := Real.rpow_le_rpow (Finset.sum_nonneg fun x _ =>
        mul_nonneg (Real.rpow_nonneg (hu0 x) _) (hσ x).le) hup
        (one_div_nonneg.2 (div_nonneg hp0.le h2p.le))
      rw [Real.mul_rpow (by positivity) hX0.le, ← Real.rpow_mul (by norm_num)] at h1
      rwa [show q * (1 / (p / (p - 2))) = θ by rw [hθ, hq]; field_simp] at h1
  set D := N * ((2 * B) ^ θ * K ^ (1 / (p - 1))) with hD
  have hD0 : 0 ≤ D := by positivity
  have hFin : X ≤ D ^ (2 : ℝ) * (g ^ (2 : ℝ) * (2 ^ θ * X ^ (1 / (p / (p - 2))))) := by
    have h1 : wnorm 2 W F ≤ D * wnorm 2 W G := (h W hW).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWA hN) (wnorm_nonneg hW G))
    have h2 := Real.rpow_le_rpow (wnorm_nonneg hW F) h1 (by norm_num : (0 : ℝ) ≤ 2)
    rw [Real.mul_rpow hD0 (wnorm_nonneg hW G), wnorm_rpow (by norm_num) hW,
      wnorm_rpow (by norm_num) hW] at h2
    exact (hFW.trans h2).trans (mul_le_mul_of_nonneg_left hGW (by positivity))
  set E := D * g * 2 ^ (θ / 2) with hE
  have hE0 : 0 ≤ E := by positivity
  have hE2 : E ^ (2 : ℝ) = D ^ (2 : ℝ) * g ^ (2 : ℝ) * 2 ^ θ := by
    rw [hE, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hD0 hg0,
      ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hab := absorb hhc hX0.le (B := 1) zero_le_one (K := E ^ (2 : ℝ)) (by positivity) (by
    rw [Real.one_rpow, one_mul, hE2]; refine hFin.trans_eq (by ring))
  rw [mul_one, ← Real.rpow_mul hE0, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hab
  refine (wnorm_le_of hp0 hw hE0 hab).trans_eq ?_
  rw [hE, hD, hB, ← mul_assoc 2, Real.mul_rpow (by positivity) hK0.le]
  have e5 : K ^ θ * K ^ (1 / (p - 1)) = K := by rw [← Real.rpow_add hK0, hsum1, Real.rpow_one]
  have e6 : (p - 2) / (2 * (p - 1)) = θ / 2 := by rw [hθ]; field_simp
  rw [e6]
  calc _ = N * (2 ^ (θ / 2) * (2 * maxConst q) ^ θ) * (K ^ θ * K ^ (1 / (p - 1))) * g := by ring
    _ = _ := by rw [e5]

/-- **Quantitative extrapolation from `L²`.**  If a pair of functions satisfies the linear bound on
`L²(w)` for all weights, then it satisfies the bound on `L^p(w)` with the power `max 1 (1 / (p - 1))`,
for all `1 < p < ∞` and all weights. -/
theorem extrapolation {p : ℝ} (hp : 1 < p) {F G : Pt b n → ℝ} {N : ℝ} (hN : 0 ≤ N)
    (h : ∀ w : Pt b n → ℝ, (∀ x, 0 < w x) → wnorm 2 w F ≤ N * apc 2 w * wnorm 2 w G)
    {w : Pt b n → ℝ} (hw : ∀ x, 0 < w x) :
    wnorm p w F ≤ N * extraConst p * apc p w ^ max 1 (1 / (p - 1)) * wnorm p w G := by
  have hp1 : 0 < p - 1 := by linarith
  rcases lt_trichotomy p 2 with h2 | rfl | h2
  · rw [max_eq_right ((one_le_div hp1).2 (by linarith)), extraConst, if_pos h2.le]
    exact extrapolation_low hp h2 hN h hw
  · have e : extraConst 2 = 1 := by simp [extraConst]
    rw [e, show max (1 : ℝ) (1 / (2 - 1)) = 1 by norm_num, Real.rpow_one, mul_one]
    exact h w hw
  · rw [max_eq_left ((div_le_one hp1).2 (by linarith)), extraConst, if_neg (not_le.2 h2), Real.rpow_one]
    exact extrapolation_high h2 hN h hw

end SparseA2Haar
