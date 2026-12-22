import SparseA2Haar.Maximal
import SparseA2Haar.Sparse

/-!
# The linear bound for sparse operators on `L²(w)`
-/

open Finset

namespace SparseA2Haar

variable {b n : ℕ}

theorem sparseOp_nonneg (S : Finset (Finset (Pt b n))) (f : Pt b n → ℝ) (x : Pt b n) :
    0 ≤ sparseOp S f x := Finset.sum_nonneg fun Q _ => by
  split_ifs
  · exact wmean_nonneg one_pos' fun _ _ => abs_nonneg _
  · exact le_rfl

theorem sum_sparseOp_mul (S : Finset (Finset (Pt b n))) (f g : Pt b n → ℝ) :
    ∑ x, sparseOp S f x * g x = ∑ Q ∈ S, mean Q (fun y => |f y|) * ∑ y ∈ Q, g y := by
  simp only [sparseOp, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ Q)]
  rw [Finset.sum_eq_zero (s := univ.filter fun x => x ∉ Q) fun x hx => by
    rw [if_neg (mem_filter.1 hx).2, zero_mul], add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.sum_congr rfl fun x hx => by rw [if_pos hx]

/-- **The linear `A₂` bound for sparse operators**, with constant `4 / η`. -/
theorem sparse_A2 {η : ℝ} (hη : 0 < η) {S : Finset (Finset (Pt b n))} (hS : Sparse η S)
    {w : Pt b n → ℝ} (hw : ∀ x, 0 < w x) (f : Pt b n → ℝ) :
    wnorm 2 w (sparseOp S f) ≤ 4 / η * apc 2 w * wnorm 2 w f := by
  rcases isEmpty_or_nonempty (Pt b n) with h | hne
  · simp [wnorm]
  have hK0 : 0 < apc 2 w := zero_lt_one.trans_le (one_le_apc (by norm_num) hw)
  set K := apc 2 w with hK
  let σ : Pt b n → ℝ := fun y => (w y)⁻¹
  have hσ : ∀ x, 0 < σ x := fun x => inv_pos.2 (hw x)
  let A := sparseOp S f
  have hA : ∀ x, 0 ≤ A x := sparseOp_nonneg S f
  let g : Pt b n → ℝ := fun y => |f y| * w y
  have hg : ∀ y, 0 ≤ g y := fun y => mul_nonneg (abs_nonneg _) (hw y).le
  let U := dmax σ g
  let V := dmax w A
  have hU : ∀ x, 0 ≤ U x := dmax_nonneg hσ g
  have hV : ∀ x, 0 ≤ V x := dmax_nonneg hw A
  obtain ⟨hS1, E, hE1, hE2⟩ := hS
  have hQ : ∀ Q ∈ S, mean Q (fun y => |f y|) * ∑ y ∈ Q, A y * w y ≤ K / η * ∑ y ∈ E Q, U y * V y := by
    intro Q hQS
    obtain ⟨k, hk, x, rfl⟩ := mem_allCubes.1 (hS1 hQS)
    have hc := card_cyl_pos k x
    have h1 : mean (cyl k x) (fun y => |f y|) = mean (cyl k x) σ * wmean σ (cyl k x) g := by
      rw [← mean_eq_mul_wmean hσ]
      refine wmean_congr fun y _ => ?_
      simp only [σ, g]; field_simp [(hw y).ne']
    have h2 : ∑ y ∈ cyl k x, A y * w y = mean (cyl k x) w * wmean w (cyl k x) A * (cyl k x).card := by
      rw [← mean_eq_mul_wmean hw, mean_mul_card]
      exact Finset.sum_congr rfl fun y _ => mul_comm _ _
    have h3 : mean (cyl k x) w * mean (cyl k x) σ ≤ K := by
      have := le_apc 2 w hk x
      have e : (fun y => w y ^ (-(1 / ((2 : ℝ) - 1)))) = σ := by
        funext y; norm_num [σ, Real.rpow_neg_one]
      rw [e, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at this
      exact this
    have hu0 : 0 ≤ wmean σ (cyl k x) g := wmean_nonneg hσ fun y _ => hg y
    have hv0 : 0 ≤ wmean w (cyl k x) A := wmean_nonneg hw fun y _ => hA y
    obtain ⟨hE, hEc⟩ := hE1 _ hQS
    have h4 : ((E (cyl k x)).card : ℝ) * (wmean σ (cyl k x) g * wmean w (cyl k x) A)
        ≤ ∑ y ∈ E (cyl k x), U y * V y := by
      rw [← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun y hy => ?_
      have hy := hE hy
      have a1 := le_dmax_of_mem σ g hk hy
      have a2 := le_dmax_of_mem w A hk hy
      simp only [abs_of_nonneg (hg _)] at a1
      simp only [abs_of_nonneg (hA _)] at a2
      exact mul_le_mul a1 a2 hv0 (hU y)
    set m := wmean σ (cyl k x) g * wmean w (cyl k x) A with hm
    have hm0 : 0 ≤ m := mul_nonneg hu0 hv0
    rw [h1, h2]
    calc _ = (mean (cyl k x) w * mean (cyl k x) σ) * ((cyl k x).card * m) := by rw [hm]; ring
      _ ≤ K * ((cyl k x).card * m) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = K / η * (η * (cyl k x).card * m) := by field_simp
      _ ≤ K / η * ((E (cyl k x)).card * m) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEc hm0) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  have hsum : ∑ Q ∈ S, ∑ y ∈ E Q, U y * V y ≤ ∑ y, U y * V y := by
    rw [← Finset.sum_biUnion fun Q hQ P hP hne => hE2 Q hQ P hP hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ =>
      mul_nonneg (hU y) (hV y)
  set X := ∑ x, A x ^ 2 * w x with hX
  set Y := ∑ x, |f x| ^ 2 * w x with hY
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hw x).le
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hw x).le
  have h1 : X ≤ K / η * ∑ y, U y * V y := by
    calc X = ∑ x, A x * (A x * w x) := Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ Q ∈ S, mean Q (fun y => |f y|) * ∑ y ∈ Q, A y * w y := sum_sparseOp_mul S f _
      _ ≤ ∑ Q ∈ S, K / η * ∑ y ∈ E Q, U y * V y := Finset.sum_le_sum hQ
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hU2 : ∑ x, U x ^ 2 * σ x ≤ 4 * Y := by
    have := dmax_Lp (p := 2) (by norm_num) hσ g
    norm_num at this
    refine this.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [g, σ, sq_abs, mul_pow]; field_simp [(hw x).ne']
  have hV2 : ∑ x, V x ^ 2 * w x ≤ 4 * X := by
    have := dmax_Lp (p := 2) (by norm_num) hw A
    norm_num at this
    exact this
  have h2 : (∑ y, U y * V y) ^ 2 ≤ (4 * Y) * (4 * X) := by
    have e : ∀ y, U y * V y = (U y * √(σ y)) * (V y * √(w y)) := fun y => by
      have : √(σ y) * √(w y) = 1 := by
        rw [← Real.sqrt_mul (hσ y).le, inv_mul_cancel₀ (hw y).ne', Real.sqrt_one]
      calc U y * V y = U y * V y * (√(σ y) * √(w y)) := by rw [this, mul_one]
        _ = _ := by ring
    rw [Finset.sum_congr rfl fun y _ => e y]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    have e1 : ∀ y, (U y * √(σ y)) ^ 2 = U y ^ 2 * σ y := fun y => by
      rw [mul_pow, Real.sq_sqrt (hσ y).le]
    have e2 : ∀ y, (V y * √(w y)) ^ 2 = V y ^ 2 * w y := fun y => by
      rw [mul_pow, Real.sq_sqrt (hw y).le]
    simp only [e1, e2]
    exact mul_le_mul hU2 hV2 (Finset.sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) (hw y).le)
      (by positivity)
  have h3 : ∑ y, U y * V y ≤ 4 * (√Y * √X) := by
    refine (le_abs_self _).trans ((Real.abs_le_sqrt h2).trans_eq ?_)
    rw [show 4 * Y * (4 * X) = 4 ^ 2 * (Y * X) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num), Real.sqrt_mul hY0]
  have h4 : √X ≤ 4 / η * K * √Y := by
    rcases (Real.sqrt_nonneg X).eq_or_lt with h | h
    · rw [← h]; positivity
    · refine le_of_mul_le_mul_right ?_ h
      rw [Real.mul_self_sqrt hX0]
      calc X ≤ K / η * (4 * (√Y * √X)) := h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
        _ = _ := by ring
  have hn : ∀ u : Pt b n → ℝ, wnorm 2 w u = √(∑ x, |u x| ^ 2 * w x) := fun u => by
    unfold wnorm; rw [Real.sqrt_eq_rpow]; simp only [Real.rpow_two]
  rw [hn, hn]
  have : ∑ x, |sparseOp S f x| ^ 2 * w x = X :=
    Finset.sum_congr rfl fun x _ => by rw [abs_of_nonneg (hA x)]
  rw [this]; exact h4

end SparseA2Haar
