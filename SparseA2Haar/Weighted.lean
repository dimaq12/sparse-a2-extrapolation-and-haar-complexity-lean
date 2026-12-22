import SparseA2Haar.LinearA2
import SparseA2Haar.Extrapolation
import SparseA2Haar.Domination

/-!
# Weighted bounds on `L^p(w)` for sparse operators and Haar shifts
-/

open Finset

namespace SparseA2Haar

variable {b n s t : ℕ}

/-- Sparse operators on `L^p(w)`. -/
theorem sparse_Lp {p : ℝ} (hp : 1 < p) {η : ℝ} (hη : 0 < η) {S : Finset (Finset (Pt b n))}
    (hS : Sparse η S) {w : Pt b n → ℝ} (hw : ∀ x, 0 < w x) (f : Pt b n → ℝ) :
    wnorm p w (sparseOp S f)
      ≤ 4 / η * extraConst p * apc p w ^ max 1 (1 / (p - 1)) * wnorm p w f :=
  extrapolation hp (by positivity) (fun _ hv => sparse_A2 hη hS hv f) hw

/-- Haar shifts on `L²(w)`, with linear dependence on the characteristic and on the complexity. -/
theorem shift_A2 (A : Shift b n s t) {w : Pt b n → ℝ} (hw : ∀ x, 0 < w x) (f : Pt b n → ℝ) :
    wnorm 2 w (shift A.toShiftData f) ≤ 384 * b ^ 2 * (s + t + 1) * apc 2 w * wnorm 2 w f := by
  obtain ⟨S, hS, h⟩ := linear_domination A f
  have hC : (0 : ℝ) ≤ 48 * b ^ 2 * (s + t + 1) := by positivity
  have h1 : wnorm 2 w (shift A.toShiftData f) ≤ wnorm 2 w fun x => 48 * b ^ 2 * (s + t + 1) * sparseOp S f x :=
    wnorm_mono (by norm_num) hw fun x => (h x).trans (le_abs_self _)
  rw [wnorm_const_mul (by norm_num) hw, abs_of_nonneg hC] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_left (sparse_A2 (by norm_num) hS hw f) hC).trans_eq ?_)
  ring

/-- Haar shifts on `L^p(w)`. -/
theorem shift_Lp {p : ℝ} (hp : 1 < p) (A : Shift b n s t) {w : Pt b n → ℝ} (hw : ∀ x, 0 < w x)
    (f : Pt b n → ℝ) :
    wnorm p w (shift A.toShiftData f) ≤ 384 * b ^ 2 * (s + t + 1) * extraConst p *
      apc p w ^ max 1 (1 / (p - 1)) * wnorm p w f :=
  extrapolation hp (by positivity) (fun _ hv => shift_A2 A hv f) hw

end SparseA2Haar
