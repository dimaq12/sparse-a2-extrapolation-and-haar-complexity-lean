import SparseA2Haar.Tree

/-!
# Weighted maximal inequalities

The maximal operator of the tree with respect to a weight, its boundedness on `L^p` with the constant
`p / (p - 1)`, the characteristic `[w]_{A_p}`, and the weighted bound with the power `1 / (p - 1)`.
-/

open Finset

namespace SparseA2Haar

variable {b n : ℕ}

/-- The weighted norm `(∑ |f|^p w)^(1/p)`. -/
noncomputable def wnorm (p : ℝ) (w f : Pt b n → ℝ) : ℝ := (∑ x, |f x| ^ p * w x) ^ (1 / p)

/-- The maximal operator of the tree with respect to the weight `σ`. -/
noncomputable def dmax (σ f : Pt b n → ℝ) (x : Pt b n) : ℝ :=
  ⨆ k : Fin (n + 1), wmean σ (cyl k x) fun y => |f y|

/-- The dyadic Muckenhoupt characteristic. -/
noncomputable def apc (p : ℝ) (w : Pt b n → ℝ) : ℝ :=
  ⨆ i : Fin (n + 1) × Pt b n, mean (cyl i.1 i.2) w *
    mean (cyl i.1 i.2) (fun y => w y ^ (-(1 / (p - 1)))) ^ (p - 1)

theorem le_apc (p : ℝ) (w : Pt b n → ℝ) {k : ℕ} (hk : k ≤ n) (x : Pt b n) :
    mean (cyl k x) w * mean (cyl k x) (fun y => w y ^ (-(1 / (p - 1)))) ^ (p - 1) ≤ apc p w :=
  le_ciSup (f := fun i : Fin (n + 1) × Pt b n => mean (cyl i.1 i.2) w *
    mean (cyl i.1 i.2) (fun y => w y ^ (-(1 / (p - 1)))) ^ (p - 1)) (Set.finite_range _).bddAbove
    (⟨k, Nat.lt_succ_of_le hk⟩, x)

theorem apc_le [Nonempty (Pt b n)] {p : ℝ} {w : Pt b n → ℝ} {a : ℝ}
    (h : ∀ k ≤ n, ∀ x : Pt b n,
      mean (cyl k x) w * mean (cyl k x) (fun y => w y ^ (-(1 / (p - 1)))) ^ (p - 1) ≤ a) :
    apc p w ≤ a := ciSup_le fun i => h i.1 (Nat.lt_succ_iff.1 i.1.isLt) i.2

theorem one_le_apc [hne : Nonempty (Pt b n)] {p : ℝ} (hp : 1 < p) {w : Pt b n → ℝ}
    (hw : ∀ x, 0 < w x) : 1 ≤ apc p w := by
  obtain ⟨x⟩ := hne
  refine le_trans (le_of_eq ?_) (le_apc p w le_rfl x)
  have h1 : ∀ f : Pt b n → ℝ, mean (cyl n x) f = f x := fun f => wmean_last one_pos' f x
  rw [h1, h1, ← Real.rpow_mul (hw x).le, neg_mul, one_div_mul_cancel (by linarith), Real.rpow_neg_one,
    mul_inv_cancel₀ (hw x).ne']

theorem le_dmax (σ f : Pt b n → ℝ) {k : ℕ} (hk : k ≤ n) (x : Pt b n) :
    wmean σ (cyl k x) (fun y => |f y|) ≤ dmax σ f x :=
  le_ciSup (f := fun k : Fin (n + 1) => wmean σ (cyl k x) fun y => |f y|)
    (Set.finite_range _).bddAbove ⟨k, Nat.lt_succ_of_le hk⟩

theorem dmax_le {σ f : Pt b n → ℝ} {x : Pt b n} {a : ℝ}
    (h : ∀ k ≤ n, wmean σ (cyl k x) (fun y => |f y|) ≤ a) : dmax σ f x ≤ a :=
  ciSup_le fun k => h k (Nat.lt_succ_iff.1 k.isLt)

theorem le_dmax_of_mem (σ f : Pt b n → ℝ) {k : ℕ} (hk : k ≤ n) {x y : Pt b n} (hy : y ∈ cyl k x) :
    wmean σ (cyl k x) (fun y => |f y|) ≤ dmax σ f y := by
  rw [← cyl_eq hy]; exact le_dmax σ f hk y

theorem abs_le_dmax {σ : Pt b n → ℝ} (hσ : ∀ x, 0 < σ x) (f : Pt b n → ℝ) (x : Pt b n) :
    |f x| ≤ dmax σ f x := by
  have := le_dmax σ f le_rfl x
  rwa [wmean_last hσ] at this

theorem dmax_nonneg {σ : Pt b n → ℝ} (hσ : ∀ x, 0 < σ x) (f : Pt b n → ℝ) (x : Pt b n) :
    0 ≤ dmax σ f x := (abs_nonneg _).trans (abs_le_dmax hσ f x)

/-- The running maximum of the averages. -/
noncomputable def rmax (σ f : Pt b n → ℝ) : ℕ → Pt b n → ℝ
  | 0, x => wmean σ (cyl 0 x) fun y => |f y|
  | k + 1, x => max (rmax σ f k x) (wmean σ (cyl (k + 1) x) fun y => |f y|)

theorem rmax_loc (σ f : Pt b n → ℝ) (k : ℕ) : Loc k (rmax σ f k) := by
  induction k with
  | zero => exact loc_wmean σ 0 _
  | succ k ih =>
    intro x y hy
    simp only [rmax, ih x y (cyl_anti (Nat.le_succ k) x hy), cyl_eq hy]

theorem dmax_le_rmax (σ f : Pt b n → ℝ) (x : Pt b n) : dmax σ f x ≤ rmax σ f n x := by
  refine dmax_le fun k hk => ?_
  have h : ∀ m, k ≤ m → wmean σ (cyl k x) (fun y => |f y|) ≤ rmax σ f m x := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => cases k with
      | zero => exact le_rfl
      | succ k => exact le_max_right _ _
    | succ m _ ih => exact ih.trans (le_max_left _ _)
  exact h n hk

/-- Hölder's inequality with a weight. -/
theorem holder_w {p q : ℝ} (hpq : p.HolderConjugate q) {w f g : Pt b n → ℝ} (hw : ∀ x, 0 < w x)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    ∑ x, f x * g x * w x ≤ (∑ x, f x ^ p * w x) ^ (1 / p) * (∑ x, g x ^ q * w x) ^ (1 / q) := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg univ hpq (f := fun x => f x * w x ^ (1 / p))
    (g := fun x => g x * w x ^ (1 / q))
    (fun x _ => mul_nonneg (hf x) (Real.rpow_nonneg (hw x).le _))
    (fun x _ => mul_nonneg (hg x) (Real.rpow_nonneg (hw x).le _))
  have e1 : ∀ x, f x * w x ^ (1 / p) * (g x * w x ^ (1 / q)) = f x * g x * w x := by
    intro x
    have : w x ^ (1 / p) * w x ^ (1 / q) = w x := by
      rw [← Real.rpow_add (hw x)]
      have := hpq.inv_add_inv_eq_one
      rw [one_div, one_div, this, Real.rpow_one]
    calc _ = f x * g x * (w x ^ (1 / p) * w x ^ (1 / q)) := by ring
      _ = _ := by rw [this]
  have e2 : ∀ x, (f x * w x ^ (1 / p)) ^ p = f x ^ p * w x := fun x => by
    rw [Real.mul_rpow (hf x) (Real.rpow_nonneg (hw x).le _), ← Real.rpow_mul (hw x).le,
      one_div_mul_cancel hp.ne', Real.rpow_one]
  have e3 : ∀ x, (g x * w x ^ (1 / q)) ^ q = g x ^ q * w x := fun x => by
    rw [Real.mul_rpow (hg x) (Real.rpow_nonneg (hw x).le _), ← Real.rpow_mul (hw x).le,
      one_div_mul_cancel hq.ne', Real.rpow_one]
  simpa only [e1, e2, e3] using h

/-- If `A ≤ K A^(1/q) B^(1/p)` with conjugate exponents, then `A ≤ K^p B`. -/
theorem absorb {p q : ℝ} (hpq : p.HolderConjugate q) {A B K : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (h : A ≤ K * (B ^ (1 / p) * A ^ (1 / q))) : A ≤ K ^ p * B := by
  have hp := hpq.pos
  rcases hA.eq_or_lt with rfl | hA
  · positivity
  have h1 : A ^ (1 / p) * A ^ (1 / q) = A := by
    rw [← Real.rpow_add hA]
    have := hpq.inv_add_inv_eq_one
    rw [one_div, one_div, this, Real.rpow_one]
  have h2 : A ^ (1 / p) ≤ K * B ^ (1 / p) := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hA (1 / q))
    rw [h1]; linarith
  have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hA.le _) h2 hp.le
  rwa [Real.mul_rpow hK (Real.rpow_nonneg hB _), ← Real.rpow_mul hA.le, ← Real.rpow_mul hB,
    one_div_mul_cancel hp.ne', Real.rpow_one, Real.rpow_one] at h3

/-- **The weighted maximal inequality.**  The maximal operator with respect to `σ` is bounded on
`L^p(σ)` with the constant `p / (p - 1)`, for every weight `σ`. -/
theorem dmax_Lp {p : ℝ} (hp : 1 < p) {σ : Pt b n → ℝ} (hσ : ∀ x, 0 < σ x) (f : Pt b n → ℝ) :
    ∑ x, dmax σ f x ^ p * σ x ≤ (p / (p - 1)) ^ p * ∑ x, |f x| ^ p * σ x := by
  rcases isEmpty_or_nonempty (Pt b n) with h | ⟨⟨z⟩⟩
  · simp
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  let X : ℕ → Pt b n → ℝ := fun k x => wmean σ (cyl k x) fun y => |f y|
  let S := rmax σ f
  have hX : ∀ k x, 0 ≤ X k x := fun k x => wmean_nonneg hσ fun _ _ => abs_nonneg _
  have hS : ∀ k x, 0 ≤ S k x := fun k x => by
    induction k with
    | zero => exact hX 0 x
    | succ k ih => exact ih.trans (le_max_left _ _)
  have key : ∀ k, (p - 1) / p * ∑ x, S k x ^ p * σ x ≤ ∑ x, S k x ^ (p - 1) * X k x * σ x := by
    intro k
    induction k with
    | zero =>
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have e : S 0 x ^ (p - 1) * X 0 x = S 0 x ^ p := by
        change X 0 x ^ (p - 1) * X 0 x = X 0 x ^ p
        rcases (hX 0 x).eq_or_lt with h | h
        · rw [← h, mul_zero, Real.zero_rpow hp0.ne']
        · conv_lhs => rw [← Real.rpow_one (X 0 x), ← Real.rpow_mul h.le, one_mul]
          rw [← Real.rpow_add h]; congr 1; ring
      rw [e]
      have h1 : (p - 1) / p ≤ 1 := (div_le_one hp0).2 (by linarith)
      exact mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg (hS 0 x) _) (hσ x).le) h1
    | succ k ih =>
      have hloc : Loc k fun x => S k x ^ (p - 1) := fun x y hy => by
        simp only [S, rmax_loc σ f k x y hy]
      have t1 := sum_loc_wmean hσ (Nat.zero_le k) z hloc fun y => |f y|
      have t2 := sum_loc_wmean hσ (Nat.zero_le (k + 1)) z (hloc.mono (Nat.le_succ k)) fun y => |f y|
      rw [cyl_zero] at t1 t2
      have t3 : ∑ x, S k x ^ (p - 1) * X (k + 1) x * σ x = ∑ x, S k x ^ (p - 1) * X k x * σ x := by
        have h1 : ∀ j, ∑ x, S k x ^ (p - 1) * X j x * σ x
            = ∑ x, σ x * (S k x ^ (p - 1) * wmean σ (cyl j x) fun y => |f y|) := fun j =>
          Finset.sum_congr rfl fun x _ => by simp only [X]; ring
        rw [h1, h1, t1, t2]
      have pw : ∀ x, (p - 1) / p * (S (k + 1) x ^ p * σ x) - (p - 1) / p * (S k x ^ p * σ x)
          ≤ S (k + 1) x ^ (p - 1) * X (k + 1) x * σ x - S k x ^ (p - 1) * X (k + 1) x * σ x := by
        intro x
        have main : (p - 1) / p * S (k + 1) x ^ p - (p - 1) / p * S k x ^ p
            ≤ S (k + 1) x ^ (p - 1) * X (k + 1) x - S k x ^ (p - 1) * X (k + 1) x := by
          have hdef : S (k + 1) x = max (S k x) (X (k + 1) x) := rfl
          rcases le_total (X (k + 1) x) (S k x) with h | h
          · rw [hdef, max_eq_left h]; simp
          · rw [hdef, max_eq_right h]
            set u := X (k + 1) x
            set v := S k x
            have hu : 0 ≤ u := hX _ _
            have hv : 0 ≤ v := hS _ _
            have hy := Real.young_inequality_of_nonneg hu (Real.rpow_nonneg hv (p - 1)) hpq
            rw [← Real.rpow_mul hv, mul_div_cancel₀ _ hp1.ne'] at hy
            have e1 : u ^ (p - 1) * u = u ^ p := by
              rcases hu.eq_or_lt with h | h
              · rw [← h, mul_zero, Real.zero_rpow hp0.ne']
              · nth_rewrite 2 [← Real.rpow_one u]
                rw [← Real.rpow_add h]; congr 1; ring
            have e2 : v ^ p / (p / (p - 1)) = (p - 1) / p * v ^ p := by field_simp
            have e3 : u ^ p / p + (p - 1) / p * u ^ p = u ^ p := by field_simp; ring
            rw [e1]; rw [e2] at hy
            nlinarith
        have := mul_le_mul_of_nonneg_right main (hσ x).le
        linarith
      have h2 := Finset.sum_le_sum fun x (_ : x ∈ (univ : Finset (Pt b n))) => pw x
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
      rw [t3] at h2
      linarith
  have hkey := key n
  have hXn : ∀ x, X n x = |f x| := fun x => wmean_last hσ _ x
  simp only [hXn] at hkey
  have hh := holder_w hpq (w := σ) (f := fun x => |f x|) (g := fun x => S n x ^ (p - 1)) hσ
    (fun x => abs_nonneg _) (fun x => Real.rpow_nonneg (hS n x) _)
  have e4 : ∀ x, (S n x ^ (p - 1)) ^ (p / (p - 1)) = S n x ^ p := fun x => by
    rw [← Real.rpow_mul (hS n x), mul_div_cancel₀ _ hp1.ne']
  simp only [e4] at hh
  have hA : 0 ≤ ∑ x, S n x ^ p * σ x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (Real.rpow_nonneg (hS n x) _) (hσ x).le
  have hB : 0 ≤ ∑ x, |f x| ^ p * σ x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hσ x).le
  have h5 : ∑ x, S n x ^ p * σ x ≤ p / (p - 1) *
      ((∑ x, |f x| ^ p * σ x) ^ (1 / p) * (∑ x, S n x ^ p * σ x) ^ (1 / (p / (p - 1)))) := by
    have h6 : ∑ x, S n x ^ (p - 1) * |f x| * σ x = ∑ x, |f x| * S n x ^ (p - 1) * σ x :=
      Finset.sum_congr rfl fun x _ => by ring
    rw [h6] at hkey
    have h7 := hkey.trans hh
    rw [div_mul_eq_mul_div, div_le_iff₀ hp0] at h7
    rw [div_mul_eq_mul_div, le_div_iff₀ hp1]
    linarith
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) (absorb hpq hA hB (by positivity) h5)
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (dmax_nonneg hσ f x) (dmax_le_rmax σ f x) hp0.le)
    (hσ x).le

/-- The constant in the weighted bound for the maximal operator. -/
noncomputable def maxConst (p : ℝ) : ℝ := p ^ (1 / (p - 1)) * (p / (p - 1))

theorem maxConst_pos {p : ℝ} (hp : 1 < p) : 0 < maxConst p :=
  mul_pos (Real.rpow_pos_of_pos (by linarith) _) (div_pos (by linarith) (by linarith))

/-- The weighted average with respect to `σ` in terms of ordinary averages. -/
theorem mean_eq_mul_wmean {σ : Pt b n → ℝ} (hσ : ∀ x, 0 < σ x) (k : ℕ) (x : Pt b n)
    (g : Pt b n → ℝ) : mean (cyl k x) (fun y => σ y * g y) = mean (cyl k x) σ * wmean σ (cyl k x) g := by
  rw [mean_eq, mean_eq, wmean]
  field_simp [(mass_pos hσ k x).ne', (card_cyl_pos k x).ne']

theorem mean_pos {w : Pt b n → ℝ} (hw : ∀ x, 0 < w x) (k : ℕ) (x : Pt b n) : 0 < mean (cyl k x) w := by
  rw [mean_eq]; exact div_pos (mass_pos hw k x) (card_cyl_pos k x)

/-- **Buckley's inequality** on the tree: the maximal operator is bounded on `L^p(w)` with constant
`p^(1/(p-1)) p/(p-1) [w]^(1/(p-1))`. -/
theorem dmax_weighted {p : ℝ} (hp : 1 < p) {w : Pt b n → ℝ} (hw : ∀ x, 0 < w x) (f : Pt b n → ℝ) :
    ∑ x, dmax (fun _ => 1) f x ^ p * w x
      ≤ (maxConst p * apc p w ^ (1 / (p - 1))) ^ p * ∑ x, |f x| ^ p * w x := by
  rcases isEmpty_or_nonempty (Pt b n) with h | hne
  · simp
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set K := apc p w with hK
  have hK0 : 0 < K := zero_lt_one.trans_le (one_le_apc hp hw)
  let σ : Pt b n → ℝ := fun y => w y ^ (-(1 / (p - 1)))
  have hσ : ∀ x, 0 < σ x := fun x => Real.rpow_pos_of_pos (hw x) _
  let g : Pt b n → ℝ := fun y => |f y| / σ y
  have hg : ∀ y, 0 ≤ g y := fun y => div_nonneg (abs_nonneg _) (hσ y).le
  let H : Pt b n → ℝ := fun y => dmax σ g y ^ (p - 1) / w y
  have hH : ∀ y, 0 ≤ H y := fun y => div_nonneg (Real.rpow_nonneg (dmax_nonneg hσ g y) _) (hw y).le
  have hM1 : ∀ x, 0 ≤ dmax (fun _ => (1 : ℝ)) f x := dmax_nonneg one_pos' f
  have hHM : ∀ x, 0 ≤ dmax w H x := dmax_nonneg hw H
  -- the pointwise bound
  have pw : ∀ x, dmax (fun _ => (1 : ℝ)) f x ≤ (K * dmax w H x) ^ (1 / (p - 1)) := by
    intro x
    refine dmax_le fun k hk => ?_
    have h1 : wmean (fun _ => (1 : ℝ)) (cyl k x) (fun y => |f y|)
        = mean (cyl k x) σ * wmean σ (cyl k x) g := by
      rw [← mean_eq_mul_wmean hσ]
      refine wmean_congr fun y _ => ?_
      simp only [g]; field_simp [(hσ y).ne']
    have hm := mean_pos hσ k x
    have hg0 : 0 ≤ wmean σ (cyl k x) g := wmean_nonneg hσ fun y _ => hg y
    have h2 : wmean σ (cyl k x) g ^ (p - 1) ≤ mean (cyl k x) w * dmax w H x := by
      have h3 : wmean σ (cyl k x) g ^ (p - 1) ≤ mean (cyl k x) fun y => dmax σ g y ^ (p - 1) := by
        rw [← wmean_const (one_pos' (b := b) (n := n)) k x (wmean σ (cyl k x) g ^ (p - 1))]
        refine wmean_mono one_pos' fun y hy => Real.rpow_le_rpow hg0 ?_ hp1.le
        have := le_dmax_of_mem σ g hk hy
        simpa only [abs_of_nonneg (hg _)] using this
      have h4 : (mean (cyl k x) fun y => dmax σ g y ^ (p - 1))
          = mean (cyl k x) w * wmean w (cyl k x) H := by
        rw [← mean_eq_mul_wmean hw]
        refine wmean_congr fun y _ => ?_
        simp only [H]; field_simp [(hw y).ne']
      have h5 : wmean w (cyl k x) H ≤ dmax w H x := by
        have := le_dmax w H hk x
        simpa only [abs_of_nonneg (hH _)] using this
      rw [h4] at h3
      exact h3.trans (mul_le_mul_of_nonneg_left h5 (mean_pos hw k x).le)
    have h6 : (mean (cyl k x) σ * wmean σ (cyl k x) g) ^ (p - 1) ≤ K * dmax w H x := by
      rw [Real.mul_rpow hm.le hg0]
      calc _ ≤ mean (cyl k x) σ ^ (p - 1) * (mean (cyl k x) w * dmax w H x) :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hm.le _)
        _ = (mean (cyl k x) w * mean (cyl k x) σ ^ (p - 1)) * dmax w H x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_apc p w hk x) (hHM x)
    rw [h1]
    have h7 := Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg hm.le hg0) _) h6
      (one_div_nonneg.2 hp1.le)
    rwa [← Real.rpow_mul (mul_nonneg hm.le hg0), mul_one_div_cancel hp1.ne', Real.rpow_one] at h7
  set q := p / (p - 1) with hq
  have hq1 : 1 < q := (one_lt_div hp1).2 (by linarith)
  have hqe : q / (q - 1) = p := by rw [hq]; field_simp; ring
  have s1 := dmax_Lp hq1 hw H
  have s2 := dmax_Lp hp hσ g
  rw [hqe] at s1
  have e1 : ∀ x, |H x| ^ q * w x = dmax σ g x ^ p * σ x := by
    intro x
    have h0 := dmax_nonneg hσ g x
    rw [abs_of_nonneg (hH x)]
    simp only [H]
    rw [Real.div_rpow (Real.rpow_nonneg h0 _) (hw x).le, ← Real.rpow_mul h0, hq,
      mul_div_cancel₀ _ hp1.ne', div_mul_eq_mul_div, mul_div_assoc]
    congr 1
    simp only [σ]
    rw [div_eq_iff (Real.rpow_pos_of_pos (hw x) _).ne', ← Real.rpow_add (hw x)]
    rw [show -(1 / (p - 1)) + p / (p - 1) = 1 by field_simp; ring, Real.rpow_one]
  have e2 : ∀ x, |g x| ^ p * σ x = |f x| ^ p * w x := by
    intro x
    rw [abs_of_nonneg (hg x)]
    simp only [g]
    rw [Real.div_rpow (abs_nonneg _) (hσ x).le, div_mul_eq_mul_div, mul_div_assoc]
    congr 1
    simp only [σ]
    rw [div_eq_iff (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (hw x) _) _).ne', ← Real.rpow_mul (hw x).le]
    nth_rewrite 2 [← Real.rpow_one (w x)]
    rw [← Real.rpow_add (hw x)]
    congr 1; field_simp; ring
  simp only [e1] at s1
  simp only [e2] at s2
  have hsum0 : 0 ≤ ∑ x, |f x| ^ p * w x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw x).le
  calc ∑ x, dmax (fun _ => 1) f x ^ p * w x
      ≤ ∑ x, K ^ q * (dmax w H x ^ q * w x) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have h1 := Real.rpow_le_rpow (hM1 x) (pw x) hp0.le
        rw [← Real.rpow_mul (mul_nonneg hK0.le (hHM x)), one_div_mul_eq_div,
          Real.mul_rpow hK0.le (hHM x)] at h1
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h1 (hw x).le
    _ = K ^ q * ∑ x, dmax w H x ^ q * w x := by rw [Finset.mul_sum]
    _ ≤ K ^ q * (p ^ q * ((p / (p - 1)) ^ p * ∑ x, |f x| ^ p * w x)) := by
        refine mul_le_mul_of_nonneg_left (s1.trans ?_) (Real.rpow_nonneg hK0.le _)
        exact mul_le_mul_of_nonneg_left s2 (Real.rpow_nonneg hp0.le _)
    _ = _ := by
        have hq0 : 0 ≤ q := by linarith
        have r1 : (K ^ (1 / (p - 1))) ^ p = K ^ q := by
          rw [← Real.rpow_mul hK0.le, one_div_mul_eq_div]
        have r2 : (p ^ (1 / (p - 1))) ^ p = p ^ q := by
          rw [← Real.rpow_mul hp0.le, one_div_mul_eq_div]
        unfold maxConst
        rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hp0.le _) (by positivity))
          (Real.rpow_nonneg hK0.le _), Real.mul_rpow (Real.rpow_nonneg hp0.le _) (by positivity),
          r1, r2]
        ring

end SparseA2Haar
