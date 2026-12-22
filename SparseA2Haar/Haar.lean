import SparseA2Haar.Tree

/-!
# Haar shifts

Haar systems on the finite tree, Haar shifts of complexity `(t, s)` with normalised coefficients,
their boundedness on `L²` with constant one, and size estimates for the single scales.
-/

open Finset

namespace SparseA2Haar

variable {b n : ℕ}

/-- A Haar system: for every cube of level `k < n` a function supported on this cube, constant on
the cubes of the next level, with integral zero and norm one in `L²`. -/
structure HaarSystem (b n : ℕ) where
  h : Finset (Pt b n) → Pt b n → ℝ
  supp : ∀ k < n, ∀ x y : Pt b n, y ∉ cyl k x → h (cyl k x) y = 0
  const : ∀ k < n, ∀ x y z : Pt b n, z ∈ cyl (k + 1) y → h (cyl k x) z = h (cyl k x) y
  mean_zero : ∀ k < n, ∀ x : Pt b n, ∑ y ∈ cyl k x, h (cyl k x) y = 0
  norm_one : ∀ k < n, ∀ x : Pt b n, ∑ y ∈ cyl k x, h (cyl k x) y ^ 2 = 1

/-- The data of a Haar shift of complexity `(t, s)`: two Haar systems and coefficients. -/
structure ShiftData (b n s t : ℕ) where
  u : HaarSystem b n
  v : HaarSystem b n
  α : Finset (Pt b n) → Finset (Pt b n) → Finset (Pt b n) → ℝ

/-- A Haar shift with normalised coefficients: they are bounded by the geometric mean of the volumes of
the two small cubes divided by the volume of the large one. -/
structure Shift (b n s t : ℕ) extends ShiftData b n s t where
  bound : ∀ k, k + t < n → k + s < n → ∀ x y z : Pt b n, y ∈ cyl k x → z ∈ cyl k x →
    |α (cyl k x) (cyl (k + t) y) (cyl (k + s) z)|
      ≤ √(cyl (k + t) y).card * √(cyl (k + s) z).card / (cyl k x).card

/-- The inner product for the counting measure. -/
def ip (f g : Pt b n → ℝ) : ℝ := ∑ x, f x * g x

variable {s t : ℕ}

/-- The part of a Haar shift belonging to the cubes of level `k`, with the Haar coefficients of
the argument replaced by arbitrary numbers `c`. -/
def sliceC (A : ShiftData b n s t) (k : ℕ) (c : Finset (Pt b n) → ℝ) (x : Pt b n) : ℝ :=
  ∑ R ∈ cubes b n k, ∑ T ∈ (cubes b n (k + t)).filter (· ⊆ R),
    ∑ S ∈ (cubes b n (k + s)).filter (· ⊆ R), A.α R T S * c T * A.v.h S x

/-- The part of a Haar shift belonging to the cubes of level `k`. -/
def slice (A : ShiftData b n s t) (k : ℕ) (f : Pt b n → ℝ) (x : Pt b n) : ℝ :=
  sliceC A k (fun T => ip f (A.u.h T)) x

/-- The number of scales of a shift of complexity `(t, s)` on a tree of depth `n`. -/
def scales (n s t : ℕ) : ℕ := n - max s t

/-- The Haar shift. -/
def shift (A : ShiftData b n s t) (f : Pt b n → ℝ) (x : Pt b n) : ℝ :=
  ∑ k ∈ range (scales n s t), slice A k f x

/-- The coefficient of the output Haar function at the point `x`. -/
def outC (A : ShiftData b n s t) (k : ℕ) (c : Finset (Pt b n) → ℝ) (x : Pt b n) : ℝ :=
  ∑ T ∈ (cubes b n (k + t)).filter (· ⊆ cyl k x), A.α (cyl k x) T (cyl (k + s) x) * c T

theorem lt_of_lt_scales {k : ℕ} (hk : k < scales n s t) : k + s < n ∧ k + t < n := by
  unfold scales at hk; have := le_max_left s t; have := le_max_right s t; omega

theorem sliceC_eq (A : ShiftData b n s t) {k : ℕ} (hs : k + s < n) (c : Finset (Pt b n) → ℝ)
    (x : Pt b n) : sliceC A k c x = outC A k c x * A.v.h (cyl (k + s) x) x := by
  have hv : ∀ S ∈ cubes b n (k + s), S ≠ cyl (k + s) x → A.v.h S x = 0 := by
    intro S hS hne
    obtain ⟨z, rfl⟩ := mem_cubes.1 hS
    exact A.v.supp _ hs z x fun h => hne (cyl_eq h).symm
  unfold sliceC outC
  rw [Finset.sum_eq_single (cyl k x)]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_eq_single (cyl (k + s) x)]
    · intro S hS hne
      rw [hv S (mem_filter.1 hS).1 hne, mul_zero]
    · intro h
      have h1 : cyl (k + s) x ⊆ cyl k x := cyl_anti (Nat.le_add_right k s) x
      have h2 : cyl (k + s) x ∈ (cubes b n (k + s)).filter (· ⊆ cyl k x) :=
        mem_filter.2 ⟨cyl_mem_cubes _ x, h1⟩
      exact (h h2).elim
  · intro R hR hne
    refine Finset.sum_eq_zero fun T _ => Finset.sum_eq_zero fun S hS => ?_
    obtain ⟨hS1, hS2⟩ := mem_filter.1 hS
    rw [hv S hS1, mul_zero]
    rintro rfl
    exact hne (cube_eq_of_mem hR (hS2 (self_mem_cyl _ x)))
  · intro h; exact absurd (cyl_mem_cubes k x) h

theorem loc_outC (A : ShiftData b n s t) (k : ℕ) (c : Finset (Pt b n) → ℝ) :
    Loc (k + s) (outC A k c) := fun x y hy => by
  unfold outC; rw [cyl_eq hy, cyl_eq (cyl_anti (Nat.le_add_right k s) x hy)]

theorem loc_sliceC (A : ShiftData b n s t) {k : ℕ} (hs : k + s < n) (c : Finset (Pt b n) → ℝ) :
    Loc (k + s + 1) (sliceC A k c) := fun x y hy => by
  have h := cyl_anti (Nat.le_succ (k + s)) x hy
  rw [sliceC_eq A hs, sliceC_eq A hs, loc_outC A k c x y h, cyl_eq h, A.v.const _ hs x x y hy]

theorem mean_sliceC (A : ShiftData b n s t) {k : ℕ} (hs : k + s < n) (c : Finset (Pt b n) → ℝ)
    {j : ℕ} (hj : j ≤ k + s) (x : Pt b n) : mean (cyl j x) (sliceC A k c) = 0 := by
  have h : ∀ y, mean (cyl (k + s) y) (sliceC A k c) = 0 := by
    intro y
    have e : mean (cyl (k + s) y) (sliceC A k c)
        = mean (cyl (k + s) y) fun z => outC A k c y * A.v.h (cyl (k + s) y) z :=
      wmean_congr fun z hz => by rw [sliceC_eq A hs, loc_outC A k c y z hz, cyl_eq hz]
    rw [e, mean_eq, ← Finset.mul_sum, A.v.mean_zero _ hs, mul_zero, zero_div]
  have h2 := wmean_wmean (one_pos' (b := b) (n := n)) hj x (sliceC A k c)
  unfold mean at h ⊢
  rw [← h2, wmean_congr (g := fun _ => 0) fun y _ => h y, wmean_const one_pos']

/-- The coefficient attached to the cube of level `j` containing `x`, divided by the square root
of the volume of this cube. -/
noncomputable def nc (j : ℕ) (c : Finset (Pt b n) → ℝ) (x : Pt b n) : ℝ :=
  c (cyl j x) / √(cyl j x).card

theorem loc_nc (j : ℕ) (c : Finset (Pt b n) → ℝ) : Loc j (nc j c) := fun x y hy => by
  unfold nc; rw [cyl_eq hy]

theorem abs_outC_le (A : Shift b n s t) {k : ℕ} (hs : k + s < n) (ht : k + t < n)
    (c : Finset (Pt b n) → ℝ) (x : Pt b n) :
    |outC A.toShiftData k c x| ≤ √(cyl (k + s) x).card * mean (cyl k x) fun y => |nc (k + t) c y| := by
  have h1 : |outC A.toShiftData k c x| ≤ ∑ T ∈ (cubes b n (k + t)).filter (· ⊆ cyl k x),
      √T.card * √(cyl (k + s) x).card / (cyl k x).card * |c T| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T hT => ?_)
    obtain ⟨hT1, hT2⟩ := mem_filter.1 hT
    obtain ⟨y, rfl⟩ := mem_cubes.1 hT1
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (A.bound k ht hs x y x (hT2 (self_mem_cyl _ y))
      (self_mem_cyl k x)) (abs_nonneg _)
  refine h1.trans_eq ?_
  rw [sum_cubes_sub (Nat.le_add_right k t) x
    fun T => √T.card * √(cyl (k + s) x).card / (cyl k x).card * |c T|, mean_eq, mul_div_assoc',
    Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hp := card_cyl_pos (k + t) y
  have hq := Real.sqrt_pos.2 hp
  have hR := card_cyl_pos k x
  have hsq := Real.sq_sqrt hp.le
  unfold nc
  rw [abs_div, abs_of_pos hq]
  field_simp
  rw [hsq]; ring

theorem HaarSystem.abs_le (H : HaarSystem b n) {k : ℕ} (hk : k < n) (x y : Pt b n)
    (hy : y ∈ cyl k x) : |H.h (cyl k x) y| ≤ √b / √(cyl k x).card := by
  have h1 : ((cyl (k + 1) y).card : ℝ) * H.h (cyl k x) y ^ 2 ≤ 1 := by
    rw [← H.norm_one k hk x, ← nsmul_eq_mul, ← Finset.sum_const,
      Finset.sum_congr rfl fun z hz => by rw [← H.const k hk x y z hz]]
    exact Finset.sum_le_sum_of_subset_of_nonneg (cyl_sub (Nat.le_succ k) hy) fun _ _ _ => sq_nonneg _
  have h2 : ((cyl k x).card : ℝ) = b * (cyl (k + 1) y).card := by
    rw [card_cyl hk.le, card_cyl hk, ← Nat.cast_mul, ← pow_succ']
    congr 2; omega
  have hp := card_cyl_pos k x
  rw [le_div_iff₀ (Real.sqrt_pos.2 hp)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, sq_abs, Real.sq_sqrt hp.le, h2]
  have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  nlinarith

/-- A single scale is controlled by averages of the normalised coefficients. -/
theorem abs_sliceC_le (A : Shift b n s t) {k : ℕ} (hs : k + s < n) (ht : k + t < n)
    (c : Finset (Pt b n) → ℝ) (x : Pt b n) :
    |sliceC A.toShiftData k c x| ≤ √b * mean (cyl k x) fun y => |nc (k + t) c y| := by
  have hq := Real.sqrt_pos.2 (card_cyl_pos (k + s) x)
  rw [sliceC_eq A.toShiftData hs, abs_mul]
  refine (mul_le_mul (abs_outC_le A hs ht c x) (A.v.abs_le hs x x (self_mem_cyl _ x)) (abs_nonneg _)
    (mul_nonneg hq.le (wmean_nonneg one_pos' fun _ _ => abs_nonneg _))).trans_eq ?_
  field_simp

theorem sum_sliceC_sq_le (A : Shift b n s t) {q k : ℕ} (hq : q ≤ k) (hs : k + s < n)
    (ht : k + t < n) (c : Finset (Pt b n) → ℝ) (z : Pt b n) :
    ∑ x ∈ cyl q z, sliceC A.toShiftData k c x ^ 2 ≤ ∑ x ∈ cyl q z, nc (k + t) c x ^ 2 := by
  have h1 : ∀ x, mean (cyl (k + s) x) (fun y => A.v.h (cyl (k + s) y) y ^ 2)
      = 1 / (cyl (k + s) x).card := by
    intro x
    rw [mean_eq, Finset.sum_congr rfl fun y hy => by rw [cyl_eq hy], A.v.norm_one _ hs x]
  have h2 := sum_loc_mean (hq.trans (Nat.le_add_right k s)) z
    (a := fun x => outC A.toShiftData k c x ^ 2) (fun x y hy => by simp only [loc_outC A.toShiftData k c x y hy])
    (fun y => A.v.h (cyl (k + s) y) y ^ 2)
  calc ∑ x ∈ cyl q z, sliceC A.toShiftData k c x ^ 2
      = ∑ x ∈ cyl q z, outC A.toShiftData k c x ^ 2 * A.v.h (cyl (k + s) x) x ^ 2 :=
        Finset.sum_congr rfl fun x _ => by rw [sliceC_eq A.toShiftData hs, mul_pow]
    _ = ∑ x ∈ cyl q z, outC A.toShiftData k c x ^ 2 * (1 / (cyl (k + s) x).card) := by
        rw [← h2]; exact Finset.sum_congr rfl fun x _ => by rw [h1]
    _ ≤ ∑ x ∈ cyl q z, mean (cyl k x) fun y => nc (k + t) c y ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hp := card_cyl_pos (k + s) x
        have h3 := abs_outC_le A hs ht c x
        have h4 : outC A.toShiftData k c x ^ 2 ≤ (cyl (k + s) x).card *
            (mean (cyl k x) fun y => |nc (k + t) c y|) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) h3 2
          rwa [sq_abs, mul_pow, Real.sq_sqrt hp.le] at this
        have h5 : (mean (cyl k x) fun y => |nc (k + t) c y|) ^ 2
            ≤ mean (cyl k x) fun y => nc (k + t) c y ^ 2 := by
          have := wmean_sq_le (one_pos' (b := b) (n := n)) k x fun y => |nc (k + t) c y|
          simp only [sq_abs] at this
          exact this
        rw [mul_one_div, div_le_iff₀ hp]
        nlinarith
    _ = _ := sum_mean hq z _

/-- The two properties of the single scales used in the domination: contractivity in mean square on
every cube, and a pointwise bound by the mean square with a constant `κ`. -/
def Tame (A : ShiftData b n s t) (κ : ℝ) : Prop :=
  (∀ q k, q ≤ k → k + s < n → k + t < n → ∀ (c : Finset (Pt b n) → ℝ) (z : Pt b n),
    ∑ x ∈ cyl q z, sliceC A k c x ^ 2 ≤ ∑ x ∈ cyl q z, nc (k + t) c x ^ 2) ∧
  ∀ k, k + s < n → k + t < n → ∀ (c : Finset (Pt b n) → ℝ) (x : Pt b n),
    sliceC A k c x ^ 2 ≤ κ * mean (cyl k x) fun y => nc (k + t) c y ^ 2

/-- Normalised coefficients give the constant `b`. -/
theorem Shift.tame (A : Shift b n s t) : Tame A.toShiftData b := by
  refine ⟨fun q k hq hs ht c z => sum_sliceC_sq_le A hq hs ht c z, fun k hs ht c x => ?_⟩
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_sliceC_le A hs ht c x) 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg b)] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg b))
  have := wmean_sq_le (one_pos' (b := b) (n := n)) k x fun y => |nc (k + t) c y|
  simp only [sq_abs] at this
  exact this

/-- For a shift which is a contraction on `L²`, every single scale is a contraction on every cube of its
level. -/
theorem slice_contraction (A : ShiftData b n s t)
    (hA : ∀ f : Pt b n → ℝ, ∑ x, shift A f x ^ 2 ≤ ∑ x, f x ^ 2) {k : ℕ} (hs : k + s < n)
    (ht : k + t < n) (c : Finset (Pt b n) → ℝ) (z : Pt b n) :
    ∑ x ∈ cyl k z, sliceC A k c x ^ 2 ≤ ∑ x ∈ cyl k z, nc (k + t) c x ^ 2 := by
  classical
  let a : Pt b n → ℝ := fun y => if y ∈ cyl k z then c (cyl (k + t) y) else 0
  have ha : Loc (k + t) a := fun x y hy => by
    have h1 := cyl_eq (cyl_anti (Nat.le_add_right k t) x hy)
    have h2 : y ∈ cyl k z ↔ x ∈ cyl k z := by
      constructor
      · intro h; rw [← cyl_eq h, h1]; exact self_mem_cyl k x
      · intro h; rw [← cyl_eq h, ← h1]; exact self_mem_cyl k y
    simp only [a, h2, cyl_eq hy]
  let f : Pt b n → ℝ := fun y => a y * A.u.h (cyl (k + t) y) y
  have hfl : Loc (k + t + 1) f := fun x y hy => by
    have h := cyl_anti (Nat.le_succ (k + t)) x hy
    simp only [f, ha x y h, cyl_eq h]
    rw [A.u.const _ ht x x y hy]
  have hfm : ∀ y, ∑ v ∈ cyl (k + t) y, f v = 0 := fun y => by
    rw [Finset.sum_congr rfl fun v hv => show f v = a y * A.u.h (cyl (k + t) y) v by
      simp only [f, ha y v hv, cyl_eq hv], ← Finset.mul_sum, A.u.mean_zero _ ht, mul_zero]
  -- the Haar coefficients of `f`
  have hsum : ∀ j < n, ∀ y, ip f (A.u.h (cyl j y)) = ∑ v ∈ cyl j y, A.u.h (cyl j y) v * f v := by
    intro j hj y
    unfold ip
    rw [← Finset.sum_subset (Finset.subset_univ (cyl j y))]
    · exact Finset.sum_congr rfl fun v _ => mul_comm _ _
    · intro v _ hv; rw [A.u.supp j hj y v hv, mul_zero]
  have hcoef : ∀ y, ip f (A.u.h (cyl (k + t) y)) = a y := by
    intro y
    rw [hsum _ ht, Finset.sum_congr rfl fun v hv => show A.u.h (cyl (k + t) y) v * f v
      = a y * A.u.h (cyl (k + t) y) v ^ 2 by simp only [f, ha y v hv, cyl_eq hv]; ring,
      ← Finset.mul_sum, A.u.norm_one _ ht, mul_one]
  have hzero : ∀ j < n, j ≠ k + t → ∀ y, ip f (A.u.h (cyl j y)) = 0 := by
    intro j hj hne y
    rw [hsum j hj]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [← sum_loc_mean (show j ≤ k + t by omega) y
        (fun u v hv => A.u.const j hj y u v (cyl_anti h u hv)) f]
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [mean_eq, hfm, zero_div, mul_zero]
    · rw [Finset.sum_congr rfl fun v hv => by rw [hfl.mono h y v hv], ← Finset.sum_mul,
        A.u.mean_zero j hj, zero_mul]
  -- only one scale of the shift of `f` is left
  have hk : k ∈ range (scales n s t) := by
    refine Finset.mem_range.2 ?_
    unfold scales
    rcases le_total s t with h | h
    · rw [Nat.max_eq_right h]; omega
    · rw [Nat.max_eq_left h]; omega
  have hsh : ∀ x ∈ cyl k z, shift A f x = sliceC A k c x := by
    intro x hx
    unfold shift
    rw [Finset.sum_eq_single_of_mem k hk]
    · unfold slice
      rw [sliceC_eq A hs, sliceC_eq A hs]
      congr 1
      refine Finset.sum_congr rfl fun T hT => ?_
      obtain ⟨hT1, hT2⟩ := mem_filter.1 hT
      obtain ⟨y, rfl⟩ := mem_cubes.1 hT1
      have hy : y ∈ cyl k z := by rw [← cyl_eq hx]; exact hT2 (self_mem_cyl _ y)
      beta_reduce
      rw [hcoef]; simp only [a, hy, ite_true]
    · intro j hj hne
      obtain ⟨hjs, hjt⟩ := lt_of_lt_scales (Finset.mem_range.1 hj)
      unfold slice
      rw [sliceC_eq A hjs]
      have : outC A j (fun T => ip f (A.u.h T)) x = 0 := by
        refine Finset.sum_eq_zero fun T hT => ?_
        obtain ⟨y, rfl⟩ := mem_cubes.1 (mem_filter.1 hT).1
        beta_reduce
        rw [hzero _ hjt (by omega), mul_zero]
      rw [this, zero_mul]
  calc ∑ x ∈ cyl k z, sliceC A k c x ^ 2 = ∑ x ∈ cyl k z, shift A f x ^ 2 :=
        Finset.sum_congr rfl fun x hx => by rw [hsh x hx]
    _ ≤ ∑ x, shift A f x ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    _ ≤ ∑ x, f x ^ 2 := hA f
    _ = ∑ x ∈ cyl k z, f x ^ 2 := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
        simp [f, a, hx]
    _ = ∑ x ∈ cyl k z, c (cyl (k + t) x) ^ 2 * A.u.h (cyl (k + t) x) x ^ 2 :=
        Finset.sum_congr rfl fun x hx => by simp only [f, a, hx, ite_true, mul_pow]
    _ = ∑ x ∈ cyl k z, c (cyl (k + t) x) ^ 2 *
          mean (cyl (k + t) x) (fun y => A.u.h (cyl (k + t) y) y ^ 2) :=
        (sum_loc_mean (Nat.le_add_right k t) z (a := fun x => c (cyl (k + t) x) ^ 2)
          (fun x y hy => by simp only [cyl_eq hy]) fun y => A.u.h (cyl (k + t) y) y ^ 2).symm
    _ = _ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mean_eq, Finset.sum_congr rfl fun y hy => by rw [cyl_eq hy], A.u.norm_one _ ht x, nc,
          div_pow, Real.sq_sqrt (card_cyl_pos _ x).le, mul_one_div]

/-- Contractivity on `L²` gives the constant `b ^ (s + 1)`. -/
theorem tame_of_contraction (A : ShiftData b n s t)
    (hA : ∀ f : Pt b n → ℝ, ∑ x, shift A f x ^ 2 ≤ ∑ x, f x ^ 2) : Tame A (b ^ (s + 1)) := by
  constructor
  · intro q k hq hs ht c z
    rw [← sum_mean hq z fun y => sliceC A k c y ^ 2, ← sum_mean hq z fun y => nc (k + t) c y ^ 2]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mean_eq, mean_eq]
    exact div_le_div_of_nonneg_right (slice_contraction A hA hs ht c x) (card_cyl_pos k x).le
  · intro k hs ht c x
    have h1 := slice_contraction A hA hs ht c x
    have h2 : ∑ y ∈ cyl (k + s) x, sliceC A k c y ^ 2 = outC A k c x ^ 2 := by
      rw [Finset.sum_congr rfl fun y hy => show sliceC A k c y ^ 2
        = outC A k c x ^ 2 * A.v.h (cyl (k + s) x) y ^ 2 by
          rw [sliceC_eq A hs, loc_outC A k c x y hy, cyl_eq hy, mul_pow], ← Finset.mul_sum,
        A.v.norm_one _ hs, mul_one]
    have h3 : outC A k c x ^ 2 ≤ ∑ y ∈ cyl k x, nc (k + t) c y ^ 2 := by
      rw [← h2]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (cyl_anti (Nat.le_add_right k s) x)
        fun _ _ _ => sq_nonneg _).trans h1
    have hS := card_cyl_pos (k + s) x
    have hR := card_cyl_pos k x
    have h4 : A.v.h (cyl (k + s) x) x ^ 2 ≤ b / (cyl (k + s) x).card := by
      have := pow_le_pow_left₀ (abs_nonneg _) (A.v.abs_le hs x x (self_mem_cyl _ x)) 2
      rwa [sq_abs, div_pow, Real.sq_sqrt hS.le, Real.sq_sqrt (Nat.cast_nonneg b)] at this
    have h5 : ((cyl k x).card : ℝ) = b ^ s * (cyl (k + s) x).card := by
      rw [card_cyl (by omega), card_cyl hs.le]
      push_cast; rw [← pow_add]; congr 1; omega
    rw [sliceC_eq A hs, mul_pow, mean_eq]
    calc _ ≤ (∑ y ∈ cyl k x, nc (k + t) c y ^ 2) * (b / (cyl (k + s) x).card) :=
          mul_le_mul h3 h4 (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = _ := by
          have hbs : (b : ℝ) ^ s ≠ 0 := fun h => by rw [h5, h, zero_mul] at hR; exact lt_irrefl _ hR
          rw [h5, pow_succ]; field_simp

/-- Orthogonality of the scales: the `L²` norm of a truncated shift on a cube. -/
theorem sum_truncated_sq_le {A : ShiftData b n s t} {κ : ℝ} (hA : Tame A κ) {q m : ℕ} (hm : m ≤ scales n s t)
    (c : ℕ → Finset (Pt b n) → ℝ) (z : Pt b n) :
    ∑ x ∈ cyl q z, (∑ k ∈ Ico q m, sliceC A k (c k) x) ^ 2
      ≤ ∑ k ∈ Ico q m, ∑ x ∈ cyl q z, nc (k + t) (c k) x ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hq : q ≤ m
    swap
    · rw [Finset.Ico_eq_empty (by omega)]; simp
    obtain ⟨hs, ht⟩ := lt_of_lt_scales (Nat.lt_of_succ_le hm)
    simp only [Finset.sum_Ico_succ_top hq]
    have hloc : Loc (m + s) fun x => ∑ k ∈ Ico q m, sliceC A k (c k) x := fun x y hy =>
      Finset.sum_congr rfl fun k hk => by
        have := (Finset.mem_Ico.1 hk).2
        exact (loc_sliceC A (by omega) (c k)).mono (by omega) x y hy
    have hcross : ∑ x ∈ cyl q z, (∑ k ∈ Ico q m, sliceC A k (c k) x) * sliceC A m (c m) x = 0 := by
      rw [← sum_loc_mean (hq.trans (Nat.le_add_right m s)) z hloc]
      exact Finset.sum_eq_zero fun x _ => by rw [mean_sliceC A hs _ le_rfl, mul_zero]
    have e : ∑ x ∈ cyl q z, (∑ k ∈ Ico q m, sliceC A k (c k) x + sliceC A m (c m) x) ^ 2
        = ∑ x ∈ cyl q z, (∑ k ∈ Ico q m, sliceC A k (c k) x) ^ 2
          + 2 * ∑ x ∈ cyl q z, (∑ k ∈ Ico q m, sliceC A k (c k) x) * sliceC A m (c m) x
          + ∑ x ∈ cyl q z, sliceC A m (c m) x ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e, hcross, mul_zero, add_zero]
    exact add_le_add (ih (by omega)) (hA.1 q m hq hs ht _ z)

/-- The normalised Haar coefficient is controlled by the variance of the averages over the next
generation. -/
theorem nc_coef_sq_le (H : HaarSystem b n) {j : ℕ} (hj : j < n) (f : Pt b n → ℝ) (x : Pt b n) :
    nc j (fun T => ip f (H.h T)) x ^ 2
      ≤ mean (cyl j x) (fun y => mean (cyl (j + 1) y) f ^ 2) - mean (cyl j x) f ^ 2 := by
  set e := mean (cyl j x) f with he
  have h0 : ip f (H.h (cyl j x)) = ∑ y ∈ cyl j x, H.h (cyl j x) y * f y := by
    unfold ip
    rw [← Finset.sum_subset (Finset.subset_univ (cyl j x))]
    · exact Finset.sum_congr rfl fun y _ => mul_comm _ _
    · intro y _ hy; rw [H.supp j hj x y hy, mul_zero]
  have h1 : ip f (H.h (cyl j x))
      = ∑ y ∈ cyl j x, H.h (cyl j x) y * (mean (cyl (j + 1) y) f - e) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, H.mean_zero j hj, zero_mul, sub_zero, h0]
    exact (sum_loc_mean (Nat.le_succ j) x (fun y z hz => H.const j hj x y z hz) f).symm
  have h2 : ip f (H.h (cyl j x)) ^ 2 ≤ ∑ y ∈ cyl j x, (mean (cyl (j + 1) y) f - e) ^ 2 := by
    rw [h1]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
    rw [H.norm_one j hj, one_mul]
  have h3 : mean (cyl j x) (fun y => (mean (cyl (j + 1) y) f - e) ^ 2)
      = mean (cyl j x) (fun y => mean (cyl (j + 1) y) f ^ 2) - e ^ 2 := by
    have e1 : (fun y => (mean (cyl (j + 1) y) f - e) ^ 2)
        = fun y => (mean (cyl (j + 1) y) f ^ 2 + -(2 * e) * mean (cyl (j + 1) y) f) + e ^ 2 := by
      funext y; ring
    have e2 : mean (cyl j x) (fun y => mean (cyl (j + 1) y) f) = e :=
      wmean_wmean one_pos' (Nat.le_succ j) x f
    rw [e1]
    unfold mean at e2 ⊢
    rw [wmean_add, wmean_add, wmean_const_mul, wmean_const one_pos', e2]; ring
  have hp := card_cyl_pos j x
  rw [← h3, mean_eq, nc, div_pow, Real.sq_sqrt hp.le]
  exact div_le_div_of_nonneg_right h2 hp.le

theorem nc_coef_le (H : HaarSystem b n) {j : ℕ} (hj : j < n) (f : Pt b n → ℝ) (x : Pt b n) :
    |nc j (fun T => ip f (H.h T)) x| ≤ √b * mean (cyl j x) fun y => |f y| := by
  have hp := card_cyl_pos j x
  have hq := Real.sqrt_pos.2 hp
  have hsq := Real.sq_sqrt hp.le
  have h0 : |ip f (H.h (cyl j x))| ≤ ∑ y ∈ cyl j x, |f y| * (√b / √(cyl j x).card) := by
    unfold ip
    rw [← Finset.sum_subset (Finset.subset_univ (cyl j x))
      fun y _ hy => by rw [H.supp j hj x y hy, mul_zero]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (H.abs_le hj x y hy) (abs_nonneg _)
  rw [nc, abs_div, abs_of_pos hq, div_le_iff₀ hq, mean_eq]
  refine h0.trans_eq ?_
  rw [← Finset.sum_mul]
  field_simp
  rw [hsq]

/-- Haar shifts with normalised coefficients are contractions on `L²`. -/
theorem shift_contraction (A : Shift b n s t) (f : Pt b n → ℝ) :
    ∑ x, shift A.toShiftData f x ^ 2 ≤ ∑ x, f x ^ 2 := by
  rcases isEmpty_or_nonempty (Pt b n) with h | ⟨⟨z⟩⟩
  · simp
  have h1 := sum_truncated_sq_le A.tame (q := 0) le_rfl (fun _ T => ip f (A.u.h T)) z
  have key : ∀ M ≤ n, ∑ j ∈ range M, ∑ x, nc j (fun T => ip f (A.u.h T)) x ^ 2
      ≤ ∑ x, mean (cyl M x) f ^ 2 := by
    intro M hM
    induction M with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have h2 := Finset.sum_le_sum fun x (_ : x ∈ (univ : Finset (Pt b n))) =>
        nc_coef_sq_le A.u (Nat.lt_of_succ_le hM) f x
      have h3 := sum_mean (Nat.zero_le M) z fun y => mean (cyl (M + 1) y) f ^ 2
      rw [cyl_zero] at h3
      rw [Finset.sum_sub_distrib, h3] at h2
      linarith [ih (by omega)]
  rw [cyl_zero, ← Finset.range_eq_Ico] at h1
  refine h1.trans ?_
  have h4 := key n le_rfl
  have h5 : ∀ x, mean (cyl n x) f = f x := wmean_last one_pos' f
  simp only [h5] at h4
  refine le_trans ?_ h4
  rw [show ∑ k ∈ range (scales n s t), ∑ x, nc (k + t) (fun T => ip f (A.u.h T)) x ^ 2
      = ∑ j ∈ (range (scales n s t)).map (addRightEmbedding t),
        ∑ x, nc j (fun T => ip f (A.u.h T)) x ^ 2 by rw [Finset.sum_map]; rfl]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  intro j hj
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hj
  exact Finset.mem_range.2 (lt_of_lt_scales (Finset.mem_range.1 hk)).2

end SparseA2Haar
