import Mathlib

/-!
# Finite homogeneous trees

The points are the words of length `n` in an alphabet with `b` letters, and the cube of level `k`
containing `x` is the set of words with the same first `k` letters.  For `b = 2 ^ d` this is the
system of dyadic subcubes, down to generation `n`, of a cube in dimension `d`.
-/

open Finset

namespace SparseA2Haar

/-- The points of the tree. -/
abbrev Pt (b n : ℕ) := Fin n → Fin b

variable {b n : ℕ}

/-- The cube of level `k` containing `x`. -/
def cyl (k : ℕ) (x : Pt b n) : Finset (Pt b n) :=
  univ.filter fun y => ∀ i : Fin n, i.val < k → y i = x i

theorem mem_cyl {k : ℕ} {x y : Pt b n} : y ∈ cyl k x ↔ ∀ i : Fin n, i.val < k → y i = x i := by
  simp [cyl]

theorem self_mem_cyl (k : ℕ) (x : Pt b n) : x ∈ cyl k x := mem_cyl.2 fun _ _ => rfl

theorem mem_cyl_comm {k : ℕ} {x y : Pt b n} : y ∈ cyl k x ↔ x ∈ cyl k y := by
  simp only [mem_cyl]; exact ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩

theorem cyl_sub {j k : ℕ} (hjk : j ≤ k) {x y : Pt b n} (hy : y ∈ cyl j x) : cyl k y ⊆ cyl j x := by
  intro z hz
  rw [mem_cyl] at *
  exact fun i hi => (hz i (hi.trans_le hjk)).trans (hy i hi)

theorem cyl_eq {k : ℕ} {x y : Pt b n} (hy : y ∈ cyl k x) : cyl k y = cyl k x :=
  (cyl_sub le_rfl hy).antisymm (cyl_sub le_rfl (mem_cyl_comm.1 hy))

theorem cyl_anti {j k : ℕ} (hjk : j ≤ k) (x : Pt b n) : cyl k x ⊆ cyl j x :=
  cyl_sub hjk (self_mem_cyl j x)

theorem cyl_zero (x : Pt b n) : cyl 0 x = univ := by ext y; simp [mem_cyl]

theorem cyl_last (x : Pt b n) : cyl n x = {x} := by
  ext y
  simp only [mem_cyl, mem_singleton]
  exact ⟨fun h => funext fun i => h i i.isLt, fun h i _ => by rw [h]⟩

theorem card_cyl {k : ℕ} (hk : k ≤ n) (x : Pt b n) : (cyl k x).card = b ^ (n - k) := by
  have h : cyl k x = Fintype.piFinset fun i : Fin n => if i.val < k then {x i} else univ := by
    ext y
    simp only [mem_cyl, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    by_cases hi : i.val < k <;> simp [hi]
  rw [h, Fintype.card_piFinset]
  have h1 : ∀ i : Fin n, (if i.val < k then ({x i} : Finset (Fin b)) else univ).card
      = (fun j : ℕ => if j < k then 1 else b) i.val := by
    intro i; by_cases hi : i.val < k <;> simp [hi]
  rw [Finset.prod_congr rfl fun i _ => h1 i,
    Fin.prod_univ_eq_prod_range (fun j : ℕ => if j < k then 1 else b) n]
  induction n, hk using Nat.le_induction with
  | base => simp only [Nat.sub_self, pow_zero]; exact Finset.prod_eq_one fun j hj => by simp [Finset.mem_range.1 hj]
  | succ m hm ih =>
    have ih' : ∏ j ∈ range m, (if j < k then 1 else b) = b ^ (m - k) := by
      clear ih h h1 x
      induction m, hm using Nat.le_induction with
      | base => simp only [Nat.sub_self, pow_zero]; exact Finset.prod_eq_one fun j hj => by simp [Finset.mem_range.1 hj]
      | succ l hl ih => rw [Finset.prod_range_succ, ih]; simp [Nat.not_lt.2 hl, Nat.succ_sub hl, pow_succ]
    rw [Finset.prod_range_succ, ih']; simp [Nat.not_lt.2 hm, Nat.succ_sub hm, pow_succ]

theorem card_cyl_pos (k : ℕ) (x : Pt b n) : (0 : ℝ) < (cyl k x).card := by
  exact_mod_cast Finset.card_pos.2 ⟨x, self_mem_cyl k x⟩

/-- The cubes of level `k`. -/
def cubes (b n k : ℕ) : Finset (Finset (Pt b n)) := univ.image (cyl k)

/-- All cubes of the tree. -/
def allCubes (b n : ℕ) : Finset (Finset (Pt b n)) := (range (n + 1)).biUnion (cubes b n)

theorem mem_cubes {k : ℕ} {Q : Finset (Pt b n)} : Q ∈ cubes b n k ↔ ∃ x, cyl k x = Q := by
  simp [cubes]

theorem cyl_mem_cubes (k : ℕ) (x : Pt b n) : cyl k x ∈ cubes b n k := mem_cubes.2 ⟨x, rfl⟩

theorem mem_allCubes {Q : Finset (Pt b n)} : Q ∈ allCubes b n ↔ ∃ k ≤ n, ∃ x, cyl k x = Q := by
  simp [allCubes, cubes]

theorem cyl_mem_allCubes {k : ℕ} (hk : k ≤ n) (x : Pt b n) : cyl k x ∈ allCubes b n :=
  mem_allCubes.2 ⟨k, hk, x, rfl⟩

theorem cube_eq_of_mem {k : ℕ} {Q : Finset (Pt b n)} (hQ : Q ∈ cubes b n k) {x : Pt b n}
    (hx : x ∈ Q) : Q = cyl k x := by
  obtain ⟨z, rfl⟩ := mem_cubes.1 hQ
  exact (cyl_eq hx).symm

/-- Functions which are constant on the cubes of level `k`. -/
def Loc (k : ℕ) (a : Pt b n → ℝ) : Prop := ∀ x y, y ∈ cyl k x → a y = a x

theorem Loc.mono {j k : ℕ} (hjk : j ≤ k) {a : Pt b n → ℝ} (ha : Loc j a) : Loc k a :=
  fun x y hy => ha x y (cyl_anti hjk x hy)

/-- The average of `f` over `Q` with respect to the weight `σ`. -/
noncomputable def wmean (σ : Pt b n → ℝ) (Q : Finset (Pt b n)) (f : Pt b n → ℝ) : ℝ :=
  (∑ y ∈ Q, σ y * f y) / ∑ y ∈ Q, σ y

/-- The average of `f` over `Q`. -/
noncomputable def mean (Q : Finset (Pt b n)) (f : Pt b n → ℝ) : ℝ := wmean (fun _ => 1) Q f

theorem mean_eq (Q : Finset (Pt b n)) (f : Pt b n → ℝ) : mean Q f = (∑ y ∈ Q, f y) / Q.card := by
  simp [mean, wmean]

theorem mean_mul_card {k : ℕ} (x : Pt b n) (f : Pt b n → ℝ) :
    mean (cyl k x) f * (cyl k x).card = ∑ y ∈ cyl k x, f y := by
  rw [mean_eq, div_mul_cancel₀ _ (card_cyl_pos k x).ne']

section
variable {σ : Pt b n → ℝ}

theorem mass_pos (hσ : ∀ x, 0 < σ x) (k : ℕ) (x : Pt b n) : 0 < ∑ y ∈ cyl k x, σ y :=
  Finset.sum_pos (fun y _ => hσ y) ⟨x, self_mem_cyl k x⟩

theorem loc_wmean (σ : Pt b n → ℝ) (k : ℕ) (f : Pt b n → ℝ) :
    Loc k fun x => wmean σ (cyl k x) f := fun x y hy => by simp only [cyl_eq hy]

theorem wmean_mono (hσ : ∀ x, 0 < σ x) {Q : Finset (Pt b n)} {f g : Pt b n → ℝ}
    (h : ∀ y ∈ Q, f y ≤ g y) : wmean σ Q f ≤ wmean σ Q g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (h y hy) (hσ y).le)
    (Finset.sum_nonneg fun y _ => (hσ y).le)

theorem wmean_congr {Q : Finset (Pt b n)} {f g : Pt b n → ℝ}
    (h : ∀ y ∈ Q, f y = g y) : wmean σ Q f = wmean σ Q g := by
  unfold wmean; rw [Finset.sum_congr rfl fun y hy => by rw [h y hy]]

theorem wmean_nonneg (hσ : ∀ x, 0 < σ x) {Q : Finset (Pt b n)} {f : Pt b n → ℝ}
    (h : ∀ y ∈ Q, 0 ≤ f y) : 0 ≤ wmean σ Q f :=
  div_nonneg (Finset.sum_nonneg fun y hy => mul_nonneg (hσ y).le (h y hy))
    (Finset.sum_nonneg fun y _ => (hσ y).le)

theorem wmean_const_mul (Q : Finset (Pt b n)) (c : ℝ) (f : Pt b n → ℝ) :
    wmean σ Q (fun y => c * f y) = c * wmean σ Q f := by
  unfold wmean; rw [← mul_div_assoc, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun y _ => by ring

theorem wmean_add (Q : Finset (Pt b n)) (f g : Pt b n → ℝ) :
    wmean σ Q (fun y => f y + g y) = wmean σ Q f + wmean σ Q g := by
  unfold wmean; rw [← add_div, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun y _ => by ring

theorem wmean_sum {ι : Type*} (I : Finset ι) (Q : Finset (Pt b n)) (f : ι → Pt b n → ℝ) :
    wmean σ Q (fun y => ∑ i ∈ I, f i y) = ∑ i ∈ I, wmean σ Q (f i) := by
  unfold wmean
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1; exact Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]

theorem wmean_const (hσ : ∀ x, 0 < σ x) (k : ℕ) (x : Pt b n) (c : ℝ) :
    wmean σ (cyl k x) (fun _ => c) = c := by
  unfold wmean; rw [← Finset.sum_mul, mul_comm, mul_div_assoc, div_self (mass_pos hσ k x).ne', mul_one]

theorem wmean_loc (hσ : ∀ x, 0 < σ x) {k : ℕ} {a : Pt b n → ℝ} (ha : Loc k a) (x : Pt b n) :
    wmean σ (cyl k x) a = a x := by
  rw [wmean_congr (g := fun _ => a x) fun y hy => ha x y hy, wmean_const hσ]

theorem wmean_loc_mul {k : ℕ} {a : Pt b n → ℝ} (ha : Loc k a) (f : Pt b n → ℝ) (x : Pt b n) :
    wmean σ (cyl k x) (fun y => a y * f y) = a x * wmean σ (cyl k x) f := by
  rw [← wmean_const_mul]; exact wmean_congr fun y hy => by rw [ha x y hy]

theorem wmean_last (hσ : ∀ x, 0 < σ x) (f : Pt b n → ℝ) (x : Pt b n) : wmean σ (cyl n x) f = f x := by
  rw [cyl_last]; simp [wmean, (hσ x).ne']

theorem abs_wmean_le (hσ : ∀ x, 0 < σ x) (Q : Finset (Pt b n)) (f : Pt b n → ℝ) :
    |wmean σ Q f| ≤ wmean σ Q fun y => |f y| := by
  unfold wmean
  rw [abs_div, abs_of_nonneg (Finset.sum_nonneg fun y _ => (hσ y).le : 0 ≤ ∑ y ∈ Q, σ y)]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
    (Finset.sum_nonneg fun y _ => (hσ y).le)
  exact Finset.sum_congr rfl fun y _ => by rw [abs_mul, abs_of_pos (hσ y)]

/-- Averaging does not change integrals over larger cubes, also after multiplication by a function
which is constant on the cubes of the averaging. -/
theorem sum_loc_wmean (hσ : ∀ x, 0 < σ x) {q k : ℕ} (hqk : q ≤ k) (z : Pt b n) {a : Pt b n → ℝ}
    (ha : Loc k a) (f : Pt b n → ℝ) :
    ∑ x ∈ cyl q z, σ x * (a x * wmean σ (cyl k x) f) = ∑ x ∈ cyl q z, σ x * (a x * f x) := by
  have e1 : ∀ x ∈ cyl q z, σ x * (a x * wmean σ (cyl k x) f)
      = ∑ y ∈ cyl q z, if y ∈ cyl k x then σ x * a x * (σ y * f y) / ∑ u ∈ cyl k x, σ u else 0 := by
    intro x hx
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (cyl_sub hqk hx),
      ← Finset.sum_div, ← Finset.mul_sum, wmean]
    ring
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  have e2 : ∀ x ∈ cyl q z, (if y ∈ cyl k x then σ x * a x * (σ y * f y) / ∑ u ∈ cyl k x, σ u else 0)
      = if x ∈ cyl k y then σ x * (a y * (σ y * f y) / ∑ u ∈ cyl k y, σ u) else 0 := by
    intro x _
    by_cases h : y ∈ cyl k x
    · have h' := mem_cyl_comm.1 h
      rw [if_pos h, if_pos h', cyl_eq h, ha x y h]; ring
    · have h' : x ∉ cyl k y := fun h' => h (mem_cyl_comm.1 h')
      rw [if_neg h, if_neg h']
  rw [Finset.sum_congr rfl e2, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.2 (cyl_sub hqk hy), ← Finset.sum_mul]
  field_simp [(mass_pos hσ k y).ne']

theorem sum_wmean (hσ : ∀ x, 0 < σ x) {q k : ℕ} (hqk : q ≤ k) (z : Pt b n) (f : Pt b n → ℝ) :
    ∑ x ∈ cyl q z, σ x * wmean σ (cyl k x) f = ∑ x ∈ cyl q z, σ x * f x := by
  simpa using sum_loc_wmean hσ hqk z (a := fun _ => 1) (fun _ _ _ => rfl) f

/-- The averages of averages. -/
theorem wmean_wmean (hσ : ∀ x, 0 < σ x) {q k : ℕ} (hqk : q ≤ k) (z : Pt b n) (f : Pt b n → ℝ) :
    wmean σ (cyl q z) (fun x => wmean σ (cyl k x) f) = wmean σ (cyl q z) f := by
  unfold wmean
  exact congrArg (· / _) (sum_wmean hσ hqk z f)

/-- The square of an average is at most the average of the square. -/
theorem wmean_sq_le (hσ : ∀ x, 0 < σ x) (k : ℕ) (x : Pt b n) (f : Pt b n → ℝ) :
    wmean σ (cyl k x) f ^ 2 ≤ wmean σ (cyl k x) fun y => f y ^ 2 := by
  set c := wmean σ (cyl k x) f with hc
  have h : 0 ≤ wmean σ (cyl k x) fun y => (f y - c) ^ 2 := wmean_nonneg hσ fun _ _ => sq_nonneg _
  have e : (fun y => (f y - c) ^ 2) = fun y => (f y ^ 2 + (-(2 * c)) * f y) + c ^ 2 := by
    funext y; ring
  rw [e, wmean_add, wmean_add, wmean_const_mul, wmean_const hσ, ← hc] at h
  nlinarith

end

theorem one_pos' : ∀ x : Pt b n, (0 : ℝ) < (fun _ => 1) x := fun _ => one_pos

theorem sum_mean {q k : ℕ} (hqk : q ≤ k) (z : Pt b n) (f : Pt b n → ℝ) :
    ∑ x ∈ cyl q z, mean (cyl k x) f = ∑ x ∈ cyl q z, f x := by
  simpa [mean] using sum_wmean one_pos' hqk z f

theorem sum_loc_mean {q k : ℕ} (hqk : q ≤ k) (z : Pt b n) {a : Pt b n → ℝ} (ha : Loc k a)
    (f : Pt b n → ℝ) : ∑ x ∈ cyl q z, a x * mean (cyl k x) f = ∑ x ∈ cyl q z, a x * f x := by
  simpa [mean] using sum_loc_wmean one_pos' hqk z ha f

theorem sum_cubes_sub {j k : ℕ} (hjk : j ≤ k) (x : Pt b n) (φ : Finset (Pt b n) → ℝ) :
    ∑ T ∈ (cubes b n k).filter (· ⊆ cyl j x), φ T
      = ∑ y ∈ cyl j x, φ (cyl k y) / (cyl k y).card := by
  have hm : ∀ y ∈ cyl j x, cyl k y ∈ (cubes b n k).filter (· ⊆ cyl j x) := fun y hy =>
    mem_filter.2 ⟨cyl_mem_cubes k y, cyl_sub hjk hy⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun T hT => ?_
  obtain ⟨hT1, hT2⟩ := mem_filter.1 hT
  obtain ⟨z, rfl⟩ := mem_cubes.1 hT1
  have e : (cyl j x).filter (fun y => cyl k y = cyl k z) = cyl k z := by
    ext y
    simp only [mem_filter]
    exact ⟨fun h => h.2 ▸ self_mem_cyl k y, fun h => ⟨hT2 h, cyl_eq h⟩⟩
  rw [Finset.sum_congr rfl (g := fun _ => φ (cyl k z) / (cyl k z).card)
    fun y hy => by rw [(mem_filter.1 hy).2], Finset.sum_const, e, nsmul_eq_mul]
  field_simp [(card_cyl_pos k z).ne']

open Classical in
/-- The weak type inequality for the maximal function of a nonnegative function on a cube. -/
theorem weak_type {q m : ℕ} (z : Pt b n) {F : Pt b n → ℝ} (hF : ∀ x, 0 ≤ F x) {c : ℝ} :
    c * ((cyl q z).filter fun y => ∃ k, q ≤ k ∧ k < m ∧ c ≤ mean (cyl k y) F).card
      ≤ ∑ x ∈ (cyl q z).filter (fun y => ∃ k, q ≤ k ∧ k < m ∧ c ≤ mean (cyl k y) F), F x := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    set P : ℕ → Pt b n → Prop := fun m y => ∃ k, q ≤ k ∧ k < m ∧ c ≤ mean (cyl k y) F with hP
    by_cases hqm : q ≤ m
    swap
    · have e : (cyl q z).filter (P (m + 1)) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun y _ => ?_
        rintro ⟨k, h1, h2, _⟩; omega
      change c * (((cyl q z).filter (P (m + 1))).card : ℝ) ≤ ∑ x ∈ (cyl q z).filter (P (m + 1)), F x
      rw [e]; simp
    have hs : (cyl q z).filter (P (m + 1)) = (cyl q z).filter (P m) ∪
        (cyl q z).filter (fun y => ¬ P m y ∧ c ≤ mean (cyl m y) F) := by
      ext y
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hy, k, h1, h2, h3⟩
        by_cases h : P m y
        · exact Or.inl ⟨hy, h⟩
        · refine Or.inr ⟨hy, h, ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h4 | rfl
          · exact absurd ⟨k, h1, h4, h3⟩ h
          · exact h3
      · rintro (⟨hy, k, h1, h2, h3⟩ | ⟨hy, _, h⟩)
        · exact ⟨hy, k, h1, by omega, h3⟩
        · exact ⟨hy, m, hqm, by omega, h⟩
    have hd : Disjoint ((cyl q z).filter (P m))
        ((cyl q z).filter (fun y => ¬ P m y ∧ c ≤ mean (cyl m y) F)) := by
      rw [Finset.disjoint_filter]; exact fun y _ h1 h2 => h2.1 h1
    have hloc : Loc m fun y => if ¬ P m y ∧ c ≤ mean (cyl m y) F then (1 : ℝ) else 0 := by
      intro x y hy
      have h1 : P m y ↔ P m x := by
        refine exists_congr fun k => and_congr_right fun _ => and_congr_right fun h => ?_
        rw [cyl_eq (cyl_anti h.le x hy)]
      simp only [h1, cyl_eq hy]
    have h2 := sum_loc_mean hqm z hloc F
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter] at h2
    rw [hs, Finset.card_union_of_disjoint hd, Finset.sum_union hd, Nat.cast_add, mul_add]
    refine add_le_add ih ?_
    rw [← h2, mul_comm, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun y hy => (mem_filter.1 hy).2.2

open Classical in
theorem weak_type_le {q : ℕ} (z : Pt b n) {F : Pt b n → ℝ} (hF : ∀ x, 0 ≤ F x) {c : ℝ} :
    c * ((cyl q z).filter fun y => ∃ k, q ≤ k ∧ k ≤ n ∧ c ≤ mean (cyl k y) F).card
      ≤ ∑ x ∈ cyl q z, F x := by
  have h := weak_type (q := q) (m := n + 1) z hF (c := c)
  simp only [Nat.lt_succ_iff] at h
  exact h.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => hF x)

open Classical in
/-- The form of the weak type inequality used for stopping: the set where some average exceeds
`a` times a bound `A` for the average over the whole cube. -/
theorem weak_type_stop {q : ℕ} (z : Pt b n) {F : Pt b n → ℝ} (hF : ∀ x, 0 ≤ F x) {a A : ℝ}
    (ha : 0 < a) (hA : 0 ≤ A) (hFA : ∑ x ∈ cyl q z, F x ≤ A * (cyl q z).card) :
    a * ((cyl q z).filter fun y => ∃ k, q ≤ k ∧ k ≤ n ∧ a * A < mean (cyl k y) F).card
      ≤ (cyl q z).card := by
  rcases hA.eq_or_lt with rfl | hA
  · have h0 : ∑ x ∈ cyl q z, F x = 0 :=
      le_antisymm (by simpa using hFA) (Finset.sum_nonneg fun x _ => hF x)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hF x).1 h0
    rw [Finset.filter_eq_empty_iff.2]
    · simp
    · rintro y hy ⟨k, hk, _, h⟩
      have : mean (cyl k y) F = 0 := by
        rw [mean_eq, Finset.sum_eq_zero fun x hx => h1 x (cyl_sub hk hy hx), zero_div]
      rw [this] at h; simp at h
  · have h := weak_type_le (q := q) z hF (c := a * A)
    have hs : ((cyl q z).filter fun y => ∃ k, q ≤ k ∧ k ≤ n ∧ a * A < mean (cyl k y) F).card
        ≤ ((cyl q z).filter fun y => ∃ k, q ≤ k ∧ k ≤ n ∧ a * A ≤ mean (cyl k y) F).card :=
      Finset.card_le_card fun y hy => by
        rw [mem_filter] at *
        obtain ⟨h1, k, h2, h3, h4⟩ := hy
        exact ⟨h1, k, h2, h3, h4.le⟩
    have hs' : (((cyl q z).filter fun y => ∃ k, q ≤ k ∧ k ≤ n ∧ a * A < mean (cyl k y) F).card : ℝ)
        ≤ ((cyl q z).filter fun y => ∃ k, q ≤ k ∧ k ≤ n ∧ a * A ≤ mean (cyl k y) F).card := by
      exact_mod_cast hs
    have h3 : A * (a * ((cyl q z).filter fun y => ∃ k, q ≤ k ∧ k ≤ n ∧ a * A < mean (cyl k y) F).card)
        ≤ A * (cyl q z).card := by
      calc _ = a * A * ((cyl q z).filter fun y => ∃ k, q ≤ k ∧ k ≤ n ∧ a * A < mean (cyl k y) F).card := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs' (by positivity)
        _ ≤ _ := h
        _ ≤ _ := hFA
    exact le_of_mul_le_mul_left h3 hA

end SparseA2Haar
