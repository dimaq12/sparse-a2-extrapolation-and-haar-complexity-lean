import SparseA2Haar.Tree

/-!
# Sparse families and the stopping recursion

Sparse families of cubes, the Carleson packing condition, and a recursion which turns an estimate
outside an exceptional set of at most half the volume of each cube into a domination by a sparse sum.
-/

open Finset

namespace SparseA2Haar

variable {b n : ℕ}

/-- A family `S` of cubes is `η`-sparse if its members `Q` contain pairwise disjoint sets of
volume at least `η |Q|`. -/
def Sparse (η : ℝ) (S : Finset (Finset (Pt b n))) : Prop :=
  S ⊆ allCubes b n ∧ ∃ E : Finset (Pt b n) → Finset (Pt b n),
    (∀ Q ∈ S, E Q ⊆ Q ∧ η * Q.card ≤ (E Q).card) ∧
    ∀ Q ∈ S, ∀ P ∈ S, Q ≠ P → Disjoint (E Q) (E P)

/-- The positive operator attached to a family of cubes. -/
noncomputable def sparseOp (S : Finset (Finset (Pt b n))) (f : Pt b n → ℝ) (x : Pt b n) : ℝ :=
  ∑ Q ∈ S, if x ∈ Q then mean Q (fun y => |f y|) else 0

/-- Sparse families satisfy the Carleson packing condition with constant `1 / η`. -/
theorem Sparse.carleson {η : ℝ} {S : Finset (Finset (Pt b n))} (hS : Sparse η S)
    (Q : Finset (Pt b n)) : η * ∑ P ∈ S.filter (· ⊆ Q), (P.card : ℝ) ≤ Q.card := by
  obtain ⟨_, E, h1, h2⟩ := hS
  have hd : Set.PairwiseDisjoint (↑(S.filter (· ⊆ Q))) E := fun P hP R hR hne =>
    h2 P (mem_filter.1 hP).1 R (mem_filter.1 hR).1 hne
  have hsub : (S.filter (· ⊆ Q)).biUnion E ⊆ Q := Finset.biUnion_subset.2 fun P hP =>
    (h1 P (mem_filter.1 hP).1).1.trans (mem_filter.1 hP).2
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_biUnion hd] at h3
  rw [Finset.mul_sum]
  calc _ ≤ ∑ P ∈ S.filter (· ⊆ Q), ((E P).card : ℝ) :=
        Finset.sum_le_sum fun P hP => (h1 P (mem_filter.1 hP).1).2
    _ ≤ _ := by exact_mod_cast h3

/-- The stopping recursion.  Suppose that every cube `Q` has an exceptional subset `Ω` of at most
half its volume such that the truncated sums of `a` starting at the level of `Q` are bounded by
`Λ Q` as long as the last cube met is not contained in `Ω`.  Then all truncated sums are dominated by
the sum of `Λ` over a sparse family. -/
theorem stopping_recursion (a : ℕ → Pt b n → ℝ) (N : ℕ) (hN : N ≤ n) (Λ : Finset (Pt b n) → ℝ)
    (hΛ : ∀ Q ∈ allCubes b n, 0 ≤ Λ Q)
    (h : ∀ q ≤ n, ∀ z : Pt b n, ∃ Ω ⊆ cyl q z, 2 * Ω.card ≤ (cyl q z).card ∧
      ∀ x ∈ cyl q z, ∀ m, q < m → m ≤ N → ¬ cyl (m - 1) x ⊆ Ω →
        |∑ k ∈ Ico q m, a k x| ≤ Λ (cyl q z)) :
    ∀ q ≤ n, ∀ z : Pt b n, ∃ S, Sparse (1 / 2) S ∧ (∀ P ∈ S, P ⊆ cyl q z) ∧
      ∀ x ∈ cyl q z, ∀ m, q ≤ m → m ≤ N →
        |∑ k ∈ Ico q m, a k x| ≤ ∑ P ∈ S, if x ∈ P then Λ P else 0 := by
  classical
  intro q hq
  obtain ⟨r, hr⟩ : ∃ r, r = n - q := ⟨_, rfl⟩
  induction r using Nat.strong_induction_on generalizing q with
  | _ r ih =>
    intro z
    obtain ⟨Ω, hΩ, hcard, hest⟩ := h q hq z
    have hQpos : 0 < (cyl q z).card := Finset.card_pos.2 ⟨z, self_mem_cyl q z⟩
    -- the stopping level of a point of `Ω`
    have hex : ∀ x ∈ Ω, ∃ p, cyl p x ⊆ Ω := fun x hx =>
      ⟨n, by rw [cyl_last]; exact Finset.singleton_subset_iff.2 hx⟩
    let lev : Pt b n → ℕ := fun x => if hx : x ∈ Ω then Nat.find (hex x hx) else n
    have lev_sub : ∀ x ∈ Ω, cyl (lev x) x ⊆ Ω := fun x hx => by
      simp only [lev, hx, dif_pos]; exact Nat.find_spec (hex x hx)
    have lev_min : ∀ x ∈ Ω, ∀ j < lev x, ¬ cyl j x ⊆ Ω := fun x hx j hj => by
      simp only [lev, hx, dif_pos] at hj; exact Nat.find_min (hex x hx) hj
    have lev_le : ∀ x ∈ Ω, lev x ≤ n := fun x hx => by
      by_contra hc
      exact lev_min x hx n (not_le.1 hc) (by rw [cyl_last]; exact Finset.singleton_subset_iff.2 hx)
    have lev_gt : ∀ x ∈ Ω, q < lev x := fun x hx => by
      by_contra hc
      have h1 : cyl q z ⊆ Ω := by
        rw [← cyl_eq (hΩ hx)]; exact (cyl_anti (not_lt.1 hc) x).trans (lev_sub x hx)
      have := Finset.card_le_card h1
      omega
    have lev_const : ∀ x ∈ Ω, ∀ y ∈ cyl (lev x) x, lev y = lev x := by
      intro x hx y hy
      have hyΩ := lev_sub x hx hy
      refine le_antisymm ?_ ?_
      · by_contra hc
        exact lev_min y hyΩ _ (not_le.1 hc) (by rw [cyl_eq hy]; exact lev_sub x hx)
      · by_contra hc
        have hc := not_le.1 hc
        refine lev_min x hx _ hc ?_
        rw [← cyl_eq (cyl_anti hc.le x hy)]; exact lev_sub y hyΩ
    -- the stopping cubes
    let 𝓕 : Finset (Finset (Pt b n)) := Ω.image fun x => cyl (lev x) x
    have hF : ∀ J ∈ 𝓕, ∃ x ∈ Ω, J = cyl (lev x) x := fun J hJ => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hJ; exact ⟨x, hx, rfl⟩
    have hFeq : ∀ J ∈ 𝓕, ∀ y ∈ J, J = cyl (lev y) y := fun J hJ y hy => by
      obtain ⟨x, hx, rfl⟩ := hF J hJ
      rw [lev_const x hx y hy, cyl_eq hy]
    have hFΩ : ∀ J ∈ 𝓕, J ⊆ Ω := fun J hJ => by
      obtain ⟨x, hx, rfl⟩ := hF J hJ; exact lev_sub x hx
    have hch : ∀ J ∈ 𝓕, ∃ SE : Finset (Finset (Pt b n)) × (Finset (Pt b n) → Finset (Pt b n)),
        SE.1 ⊆ allCubes b n ∧ (∀ Q ∈ SE.1, SE.2 Q ⊆ Q ∧ (1 / 2 : ℝ) * Q.card ≤ (SE.2 Q).card) ∧
        (∀ Q ∈ SE.1, ∀ P ∈ SE.1, Q ≠ P → Disjoint (SE.2 Q) (SE.2 P)) ∧
        (∀ P ∈ SE.1, P ⊆ J) ∧ ∀ x ∈ J, ∀ m, lev x ≤ m → m ≤ N →
          |∑ k ∈ Ico (lev x) m, a k x| ≤ ∑ P ∈ SE.1, if x ∈ P then Λ P else 0 := by
      intro J hJ
      obtain ⟨x, hx, rfl⟩ := hF J hJ
      have h1 := lev_gt x hx
      have h2 := lev_le x hx
      obtain ⟨S, ⟨hS1, E, hE1, hE2⟩, hS2, hS3⟩ := ih (n - lev x) (by omega) (lev x) h2 rfl x
      exact ⟨(S, E), hS1, hE1, hE2, hS2, fun y hy m hm hmN => by
        rw [lev_const x hx y hy] at hm ⊢; exact hS3 y hy m hm hmN⟩
    choose! SE hSE1 hSE2 hSE3 hSE4 hSE5 using hch
    have hne : ∀ Q ∈ allCubes b n, Q.Nonempty := fun Q hQ => by
      obtain ⟨k, _, x, rfl⟩ := mem_allCubes.1 hQ; exact ⟨x, self_mem_cyl k x⟩
    have huniq : ∀ J ∈ 𝓕, ∀ J' ∈ 𝓕, ∀ P ∈ (SE J).1, P ⊆ J' → J' = J := by
      intro J hJ J' hJ' P hP hPJ
      obtain ⟨y, hy⟩ := hne P (hSE1 J hJ hP)
      rw [hFeq J hJ y (hSE4 J hJ P hP hy), hFeq J' hJ' y (hPJ hy)]
    have hQ' : ∀ J ∈ 𝓕, cyl q z ∉ (SE J).1 := by
      intro J hJ hc
      have := Finset.card_le_card ((hSE4 J hJ _ hc).trans (hFΩ J hJ))
      omega
    let S : Finset (Finset (Pt b n)) := insert (cyl q z) (𝓕.biUnion fun J => (SE J).1)
    let E : Finset (Pt b n) → Finset (Pt b n) := fun P =>
      if P = cyl q z then cyl q z \ Ω else 𝓕.biUnion fun J => if P ⊆ J then (SE J).2 P else ∅
    have hEQ : E (cyl q z) = cyl q z \ Ω := by simp only [E, ite_true]
    have hEJ : ∀ J ∈ 𝓕, ∀ P ∈ (SE J).1, E P = (SE J).2 P := by
      intro J hJ P hP
      have hPne : P ≠ cyl q z := fun hc => hQ' J hJ (hc ▸ hP)
      simp only [E, hPne, ite_false]
      ext y
      simp only [mem_biUnion]
      constructor
      · rintro ⟨J', hJ', hy⟩
        by_cases hPJ : P ⊆ J'
        · rw [huniq J hJ J' hJ' P hP hPJ] at hy
          simpa [hSE4 J hJ P hP] using hy
        · simp [hPJ] at hy
      · intro hy
        exact ⟨J, hJ, by simpa [hSE4 J hJ P hP] using hy⟩
    have hEsub : ∀ J ∈ 𝓕, ∀ P ∈ (SE J).1, E P ⊆ J := fun J hJ P hP => by
      rw [hEJ J hJ P hP]; exact (hSE2 J hJ P hP).1.trans (hSE4 J hJ P hP)
    have hmemS : ∀ P ∈ S, P = cyl q z ∨ ∃ J ∈ 𝓕, P ∈ (SE J).1 := fun P hP => by
      rcases Finset.mem_insert.1 hP with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa using h)
    refine ⟨S, ⟨?_, E, ?_, ?_⟩, ?_, ?_⟩
    · intro P hP
      rcases hmemS P hP with rfl | ⟨J, hJ, hP⟩
      · exact cyl_mem_allCubes hq z
      · exact hSE1 J hJ hP
    · intro P hP
      rcases hmemS P hP with rfl | ⟨J, hJ, hP⟩
      · refine ⟨by rw [hEQ]; exact Finset.sdiff_subset, ?_⟩
        rw [hEQ, Finset.cast_card_sdiff hΩ]
        have : (2 : ℝ) * Ω.card ≤ (cyl q z).card := by exact_mod_cast hcard
        linarith
      · rw [hEJ J hJ P hP]; exact hSE2 J hJ P hP
    · have hdis : ∀ J ∈ 𝓕, ∀ P ∈ (SE J).1, Disjoint (cyl q z \ Ω) (E P) := fun J hJ P hP =>
        Finset.disjoint_left.2 fun y hy hy' =>
          (Finset.mem_sdiff.1 hy).2 (hFΩ J hJ (hEsub J hJ P hP hy'))
      intro P hP R hR hPR
      rcases hmemS P hP with rfl | ⟨J, hJ, hP⟩ <;> rcases hmemS R hR with rfl | ⟨J', hJ', hR⟩
      · exact absurd rfl hPR
      · rw [hEQ]; exact hdis J' hJ' R hR
      · rw [hEQ]; exact (hdis J hJ P hP).symm
      · by_cases hJJ : J = J'
        · subst hJJ
          rw [hEJ J hJ P hP, hEJ J hJ R hR]; exact hSE3 J hJ P hP R hR hPR
        · refine Finset.disjoint_left.2 fun y hy hy' => hJJ ?_
          rw [hFeq J hJ y (hEsub J hJ P hP hy), hFeq J' hJ' y (hEsub J' hJ' R hR hy')]
    · intro P hP
      rcases hmemS P hP with rfl | ⟨J, hJ, hP⟩
      · exact subset_rfl
      · exact ((hSE4 J hJ P hP).trans (hFΩ J hJ)).trans hΩ
    · intro x hx m hqm hmN
      have hnn : ∀ P ∈ S, 0 ≤ if x ∈ P then Λ P else 0 := by
        intro P hP
        split_ifs
        · refine hΛ P ?_
          rcases hmemS P hP with rfl | ⟨J, hJ, hP⟩
          · exact cyl_mem_allCubes hq z
          · exact hSE1 J hJ hP
        · exact le_rfl
      have hQS : cyl q z ∈ S := Finset.mem_insert_self _ _
      have hfirst : Λ (cyl q z) ≤ ∑ P ∈ S, if x ∈ P then Λ P else 0 := by
        have := Finset.single_le_sum hnn hQS
        simpa [hx] using this
      rcases hqm.eq_or_lt with rfl | hqm
      · simpa using Finset.sum_nonneg hnn
      by_cases hxΩ : x ∈ Ω
      · by_cases hml : m ≤ lev x
        · exact (hest x hx m hqm hmN (lev_min x hxΩ _ (by omega))).trans hfirst
        · have hml := not_le.1 hml
          have hJ : cyl (lev x) x ∈ 𝓕 := Finset.mem_image.2 ⟨x, hxΩ, rfl⟩
          have hql := lev_gt x hxΩ
          rw [← Finset.sum_Ico_consecutive _ hql.le hml.le]
          have h1 := hest x hx (lev x) hql (by omega) (lev_min x hxΩ _ (by omega))
          have h2 := hSE5 _ hJ x (self_mem_cyl _ x) m hml.le hmN
          have h3 : Λ (cyl q z) + ∑ P ∈ (SE (cyl (lev x) x)).1, (if x ∈ P then Λ P else 0)
              ≤ ∑ P ∈ S, if x ∈ P then Λ P else 0 := by
            have hsub : insert (cyl q z) (SE (cyl (lev x) x)).1 ⊆ S := by
              refine Finset.insert_subset_insert _ ?_
              intro P hP
              exact Finset.mem_biUnion.2 ⟨_, hJ, hP⟩
            refine le_trans (le_of_eq ?_)
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun P hP _ => hnn P hP)
            rw [Finset.sum_insert (hQ' _ hJ)]; simp [hx]
          exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans h3)
      · exact (hest x hx m hqm hmN fun hc => hxΩ (hc (self_mem_cyl _ x))).trans hfirst

end SparseA2Haar
