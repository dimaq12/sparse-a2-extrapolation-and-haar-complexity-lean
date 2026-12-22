import SparseA2Haar.Weighted

/-!
# Optimality of the exponent

For every `1 < p < ∞`, a chain of nested intervals and an explicit weight on the binary tree for which the
norm of the sparse operator is at least one half of `[w]_{A_p}` to the power `max 1 (1 / (p - 1))`.
-/

open Finset

namespace SparseA2Haar

variable {n : ℕ}

/-- The leftmost point of the binary tree. -/
def origin (n : ℕ) : Pt 2 n := fun _ => 0

/-- The number of leading zeros. -/
def lead (x : Pt 2 n) : ℕ := Nat.findGreatest (fun k => x ∈ cyl k (origin n)) n

theorem lead_le (x : Pt 2 n) : lead x ≤ n := Nat.findGreatest_le n

theorem mem_origin_iff {k : ℕ} (hk : k ≤ n) (x : Pt 2 n) : x ∈ cyl k (origin n) ↔ k ≤ lead x := by
  constructor
  · exact fun h => Nat.le_findGreatest hk h
  · intro h
    have h0 : x ∈ cyl (lead x) (origin n) :=
      Nat.findGreatest_spec (P := fun k => x ∈ cyl k (origin n)) (Nat.zero_le n)
        (by rw [cyl_zero]; exact mem_univ x)
    exact cyl_anti h _ h0

/-- The weight `2 ^ lead`, a discrete version of `1 / x`. -/
noncomputable def pw (x : Pt 2 n) : ℝ := 2 ^ lead x

theorem pw_pos (x : Pt 2 n) : 0 < pw x := by unfold pw; positivity

theorem sum_pw : ∀ d m : ℕ, m + d = n →
    ∑ x ∈ cyl m (origin n), pw x = 2 ^ n * (1 + (d : ℝ) / 2) := by
  intro d
  induction d with
  | zero =>
    intro m hm
    obtain rfl : m = n := by omega
    have : lead (origin m) = m :=
      le_antisymm (lead_le _) ((mem_origin_iff le_rfl _).1 (self_mem_cyl m _))
    rw [cyl_last, Finset.sum_singleton, pw, this]; simp
  | succ d ih =>
    intro m hm
    have hsub := cyl_anti (Nat.le_succ m) (origin n)
    rw [← Finset.sum_sdiff hsub, ih (m + 1) (by omega)]
    have h1 : ∀ x ∈ cyl m (origin n) \ cyl (m + 1) (origin n), pw x = 2 ^ m := by
      intro x hx
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hx
      rw [mem_origin_iff (by omega)] at h1 h2
      rw [pw, show lead x = m by omega]
    have hc : ((cyl m (origin n) \ cyl (m + 1) (origin n)).card : ℝ) = 2 ^ d := by
      rw [Finset.cast_card_sdiff hsub, card_cyl (by omega), card_cyl (by omega),
        show n - m = d + 1 by omega, show n - (m + 1) = d by omega]
      push_cast; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hc,
      show n = m + (d + 1) by omega]
    push_cast; ring

theorem mean_pw {m : ℕ} (hm : m ≤ n) :
    mean (cyl m (origin n)) pw = 2 ^ m * (1 + ((n - m : ℕ) : ℝ) / 2) := by
  rw [mean_eq, sum_pw (n - m) m (by omega), card_cyl hm, div_eq_iff (by positivity)]
  push_cast
  rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' hm]

theorem apc_pw_le {p : ℝ} (hp : 1 < p) : apc p (pw : Pt 2 n → ℝ) ≤ 1 + (n : ℝ) / 2 := by
  have hp1 : 0 < p - 1 := by linarith
  have : Nonempty (Pt 2 n) := ⟨origin n⟩
  refine apc_le fun k hk x => ?_
  by_cases hx : x ∈ cyl k (origin n)
  · rw [cyl_eq hx, mean_pw hk]
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    have h1 : mean (cyl k (origin n)) (fun y => pw y ^ (-(1 / (p - 1)))) ≤ (2 ^ k : ℝ) ^ (-(1 / (p - 1))) := by
      rw [← wmean_const (one_pos' (b := 2) (n := n)) k (origin n) ((2 ^ k : ℝ) ^ (-(1 / (p - 1))))]
      refine wmean_mono one_pos' fun y hy => ?_
      refine Real.rpow_le_rpow_of_nonpos h2 ?_ (by have := one_div_pos.2 hp1; linarith)
      exact pow_le_pow_right₀ (by norm_num) ((mem_origin_iff hk y).1 hy)
    have h3 := Real.rpow_le_rpow (wmean_nonneg one_pos' fun y _ => Real.rpow_nonneg (pw_pos y).le _) h1 hp1.le
    rw [← Real.rpow_mul h2.le, neg_mul, one_div_mul_cancel hp1.ne', Real.rpow_neg_one] at h3
    calc _ ≤ 2 ^ k * (1 + ((n - k : ℕ) : ℝ) / 2) * (2 ^ k : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 1 + ((n - k : ℕ) : ℝ) / 2 := by field_simp
      _ ≤ _ := by
          have : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
          linarith
  · have hc : ∀ y ∈ cyl k x, pw y = pw x := by
      intro y hy
      have h1 : ∀ j ≤ k, (y ∈ cyl j (origin n) ↔ x ∈ cyl j (origin n)) := fun j hj => by
        have := cyl_eq (cyl_anti hj x hy)
        constructor
        · intro h; rw [← cyl_eq h, this]; exact self_mem_cyl j x
        · intro h; rw [← cyl_eq h, ← this]; exact self_mem_cyl j y
      have hx' := mt (mem_origin_iff hk x).2 hx
      have hy' := mt (mem_origin_iff hk y).2 (mt (h1 k le_rfl).1 hx)
      have e : lead y = lead x := by
        refine le_antisymm ?_ ?_
        · rw [← mem_origin_iff (lead_le y), ← h1 _ (by omega), mem_origin_iff (lead_le y)]
        · rw [← mem_origin_iff (lead_le x), h1 _ (by omega), mem_origin_iff (lead_le x)]
      rw [pw, pw, e]
    have e1 : mean (cyl k x) pw = pw x := by
      unfold mean; rw [wmean_congr hc, wmean_const one_pos']
    have e2 : mean (cyl k x) (fun y => pw y ^ (-(1 / (p - 1)))) = pw x ^ (-(1 / (p - 1))) := by
      unfold mean
      rw [wmean_congr (g := fun _ => pw x ^ (-(1 / (p - 1)))) fun y hy => by rw [hc y hy],
        wmean_const one_pos']
    rw [e1, e2, ← Real.rpow_mul (pw_pos x).le, neg_mul, one_div_mul_cancel hp1.ne', Real.rpow_neg_one,
      mul_inv_cancel₀ (pw_pos x).ne']
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

/-- The chain of the intervals containing the leftmost point. -/
def chain (n : ℕ) : Finset (Finset (Pt 2 n)) := (range (n + 1)).image fun k => cyl k (origin n)

theorem chain_sparse (n : ℕ) : Sparse (1 / 2) (chain n) := by
  classical
  refine ⟨?_, fun Q => Q.filter fun x => ∀ j ≤ n, x ∈ cyl j (origin n) → Q ⊆ cyl j (origin n), ?_, ?_⟩
  · intro Q hQ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hQ
    exact cyl_mem_allCubes (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) _
  · intro Q hQ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hQ
    have hk := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    refine ⟨Finset.filter_subset _ _, ?_⟩
    rcases hk.eq_or_lt with rfl | hk
    · have h1 : origin k ∈ (cyl k (origin k)).filter
          fun x => ∀ j ≤ k, x ∈ cyl j (origin k) → cyl k (origin k) ⊆ cyl j (origin k) :=
        Finset.mem_filter.2 ⟨self_mem_cyl k _, fun j hj _ => cyl_anti hj _⟩
      have h2 : (1 : ℝ) ≤ ((cyl k (origin k)).filter
          fun x => ∀ j ≤ k, x ∈ cyl j (origin k) → cyl k (origin k) ⊆ cyl j (origin k)).card := by
        exact_mod_cast Finset.card_pos.2 ⟨_, h1⟩
      refine le_trans ?_ h2
      rw [card_cyl le_rfl]; norm_num
    · have hsub := cyl_anti (Nat.le_succ k) (origin n)
      have h1 : cyl k (origin n) \ cyl (k + 1) (origin n) ⊆ (cyl k (origin n)).filter
          fun x => ∀ j ≤ n, x ∈ cyl j (origin n) → cyl k (origin n) ⊆ cyl j (origin n) := by
        intro x hx
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hx
        refine Finset.mem_filter.2 ⟨h1, fun j hj hxj => cyl_anti ?_ _⟩
        by_contra hc
        exact h2 (cyl_anti (show k + 1 ≤ j by omega) _ hxj)
      have h2 : ((cyl k (origin n) \ cyl (k + 1) (origin n)).card : ℝ) ≤ _ :=
        Nat.cast_le.2 (Finset.card_le_card h1)
      refine le_trans (le_of_eq ?_) h2
      rw [Finset.cast_card_sdiff hsub, card_cyl hk.le, card_cyl hk,
        show n - k = n - (k + 1) + 1 by omega]
      push_cast; ring
  · intro Q hQ P hP hne
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hP
    have hk := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hj := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    refine Finset.disjoint_left.2 fun x hx hy => hne ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hy
    exact (h2 j hj h3).antisymm (h4 k hk h1)

theorem chain_op (f : Pt 2 n → ℝ) (x : Pt 2 n) :
    sparseOp (chain n) f x = ∑ k ∈ range (n + 1),
      if x ∈ cyl k (origin n) then mean (cyl k (origin n)) (fun y => |f y|) else 0 := by
  unfold sparseOp chain
  rw [Finset.sum_image]
  intro k hk j hj h
  have hk := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_coe.1 hk))
  have hj := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_coe.1 hj))
  have h1 := congrArg Finset.card h
  simp only [card_cyl hk, card_cyl hj] at h1
  have := Nat.pow_right_injective le_rfl h1
  omega

theorem chain_one (x : Pt 2 n) : sparseOp (chain n) (fun _ => 1) x = lead x + 1 := by
  rw [chain_op]
  have h1 : ∀ k ∈ range (n + 1), (if x ∈ cyl k (origin n) then
      mean (cyl k (origin n)) (fun _ => |(1 : ℝ)|) else 0) = if k ≤ lead x then 1 else 0 := by
    intro k hk
    have hk := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have : mean (cyl k (origin n)) (fun _ => |(1 : ℝ)|) = 1 := by
      rw [abs_one]; exact wmean_const one_pos' k _ 1
    simp only [mem_origin_iff hk, this]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_one]
  have : (range (n + 1)).filter (fun k => k ≤ lead x) = range (lead x + 1) := by
    ext k; simp only [mem_filter, mem_range]; have := lead_le x; omega
  rw [this, Finset.card_range]; push_cast; ring

theorem chain_pw (x : Pt 2 n) : pw x * (1 + ((n : ℝ) - lead x) / 2) ≤ sparseOp (chain n) pw x := by
  have hl := lead_le x
  rw [chain_op]
  have h := Finset.single_le_sum (f := fun k => if x ∈ cyl k (origin n) then
    mean (cyl k (origin n)) (fun y => |pw y|) else 0) (fun k _ => by
      split_ifs
      · exact wmean_nonneg one_pos' fun _ _ => abs_nonneg _
      · exact le_rfl) (Finset.mem_range.2 (Nat.lt_succ_of_le hl))
  refine le_trans (le_of_eq ?_) h
  have e : (fun y : Pt 2 n => |pw y|) = pw := funext fun y => abs_of_pos (pw_pos y)
  simp only [(mem_origin_iff hl x).2 le_rfl, ite_true, e]
  rw [mean_pw hl, pw, Nat.cast_sub hl]

theorem sum_univ_pw : ∑ x : Pt 2 n, pw x = 2 ^ n * (1 + (n : ℝ) / 2) := by
  have := sum_pw (n := n) n 0 (by omega)
  rwa [cyl_zero] at this

theorem sum_lead_pw :
    ∑ x : Pt 2 n, ((lead x : ℝ) + 1) * pw x = 2 ^ n * ((n + 1) * (n + 4) / 4) := by
  have h1 : ∀ x : Pt 2 n, ((lead x : ℝ) + 1) * pw x
      = ∑ k ∈ range (n + 1), if x ∈ cyl k (origin n) then pw x else 0 := by
    intro x
    rw [← chain_one, chain_op, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : mean (cyl k (origin n)) (fun _ => |(1 : ℝ)|) = 1 := by
      rw [abs_one]; exact wmean_const one_pos' k _ 1
    split_ifs
    · rw [this, one_mul]
    · rw [zero_mul]
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
  have h2 : ∀ k ∈ range (n + 1), ∑ x : Pt 2 n, (if x ∈ cyl k (origin n) then pw x else 0)
      = 2 ^ n * (1 + ((n : ℝ) - k) / 2) := by
    intro k hk
    have hk := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      sum_pw (n - k) k (by omega), Nat.cast_sub hk]
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
  congr 1
  have h3 : ∀ m : ℕ, ∑ k ∈ range m, (1 + ((n : ℝ) - k) / 2) = m * (1 + n / 2) - m * (m - 1) / 4 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [h3]; push_cast; ring

/-- A lower bound for a weighted norm through the weighted mean. -/
theorem wnorm_ge_of_mean {b : ℕ} {p : ℝ} (hp : 1 < p) {w φ : Pt b n → ℝ} (hw : ∀ x, 0 < w x)
    (hφ : ∀ x, 0 ≤ φ x) {a : ℝ} (h : a * ∑ x, w x ≤ ∑ x, φ x * w x) :
    a * wnorm p w (fun _ => 1) ≤ wnorm p w φ := by
  have hp0 : 0 < p := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  rcases isEmpty_or_nonempty (Pt b n) with he | ⟨⟨z⟩⟩
  · simp [wnorm, Real.zero_rpow (inv_ne_zero hp0.ne')]
  have hW : 0 < ∑ x, w x := Finset.sum_pos (fun x _ => hw x) ⟨z, mem_univ z⟩
  have hh := holder_w hpq (w := w) (f := φ) (g := fun _ => 1) hw hφ fun _ => zero_le_one
  simp only [mul_one, Real.one_rpow, one_mul] at hh
  have e1 : wnorm p w (fun _ => 1) = (∑ x, w x) ^ (1 / p) := by
    simp [wnorm]
  have e2 : wnorm p w φ = (∑ x, φ x ^ p * w x) ^ (1 / p) := by
    unfold wnorm; congr 1; exact Finset.sum_congr rfl fun x _ => by rw [abs_of_nonneg (hφ x)]
  rw [e1, e2]
  refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hW (1 / (p / (p - 1))))
  refine le_trans (le_of_eq ?_) (h.trans hh)
  rw [mul_assoc, ← Real.rpow_add hW]
  have := hpq.inv_add_inv_eq_one
  rw [one_div, one_div, this, Real.rpow_one]

/-- **The extremal example.**  For every `1 < p < ∞` and every depth `n` there are a weight, a sparse
family and a function for which the sparse operator has norm at least `(1 + n / 2) / 2`, while the
characteristic to the power `max 1 (1 / (p - 1))` is at most `1 + n / 2`. -/
theorem sharp_example {p : ℝ} (hp : 1 < p) (n : ℕ) :
    ∃ (w : Pt 2 n → ℝ) (S : Finset (Finset (Pt 2 n))) (f : Pt 2 n → ℝ), (∀ x, 0 < w x) ∧
      Sparse (1 / 2) S ∧ 0 < wnorm p w f ∧ apc p w ^ max 1 (1 / (p - 1)) ≤ 1 + (n : ℝ) / 2 ∧
      (1 + (n : ℝ) / 2) / 2 * wnorm p w f ≤ wnorm p w (sparseOp S f) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have : Nonempty (Pt 2 n) := ⟨origin n⟩
  have hV : 0 < ∑ x : Pt 2 n, pw x := by rw [sum_univ_pw]; positivity
  have hone : 0 < wnorm p (pw : Pt 2 n → ℝ) (fun _ => 1) := by
    have : wnorm p (pw : Pt 2 n → ℝ) (fun _ => 1) = (∑ x : Pt 2 n, pw x) ^ (1 / p) := by simp [wnorm]
    rw [this]; exact Real.rpow_pos_of_pos hV _
  rcases le_total 2 p with h2 | h2
  · refine ⟨pw, chain n, fun _ => 1, pw_pos, chain_sparse n, hone, ?_, ?_⟩
    · rw [max_eq_left ((div_le_one hp1).2 (by linarith)), Real.rpow_one]; exact apc_pw_le hp
    · refine wnorm_ge_of_mean hp pw_pos (sparseOp_nonneg _ _) ?_
      simp only [chain_one]
      rw [sum_lead_pw, sum_univ_pw]
      have : (0 : ℝ) < 2 ^ n := by positivity
      nlinarith [mul_nonneg this.le hn, mul_nonneg this.le (mul_nonneg hn hn)]
  · have hw : ∀ x : Pt 2 n, 0 < pw x ^ (1 - p) := fun x => Real.rpow_pos_of_pos (pw_pos x) _
    have hq1 : 1 < p / (p - 1) := (one_lt_div hp1).2 (by linarith)
    have e1 : p / (p - 1) - 1 = 1 / (p - 1) := by field_simp; ring
    have e2 : p / (p - 1) / (p / (p - 1) - 1) = p := by rw [e1]; field_simp
    have e : ∀ x : Pt 2 n, pw x ^ p * pw x ^ (1 - p) = pw x := fun x => by
      rw [← Real.rpow_add (pw_pos x), show p + (1 - p) = 1 by ring, Real.rpow_one]
    have hnorm : ∀ φ : Pt 2 n → ℝ, (∀ x, 0 ≤ φ x) →
        wnorm p (fun x => pw x ^ (1 - p)) (fun x => pw x * φ x) = wnorm p pw φ := by
      intro φ hφ
      unfold wnorm
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [abs_mul, abs_of_pos (pw_pos x), Real.mul_rpow (pw_pos x).le (abs_nonneg _), mul_right_comm, e,
        mul_comm]
    have hf : wnorm p (fun x : Pt 2 n => pw x ^ (1 - p)) pw = wnorm p (pw : Pt 2 n → ℝ) fun _ => 1 := by
      have := hnorm (fun _ => 1) fun _ => zero_le_one
      simpa using this
    refine ⟨fun x => pw x ^ (1 - p), chain n, pw, hw, chain_sparse n, by rw [hf]; exact hone, ?_, ?_⟩
    · have h3 := apc_dual (n := n) hq1 pw_pos
      rw [e2, show 1 / (p / (p - 1) - 1) = p - 1 by rw [e1]; field_simp] at h3
      rw [max_eq_right ((one_le_div hp1).2 (by linarith))]
      have h4 := Real.rpow_le_rpow (zero_le_one.trans (one_le_apc hp hw)) h3 (one_div_nonneg.2 hp1.le)
      have h5 : 0 ≤ apc (p / (p - 1)) (pw : Pt 2 n → ℝ) :=
        zero_le_one.trans (one_le_apc hq1 pw_pos)
      rw [← Real.rpow_mul h5, mul_one_div_cancel hp1.ne', Real.rpow_one] at h4
      exact h4.trans (apc_pw_le hq1)
    · let ψ : Pt 2 n → ℝ := fun x => 1 + ((n : ℝ) - lead x) / 2
      have hψ : ∀ x, 0 ≤ ψ x := fun x => by
        have : (lead x : ℝ) ≤ n := by exact_mod_cast lead_le x
        simp only [ψ]; linarith
      rw [hf]
      refine le_trans ?_ (wnorm_mono hp0 hw (f := fun x => pw x * ψ x) fun x => ?_)
      · rw [hnorm ψ hψ]
        refine wnorm_ge_of_mean hp pw_pos hψ ?_
        have h6 : ∑ x : Pt 2 n, ψ x * pw x
            = (3 / 2 + (n : ℝ) / 2) * ∑ x : Pt 2 n, pw x
              - 1 / 2 * ∑ x : Pt 2 n, ((lead x : ℝ) + 1) * pw x := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ => by simp only [ψ]; ring
        rw [h6, sum_lead_pw, sum_univ_pw]
        have : (0 : ℝ) < 2 ^ n := by positivity
        nlinarith [mul_nonneg this.le hn, mul_nonneg this.le (mul_nonneg hn hn)]
      · rw [abs_of_nonneg (mul_nonneg (pw_pos x).le (hψ x)), abs_of_nonneg (sparseOp_nonneg _ _ x)]
        exact chain_pw x

/-- **Optimality of the exponent.**  If the sparse operators are bounded on `L^p(w)` by `C [w]^γ`, uniformly
over the binary trees, the weights and the `1/2`-sparse families, then `γ ≥ max 1 (1 / (p - 1))`. -/
theorem exponent_optimal {p : ℝ} (hp : 1 < p) {C γ : ℝ}
    (h : ∀ (n : ℕ) (w : Pt 2 n → ℝ), (∀ x, 0 < w x) → ∀ S : Finset (Finset (Pt 2 n)),
      Sparse (1 / 2) S → ∀ f, wnorm p w (sparseOp S f) ≤ C * apc p w ^ γ * wnorm p w f) :
    max 1 (1 / (p - 1)) ≤ γ := by
  by_contra hc
  have hc := not_le.1 hc
  set M := max 1 (1 / (p - 1)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  set δ := max γ 0 / M with hδ
  have hδ0 : 0 ≤ δ := div_nonneg (le_max_right _ _) hM0.le
  have hδ1 : δ < 1 := (div_lt_one hM0).2 (max_lt hc hM0)
  have key : ∀ n : ℕ, (1 + (n : ℝ) / 2) ^ (1 - δ) ≤ 2 * C := by
    intro n
    obtain ⟨w, S, f, hw, hS, hf, hK, hlow⟩ := sharp_example hp n
    have : Nonempty (Pt 2 n) := ⟨origin n⟩
    have hK1 := one_le_apc hp hw
    have hy : (0 : ℝ) < 1 + (n : ℝ) / 2 := by positivity
    have h1 := le_of_mul_le_mul_right (hlow.trans (h n w hw S hS f)) hf
    have hKγ : 0 < apc p w ^ γ := Real.rpow_pos_of_pos (by linarith) _
    have hC : 0 < C := by
      by_contra hneg
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) hKγ.le
      linarith
    have h2 : apc p w ^ γ ≤ (1 + (n : ℝ) / 2) ^ δ := by
      calc apc p w ^ γ ≤ apc p w ^ (M * δ) :=
            Real.rpow_le_rpow_of_exponent_le hK1 (by
              rw [hδ, mul_div_cancel₀ _ hM0.ne']; exact le_max_left _ _)
        _ = (apc p w ^ M) ^ δ := Real.rpow_mul (by linarith) _ _
        _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hK hδ0
    have h3 : (1 + (n : ℝ) / 2) / 2 ≤ C * (1 + (n : ℝ) / 2) ^ δ :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hC.le)
    rw [Real.rpow_sub hy, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos hy _)]
    linarith
  have hlim : Filter.Tendsto (fun n : ℕ => (1 + (n : ℝ) / 2) ^ (1 - δ)) Filter.atTop Filter.atTop := by
    refine (tendsto_rpow_atTop (by linarith)).comp ?_
    exact Filter.tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
  obtain ⟨n, hn⟩ := (hlim.eventually_gt_atTop (2 * C)).exists
  exact absurd (key n) (not_le.2 hn)

end SparseA2Haar
