module

public import Proofs.valuation_extension_complex

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open bounded_height_framework_2.gaussian_theta_transformations.Dual IntermediateField
open scoped NNReal

namespace valuation_witnessed_algebraic_independence

theorem valuation_tie_from_vanishing_sum {K : Type} [Field K] (v : Valuation K ℝ≥0) {ι : Type} {s : Finset ι} {t : ι → K}
    (hs : ∑ i ∈ s, t i = 0) (kernel_nonzero : ∃ i ∈ s, t i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ v (t i) = v (t j) ∧ t i ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀, h_kernel_nonzero⟩ := kernel_nonzero
  obtain ⟨k, hk, h_conclusion⟩ := Finset.exists_max_image s (fun i => v (t i)) ⟨i₀, hi₀⟩
  have transition_matrix_existence : t k ≠ 0 := by
    intro h0
    have h := h_conclusion i₀ hi₀
    rw [h0, map_zero, nonpos_iff_eq_zero, map_eq_zero] at h
    exact h_kernel_nonzero h
  have h_prod_bound : ∑ i ∈ s.erase k, t i = -t k := by
    rw [← Finset.add_sum_erase s t hk] at hs
    linear_combination hs
  have h_r_ne_zero_2 : (s.erase k).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.sum_empty] at h_prod_bound
    exact transition_matrix_existence (neg_eq_zero.mp h_prod_bound.symm)
  obtain ⟨j, hj, h_max_image_6⟩ := Finset.exists_max_image (s.erase k) (fun i => v (t i)) h_r_ne_zero_2
  have hle : v (t k) ≤ v (t j) := by
    have h := v.map_sum_le (s := s.erase k) (f := t) (g := v (t j)) h_max_image_6
    rwa [h_prod_bound, Valuation.map_neg] at h
  exact ⟨k, hk, j, Finset.mem_of_mem_erase hj, (Finset.ne_of_mem_erase hj).symm,
    le_antisymm hle (h_conclusion j (Finset.mem_of_mem_erase hj)), transition_matrix_existence⟩

variable [Algebra dual_algebraic_closure_Q ℂ]

theorem exists_algebraically_independent_theta (J : Type) [Finite J] : ∃ T : J → ℂ, AlgebraicIndependent dual_algebraic_closure_Q T := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis'.{0} dual_algebraic_closure_Q ℂ
  have hQ : Cardinal.mk dual_algebraic_closure_Q ≤ Cardinal.aleph0 := by
    simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ dual_algebraic_closure_Q
  have : Infinite ι := by
    by_contra hι
    have : Finite ι := not_infinite_iff_finite.mp hι
    have hC : Cardinal.mk ℂ ≤ Cardinal.aleph0 := by
      rcases isEmpty_or_nonempty ι with hι | hι
      · have : Algebra.IsAlgebraic dual_algebraic_closure_Q ℂ := hx.isEmpty_iff_isAlgebraic.mp hι
        exact (Algebra.IsAlgebraic.cardinalMk_le_max dual_algebraic_closure_Q ℂ).trans (max_le hQ le_rfl)
      · have h := hx.lift_cardinalMk_eq_max_lift
        simp only [Cardinal.lift_id] at h
        rw [h]
        exact max_le (max_le hQ Cardinal.mk_le_aleph0) le_rfl
    rw [Cardinal.mk_complex] at hC
    exact absurd hC (not_le.mpr Cardinal.aleph0_lt_continuum)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  exact ⟨x ∘ (Infinite.natEmbedding ι ∘ Fin.val ∘ e),
    hx.1.comp _ ((Infinite.natEmbedding ι).injective.comp (Fin.val_injective.comp e.injective))⟩

theorem determinant_normal_form (k : verification_structure_A) (extend : valuation_extends_to_complex) (s : ultrametric_data) (n : ℕ) :
    ∃ (w : Valuation ℂ ℝ≥0) (T : Fin n → ℂ), valuation_formula_valuation_extension_main_theorems s w T := by
  obtain ⟨T₀, hT₀⟩ := exists_algebraically_independent_theta (Fin n)
  let F := adjoin dual_algebraic_closure_Q (Set.range T₀)
  let T : Fin n → F := fun i => ⟨T₀ i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hT : AlgebraicIndependent dual_algebraic_closure_Q T := AlgebraicIndependent.of_comp F.val hT₀
  have htop : adjoin dual_algebraic_closure_Q (Set.range T) = ⊤ := by
    apply map_injective F.val
    rw [adjoin_map, ← Set.range_comp]
    ext x
    rw [mem_map]
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, trivial, rfl⟩
    · rintro ⟨y, -, rfl⟩
      exact y.2
  obtain ⟨v, ratio_le_sum_cross⟩ := k.dual_frame_valuation_extension_dual_height_bound_instances dual_algebraic_closure_Q F n T s.v hT htop
  obtain ⟨w, hw⟩ := extend F (algebraMap F ℂ) v
  refine ⟨w, T₀, fun P => ?_⟩
  have hP : MvPolynomial.aeval T₀ P = algebraMap F ℂ (MvPolynomial.aeval T P) := by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  rw [hP, hw, ratio_le_sum_cross]

variable {s : ultrametric_data} {w : Valuation ℂ ℝ≥0}

theorem invariant_under_reindexing_valuation_witnessed_algebraic_independence {n : ℕ} {T : Fin n → ℂ} (h : valuation_formula_valuation_extension_main_theorems s w T) {J : Type} (e : J ≃ Fin n) :
    valuation_formula_valuation_extension_main_theorems s w (T ∘ e) := by
  classical
  intro P
  rw [← MvPolynomial.aeval_rename, h, MvPolynomial.support_rename_of_injective e.injective, Finset.sup_image]
  refine Finset.sup_congr rfl fun d _ => ?_
  simp [MvPolynomial.coeff_rename_mapDomain _ e.injective]

variable {J : Type} {T : J → ℂ}

theorem valuation_of_aeval_bounded (h : valuation_formula_valuation_extension_main_theorems s w T) (P : MvPolynomial J dual_algebraic_closure_Q) : ∃ c, w (MvPolynomial.aeval T P) = s.v c := by
  rw [h]
  rcases P.support.eq_empty_or_nonempty with hP | hP
  · exact ⟨0, by simp [hP]⟩
  · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup _ hP fun d => s.v (P.coeff d)
    exact ⟨_, hd⟩

theorem valuation_of_adjoin_element_bounded (h : valuation_formula_valuation_extension_main_theorems s w T) {x : ℂ} (hx : x ∈ adjoin dual_algebraic_closure_Q (Set.range T)) : ∃ c, w x = s.v c := by
  obtain ⟨r, hr, q, hq, rfl⟩ := mem_adjoin_iff_div.mp hx
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hq
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hq
  obtain ⟨a, ha⟩ := valuation_of_aeval_bounded h P
  obtain ⟨b, hb⟩ := valuation_of_aeval_bounded h Q
  exact ⟨a / b, by rw [map_div₀, map_div₀]; exact congrArg₂ (· / ·) ha hb⟩

theorem valuation_of_witnessed_element_bounded (h : valuation_formula_valuation_extension_main_theorems s w T) {y : ℂ} (hy : algebraic_over_adjoined T y) : ∃ c, w y = s.v c := by
  by_cases hy0 : y = 0
  · exact ⟨0, by simp [hy0]⟩
  obtain ⟨p, hp0, hpy⟩ := hy
  let t : ℕ → ℂ := fun i => (p.coeff i : ℂ) * y ^ i
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), t i = 0 := by
    rw [Polynomial.aeval_eq_sum_range] at hpy
    simpa [t, Algebra.smul_def] using hpy
  have kernel_nonzero : ∃ i ∈ Finset.range (p.natDegree + 1), t i ≠ 0 :=
    ⟨p.natDegree, by simp, mul_ne_zero (by simpa using hp0) (pow_ne_zero _ hy0)⟩
  obtain ⟨i, -, j, -, hij, heq, hti⟩ := valuation_tie_from_vanishing_sum w hsum kernel_nonzero
  have main_theorem_conjugation_vanishing : t j ≠ 0 := by
    rw [← (map_ne_zero w), ← heq, map_ne_zero]
    exact hti
  have hwy : w y ≠ 0 := by rwa [map_ne_zero]
  have key : ∀ i j, i < j → w (t i) = w (t j) → t j ≠ 0 → ∃ c, w y = s.v c := by
    intro i j hlt heq main_theorem_conjugation_vanishing
    have coeff_tsum_eq : (p.coeff j : ℂ) ≠ 0 := left_ne_zero_of_mul main_theorem_conjugation_vanishing
    obtain ⟨a, ha⟩ := valuation_of_adjoin_element_bounded h (p.coeff i).2
    obtain ⟨b, hb⟩ := valuation_of_adjoin_element_bounded h (p.coeff j).2
    have corollary_Q : s.v b ≠ 0 := by rw [← hb, map_ne_zero]; exact coeff_tsum_eq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hm : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have e1 : s.v a = s.v b * w y ^ (m + 1) := by
      have h2 : s.v a * w y ^ i = s.v b * w y ^ (m + 1) * w y ^ i := by
        simp only [t, map_mul, map_pow, ha, hb] at heq
        rw [heq]
        ring
      exact mul_right_cancel₀ (pow_ne_zero _ hwy) h2
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (a / b) (Nat.pos_of_ne_zero hm)
    refine ⟨r, (pow_left_inj₀ zero_le zero_le hm).mp ?_⟩
    rw [← map_pow s.v, hr, map_div₀, e1, mul_div_cancel_left₀ _ corollary_Q]
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt heq main_theorem_conjugation_vanishing
  · exact key j i hlt heq.symm hti

theorem implies_algebraic_independence (h : valuation_formula_valuation_extension_main_theorems s w T) : AlgebraicIndependent dual_algebraic_closure_Q T := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra kernel_nonzero
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp kernel_nonzero
  have hle := Finset.le_sup (f := fun d => s.v (P.coeff d)) (MvPolynomial.mem_support_iff.mpr hd)
  rw [← h, hP, map_zero, nonpos_iff_eq_zero, map_eq_zero] at hle
  exact hd hle

theorem evaluation_on_constants (h : valuation_formula_valuation_extension_main_theorems s w T) (c : dual_algebraic_closure_Q) : w (algebraMap dual_algebraic_closure_Q ℂ c) = s.v c := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  have h1 := h (MvPolynomial.C c)
  rw [MvPolynomial.aeval_C] at h1
  rw [h1]
  simp [MvPolynomial.support_C, hc]

end valuation_witnessed_algebraic_independence

theorem valuation_witnessed_algebraic_independence.integral_element_valuation_le_one_valuation_extension_main_theorems (s : ultrametric_data) {c : dual_algebraic_closure_Q} (hc : IsIntegral ℤ c) : s.v c ≤ 1 :=
  (Valuation.integer.integers s.v).mem_of_integral (hc.tower_top (A := s.v.integer))

theorem main_implication_valuation_extension_main_theorems : verification_structure_A → valuation_extends_to_complex → valuation_algebraic_independence_characterization := by
  intro k extend _ s J _
  refine ⟨?_, fun w T h => ⟨valuation_witnessed_algebraic_independence.implies_algebraic_independence h, valuation_witnessed_algebraic_independence.evaluation_on_constants h,
    fun c hc => valuation_witnessed_algebraic_independence.integral_element_valuation_le_one_valuation_extension_main_theorems s hc, fun y hy => valuation_witnessed_algebraic_independence.valuation_of_witnessed_element_bounded h hy⟩⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  obtain ⟨w, T, hT⟩ := valuation_witnessed_algebraic_independence.determinant_normal_form k extend s n
  exact ⟨w, T ∘ e, valuation_witnessed_algebraic_independence.invariant_under_reindexing_valuation_witnessed_algebraic_independence hT e⟩

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
