module
public import Proofs.valuation_wronskian_properties
public import Proofs.trace_valuation_adjoin
public import Proofs.algebraic_independence_inversion
public import Proofs.monomial_adjoin_degree

@[expose] public section
namespace bounded_height_framework_2.distance_completeness

theorem trace_polynomial_representation_holds : alg_indep_inversion_adjoin := by
  intro k K _ _ _ n e τ f hτ hf
  classical
  have opaque_X_property_from_group_data : ∀ (O : ValuationSubring K) (x : K), x ∈ O → O.valuation x ≤ 1 := fun O x hx =>
    (O.valuation_le_one_iff x).2 hx
  have h0 : ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → (∀ i, τ i ∈ O) → f ∈ O := by
    intro O hk hO
    have := hf O hk 1 le_rfl fun i => opaque_X_property_from_group_data O _ (hO i)
    rw [one_pow] at this
    exact (O.valuation_le_one_iff f).1 this
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Fin n) k,
      MvPolynomial.aeval τ P = (Algebra.trace (IntermediateField.adjoin k (Set.range τ)) K f : K) := by
    have := alg_indep_inversion_adjoin.trace_of_valuation_bounded_element_in_adjoin hτ rfl h0
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨P, hP⟩ := this
    exact ⟨P, hP⟩
  refine ⟨P, fun i => ?_, hP.symm⟩
  have kernel_nonzero : τ i ≠ 0 := hτ.ne_zero i
  have hmem : (τ i)⁻¹ ^ e ∈ IntermediateField.adjoin k (Set.range τ) :=
    pow_mem (inv_mem (IntermediateField.subset_adjoin k _ (Set.mem_range_self i))) e
  have h1 : ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) →
      (∀ j, Function.update τ i (τ i)⁻¹ j ∈ O) → f * (τ i)⁻¹ ^ e ∈ O := by
    intro O hk hO
    have hi : O.valuation (τ i)⁻¹ ≤ 1 := opaque_X_property_from_group_data O _ (by simpa using hO i)
    rw [map_inv₀] at hi
    have hpos : O.valuation (τ i) ≠ 0 := by simpa using kernel_nonzero
    have hB : 1 ≤ O.valuation (τ i) := (inv_le_one₀ (zero_lt_iff.2 hpos)).1 hi
    have hb : ∀ j, O.valuation (τ j) ≤ O.valuation (τ i) := by
      intro j
      by_cases hj : j = i
      · rw [hj]
      · exact (opaque_X_property_from_group_data O _ (by simpa [Function.update_of_ne hj] using hO j)).trans hB
    have hf' := hf O hk _ hB hb
    rw [← O.valuation_le_one_iff, map_mul, map_pow, map_inv₀, inv_pow]
    exact mul_inv_le_one_of_le₀ hf' zero_le
  have h2 := alg_indep_inversion_adjoin.trace_of_valuation_bounded_element_in_adjoin (alg_indep_inversion_adjoin.algebraic_independent_invert_one_element hτ i)
    (alg_indep_inversion_adjoin.adjoin_invariant_under_inverting_one_element τ i).symm h1
  let c : IntermediateField.adjoin k (Set.range τ) := ⟨(τ i)⁻¹ ^ e, hmem⟩
  have aeval_scaling_homogeneous_norm_and_integral_dependence : f * (τ i)⁻¹ ^ e = c • f := by
    rw [mul_comm]; rfl
  rw [aeval_scaling_homogeneous_norm_and_integral_dependence, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, ← hP, mul_comm] at h2
  exact alg_indep_inversion_adjoin.degree_bound_via_adjoin_inverse hτ i e P h2

end bounded_height_framework_2.distance_completeness
