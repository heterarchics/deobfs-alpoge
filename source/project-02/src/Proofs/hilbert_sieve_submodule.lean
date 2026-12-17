import Proofs.bounded_submodule_norm
import Proofs.height_divisor_axioms

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace main_theorem_wrapper

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
  [Algebra Ω F] [Algebra F K] [IsScalarTower Ω F K] [IsAlgClosed K]
  {W σ : Type} [AddCommGroup W] [Module K W]
  (G : Finset W) (e : Basis σ K W) (m : ℕ) (I : Finset (σ →₀ ℕ))

omit [IsAlgClosed K] in
theorem map_commutes_with_smul_field (u : F) (φ : MvPolynomial σ F) :
    map (algebraMap F K) (u • φ) = algebraMap F K u • map (algebraMap F K) φ := by
  rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]

omit [IsAlgClosed K] in
theorem map_commutes_with_smul_omega (c : Ω) (φ : MvPolynomial σ F) :
    map (algebraMap F K) (c • φ) = algebraMap Ω K c • map (algebraMap F K) φ := by
  ext β
  rw [coeff_map, coeff_smul, coeff_smul, coeff_map, Algebra.smul_def, map_mul, smul_eq_mul,
    ← IsScalarTower.algebraMap_apply]

omit [IsAlgClosed K] in
theorem invariant_under_divisor_change {D D' : lattice_integral_closure K} {V : ValuationSubring K} (h : weight_function_sieve_bilinear_intersection_axioms D V = weight_function_sieve_bilinear_intersection_axioms D' V) :
    submodule_map_by_matrix F G e m I D V = submodule_map_by_matrix F G e m I D' V := by
  simp only [submodule_map_by_matrix, invariant_point_nearby, h]

theorem membership_under_divisor_extension (D : lattice_integral_closure K) (u : F) (V : ValuationSubring K) (φ : MvPolynomial σ F)
    (h : φ ∈ submodule_map_by_matrix F G e m I (D + norm_of_finset K {1, u}) V) (h' : u • φ ∈ submodule_map_by_matrix F G e m I (D + norm_of_finset K {1, u}) V) :
    φ ∈ submodule_map_by_matrix F G e m I D V := by
  refine ⟨h.1, ?_⟩
  have h1 := h.2
  have h2 := h'.2
  simp only [invariant_point_nearby, map_commutes_with_smul_field] at h1 h2 ⊢
  rw [S_bound_add_le_shift, valuation_of_integral_closure_pair] at h1 h2
  rcases le_total (V.valuation (algebraMap F K u)) 1 with hu | hu
  · rwa [max_eq_left hu, mul_one] at h1
  · rw [max_eq_right hu] at h2
    have frame_derivative_formula : V.valuation (algebraMap F K u) ≠ 0 := ne_of_gt (zero_lt_one.trans_le hu)
    have hu0 : algebraMap F K u ≠ 0 := fun h0 => frame_derivative_formula (by rw [h0, map_zero])
    have := submodule_smul_mem_iff (algebraMap F K u)⁻¹ (γ' := weight_function_sieve_bilinear_intersection_axioms D V) (le_of_eq ?_) h2
    · rwa [smul_smul, inv_mul_cancel₀ hu0, one_smul] at this
    · rw [map_inv₀, mul_comm, mul_assoc, mul_inv_cancel₀ frame_derivative_formula, mul_one]

theorem module_membership_add_smul_closure (D : lattice_integral_closure K) (u : F) (V : ValuationSubring K) (φ : MvPolynomial σ F)
    (h : φ ∈ submodule_map_by_matrix F G e m I D V) (ψ : MvPolynomial σ F) (h' : ψ ∈ submodule_map_by_matrix F G e m I D V) :
    φ + u • ψ ∈ submodule_map_by_matrix F G e m I (D + norm_of_finset K {1, u}) V := by
  refine ⟨fun α hα => ?_, ?_⟩
  · rcases Finset.mem_union.mp (support_add hα) with h1 | h1
    · exact h.1 h1
    · exact h'.1 (support_smul h1)
  · simp only [invariant_point_nearby, map_add, map_commutes_with_smul_field]
    rw [S_bound_add_le_shift, valuation_of_integral_closure_pair]
    exact add_mem (module_monotone (le_mul_of_one_le_right' (le_max_left _ _)) subset_rfl h.2)
      (submodule_smul_mem_iff _ (by rw [mul_comm]; exact mul_le_mul' le_rfl (le_max_right _ _)) h'.2)

omit [IsAlgClosed K] in
theorem hilbert_sieve_submodule_is_smooth (D : lattice_integral_closure K) : ring_like_structure_on_relation Ω (submodule_map_by_matrix F G e m I D) := fun V =>
  ⟨⟨by simp, by simp only [invariant_point_nearby, map_zero]; exact zero_mem _⟩,
    fun φ h ψ h' => ⟨fun α hα => by
      rcases Finset.mem_union.mp (support_add hα) with h1 | h1
      · exact h.1 h1
      · exact h'.1 h1, by simp only [invariant_point_nearby, map_add]; exact add_mem h.2 h'.2⟩,
    fun c hc φ h => ⟨fun α hα => h.1 (support_smul hα), by
      simp only [invariant_point_nearby, map_commutes_with_smul_omega]
      exact submodule_smul_mem_iff _ (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr hc)) h.2⟩⟩

end main_theorem_wrapper

open main_theorem_wrapper in
theorem main_theorem_wrapper : hypothesis_to_opaque_result_4 := by
  intro hL L Ω K _ _ _ _ _ t x ht hx F _ _ _ _ _ W σ _ _ _ o G e M hM m I
  have := hx.closed
  have key : ∀ D, letI := finset_linear_order_lift o I
      filtration_data_structure_module_map_teichmuller L (submodule_map_by_matrix F G e m I D) (fun α : I => (lcoeff F α.1).restrictScalars Ω)
        fun α => mono M α + D := by
    intro D V hV φ hφ
    refine ⟨fun h0 => ?_, fun α hα => ?_⟩
    · ext β
      by_cases hβ : β ∈ I
      · simpa using h0 ⟨β, hβ⟩
      · exact (notMem_support_iff.mp fun h => hβ (hφ.1 h)).trans (by simp)
    · show V.valuation (algebraMap F K (φ.coeff α.1)) ≤ weight_function_sieve_bilinear_intersection_axioms (mono M α.1 + D) V
      rw [← coeff_map]
      refine hL L Ω K t x ht hx W σ o G e M hM V hV m D _ hφ.2 α.1 fun β hβ => ?_
      rw [coeff_map]
      by_cases h_mem_dual : β ∈ I
      · have := hα ⟨β, h_mem_dual⟩ hβ
        simp only [LinearMap.restrictScalars_apply, lcoeff_apply] at this
        rw [this, map_zero]
      · rw [notMem_support_iff.mp fun h => h_mem_dual (hφ.1 h), map_zero]
  exact ⟨⟨fun D D' h V hV => invariant_under_divisor_change G e m I (h V hV),
    fun D u V φ h h' => membership_under_divisor_extension G e m I D u V φ h h',
    fun D u V φ h ψ h' => module_membership_add_smul_closure G e m I D u V φ h ψ h',
    ⟨finset_linear_order_lift o I, fun α => (lcoeff F α.1).restrictScalars Ω, key⟩⟩,
    fun D => ⟨hilbert_sieve_submodule_is_smooth G e m I D, key D⟩⟩

end bounded_height_framework.scheme_height_bounds.integral_element_structure
