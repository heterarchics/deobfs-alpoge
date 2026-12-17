module
public import Proofs.cyclotomic_map_domain
public import Proofs.transition_function_properties
public import Proofs.minimal_poly_frobenius_degree

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial

namespace extension_data_valuation_ring_integral_closure

variable {k L index_degree sum_type_with_bool_pair : Type} [Field k] [Field L] [Algebra k L] [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair]
  {R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair}
variable [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair]

variable {sp : place_type_measure_minkowski_constructions k L → place_type_measure_minkowski_constructions index_degree sum_type_with_bool_pair} {z : L}

theorem preserves_divisor_support.map_domain_compatibility (homogeneous_submodule_as_span : R.preserves_divisor_support sp) (h : R.degree_preservation_with_transcendental) (hz : R.separating_element_data z) :
    finsupp_valuation index_degree (R.reduce_element z) = (finsupp_valuation k z).mapDomain sp := by
  classical
  have hzs := hz.isSeparating
  have hzb := hz.frobenius_coeffs
  refine finsupp_antisymm_of_le_degree (fun Q => ?_) ?_
  swap
  · rw [map_domain_preserves_degree, (minimal_polynomial_degree_and_separability hzs).1, (minimal_polynomial_degree_and_separability hzb).1, h.different_exponent_formula]
  obtain ⟨x, hx⟩ := h.h_trans_reduction
  obtain ⟨t, ht, h_matrix_eq_5⟩ : ∃ t, R.transcendental_reduction_element t ∧ Q.1 (R.reduce_element t) ≤ 1 := by
    rcases le_total (Q.1 (R.reduce_element x)) 1 with hle | hle
    · exact ⟨x, hx, hle⟩
    · refine ⟨x⁻¹, hx.inv_2, ?_⟩
      rw [valuation_of_inverse_derivation_preserves_valuation_lt_one_group, map_inv₀]
      exact inv_le_one_of_one_le₀ hle
  obtain ⟨m₀, hm₀⟩ := approximation_with_prescribed_valuation ht.transcendental h_matrix_eq_5
  obtain ⟨m₁, hm₁⟩ := ht.eventual_module_surjectivity h.different_exponent_formula
  obtain ⟨b, hbL, corollary_Q, h_b_ne_zero_2, -⟩ := hm₀ (max m₀ m₁) (le_max_left _ _) ∅
  obtain ⟨a, h_a_le_l, a_not_mem_w, hab⟩ := hm₁ (max m₀ m₁) (le_max_right _ _) b hbL
  set m := max m₀ m₁
  have hE : (0 : derivation_structure_standard_etale_charts k L) ≤ m • (monomial_weight k t)⁻ := nsmul_nonneg (negPart_nonneg _) m
  have hd := homogeneous_submodule_as_span _ _ (transition_function_valuation_bound hzs hE h_a_le_l)
  rw [hz.witte_deriv_comm a a_not_mem_w, hab] at hd
  obtain ⟨moller_character_formula, const_in_ideal⟩ := transition_function_nonzero_valuation hzb h_b_ne_zero_2
  have hQ := (mem_bounded_iff_valuation_lower_bound moller_character_formula).1 hd Q
  rw [const_in_ideal] at hQ
  have degree_bound_eq_2 : ((2 • m • (monomial_weight k t)⁻).mapDomain sp) Q = 0 := by
    rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, ← homogeneous_submodule_as_span.inverse_cyclotomic_map_domain_commutes ht]
    simp [(inverse_valuation_zero_iff).2 h_matrix_eq_5]
  rw [Finsupp.mapDomain_add, Finsupp.add_apply, degree_bound_eq_2, add_zero] at hQ
  linarith

theorem preserves_divisor_support.scalar_multiple_map_domain (homogeneous_submodule_as_span : R.preserves_divisor_support sp) (h : R.degree_preservation_with_transcendental) (hz : R.separating_element_data z)
    (n : ℕ) : def_zsmul_submodule index_degree (R.reduce_element z) n = bounded_element_submodule (((n : ℤ) • finsupp_valuation k z).mapDomain sp) := by
  rw [def_zsmul_submodule, homogeneous_submodule_as_span.map_domain_compatibility h hz, Finsupp.mapDomain_smul]

omit [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] in
theorem degree_lower_bound_derivation_preserves_valuation_lt_one_group (hz : dual_separation_condition k z) {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ genus_2 k L) :
    2 * (genus_2 k L : ℤ) ≤ ((n : ℤ) • finsupp_valuation k z).degree := by
  rw [map_zsmul, (minimal_polynomial_degree_and_separability hz).1, smul_eq_mul]
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hg' : (2 : ℤ) ≤ genus_2 k L := by exact_mod_cast hg
  nlinarith

theorem preserves_divisor_support.commutation_of_evaluation_map (homogeneous_submodule_as_span : R.preserves_divisor_support sp) (h : R.degree_preservation_with_transcendental) (hz : R.separating_element_data z)
    {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ genus_2 k L) :
    R.span_of_reduced_submodule (def_zsmul_submodule k z n) = def_zsmul_submodule index_degree (R.reduce_element z) n := by
  rw [def_zsmul_submodule, homogeneous_submodule_as_span.annihilator_map_domain_eq h ((degree_lower_bound_derivation_preserves_valuation_lt_one_group hz.isSeparating hn hg).trans' (by omega)),
    ← homogeneous_submodule_as_span.scalar_multiple_map_domain h hz n, def_zsmul_submodule]

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
