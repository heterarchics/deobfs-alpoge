import Proofs.block_matrix_submodule_transfer

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

namespace number_field_moment_matrix

variable {A : matroid_structure_entropy_decomposition_determinant_3} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : structure_tate_data A F} (valuation_frame_bundle : compatible_basis_structure (ω := ω) B) (e : Basis (integral_data F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]

theorem l_function_double_formula (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    A.local_relation_at_prime ℓ (scaled_repr_matrix e t) (indicator_on_two_labels valuation_frame_bundle e S) = 2 * A.local_relation_at_prime ℓ (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t) (valuation_frame_bundle.st.e ι S) := by
  classical
  have hV : repr_matrix_inverse ω e ι * repr_matrix_forward ω e ι = 1 := matrix_inverse_right ω e
  have hV' : repr_matrix_forward ω e ι * repr_matrix_inverse ω e ι = 1 := matrix_inverse_left ω e
  have h_k_upper_2 : repr_matrix_inverse ω e κ * repr_matrix_forward ω e κ = 1 := matrix_inverse_right ω e
  have div_in_ring : matrix_map_int_to_ring ℚ (repr_matrix_inverse ω e ι) * matrix_map_int_to_ring ℚ (repr_matrix_forward ω e ι) = 1 := by
    rw [← integer_matrix_height_bounds.int_matrix_map_mul_gaussian_theta_transformations, hV, integer_matrix_height_bounds.int_matrix_map_one_gaussian_theta_transformations]
  have h_mul_inv_eq_one_4 : matrix_map_int_to_ring ℚ (repr_matrix_forward ω e ι) * matrix_map_int_to_ring ℚ (repr_matrix_inverse ω e ι) = 1 := by
    rw [← integer_matrix_height_bounds.int_matrix_map_mul_gaussian_theta_transformations, hV', integer_matrix_height_bounds.int_matrix_map_one_gaussian_theta_transformations]
  have h_matrix_inverse_mul : matrix_map_int_to_ring ℚ (repr_matrix_inverse ω e κ) * matrix_map_int_to_ring ℚ (repr_matrix_forward ω e κ) = 1 := by
    rw [← integer_matrix_height_bounds.int_matrix_map_mul_gaussian_theta_transformations, h_k_upper_2, integer_matrix_height_bounds.int_matrix_map_one_gaussian_theta_transformations]
  have hc := matrix_block_intertwining ω e t
  set Z := matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O (valuation_frame_bundle.st.e ι S) (valuation_frame_bundle.st.e ι S)
  have ha := matroid_structure_entropy_decomposition_determinant_3.measure_mul_eq_add ℓ (scaled_repr_matrix e t) (repr_matrix_forward ω e ι) Z
  have hb := matroid_structure_entropy_decomposition_determinant_3.measure_mul_eq_add ℓ (repr_matrix_forward ω e κ) (Matrix.fromBlocks (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t) 0 0 (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t)) Z
  rw [matroid_structure_entropy_decomposition_determinant_3.measure_right_inverse_eq_zero ℓ hV, add_zero] at ha
  rw [matroid_structure_entropy_decomposition_determinant_3.measure_right_inverse_eq_zero ℓ h_k_upper_2, zero_add] at hb
  have diophantine_approximation_property_holds_integral_extension_automorphism : matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff (repr_matrix_forward ω e κ) (matroid_structure_entropy_decomposition_determinant_3.g_S_bound (Matrix.fromBlocks (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t) 0 0 (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t)) Z) = ⊥ := by
    rw [matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_bot_preimage_eq_bot h_matrix_inverse_mul, inf_bot_eq]
  rw [diophantine_approximation_property_holds_integral_extension_automorphism, matroid_structure_entropy_decomposition_determinant_3.lattice_map_bot_is_bot, (A.pl ℓ).T.rel_zero_of_le bot_le, add_zero, hc] at hb
  have hka : matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff (scaled_repr_matrix e t) (matroid_structure_entropy_decomposition_determinant_3.g_S_bound (repr_matrix_forward ω e ι) Z) =
      matroid_structure_entropy_decomposition_determinant_3.g_S_bound (repr_matrix_forward ω e ι) (matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff (scaled_repr_matrix e t * repr_matrix_forward ω e ι) Z) := by
    rw [matroid_structure_entropy_decomposition_determinant_3.g_S_bound, matroid_structure_entropy_decomposition_determinant_3.g_S_bound, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 h_mul_inv_eq_one_4 div_in_ring, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 h_mul_inv_eq_one_4 div_in_ring, matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff, matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff,
      matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_inf, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, integer_matrix_height_bounds.int_matrix_map_mul_gaussian_theta_transformations, Matrix.mul_assoc, h_mul_inv_eq_one_4, Matrix.mul_one]
  rw [hka, matroid_structure_entropy_decomposition_determinant_3.map_of_inverse ℓ hV, (A.pl ℓ).T.rel_zero_of_le le_rfl, add_zero] at ha
  show A.local_relation_at_prime ℓ (scaled_repr_matrix e t) (matroid_structure_entropy_decomposition_determinant_3.g_S_bound (repr_matrix_forward ω e ι) Z) = _
  rw [← ha, hb, matroid_structure_entropy_decomposition_determinant_3.measure_block_diag_add, two_mul]

theorem l_function_integer_matrix_scaling (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.local_relation_at_prime ℓ (scalar_block_matrix_algebraic_number_theory_minkowski_2 (integral_data F) t) (indicator_on_two_labels valuation_frame_bundle e S) = 2 * finrank ℚ F * B.local_relation_at_prime ℓ t S := by
  have h := l_function_double_formula valuation_frame_bundle e ℓ (matrix_map_int_to_ring (𝓞 F) t) S
  rw [integer_matrix_to_e_basis, integer_matrix_to_q_basis, ← valuation_frame_bundle.tau ℓ ι κ t S] at h
  rw [h, mul_assoc]

omit valuation_frame_bundle e in
theorem rank_times_local_zeta_eq_global_zeta (nat_poly_bound_growth_bound_predicates : graded_module_with_power_structure (ω := ω) B) (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F))
    (S : B.M.Sub ι) : (finrank ℚ F : ℝ≥0∞) * B.relation_defect ℓ t S = A.local_relation_at_prime ℓ (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t) (nat_poly_bound_growth_bound_predicates.st.e ι S) := by
  have hp := (nat_poly_bound_growth_bound_predicates.pow ℓ).rel (B.conjugate_tau ℓ (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t))) (B.op ℓ t (B.conjugate_tau ℓ S))
  rw [Fintype.card_fin, nat_poly_bound_growth_bound_predicates.pow_e_comm, nat_poly_bound_growth_bound_predicates.e_op, nat_poly_bound_growth_bound_predicates.pow_e_comm, nat_poly_bound_growth_bound_predicates.st.map, block_matrix_lattice_determinant.matrix_det_basis_change ω nat_poly_bound_growth_bound_predicates.b_eq] at hp
  exact hp

end number_field_moment_matrix

end bounded_height_framework.algebraic_number_theory_minkowski
