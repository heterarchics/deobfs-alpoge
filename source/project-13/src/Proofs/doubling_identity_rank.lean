import Proofs.submodule_block_diagonal

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

namespace number_field_moment_matrix

variable {A : adelic_structure} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : witt_vector_structure_algebraic_number_theory_minkowski A F} (valuation_frame_bundle : structure_with_basis_and_compatibility (ω := ω) B) (e : Basis (integral_data F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]

theorem doubling_identity_for_A (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    A.local_relation_at_prime ℓ (scaled_repr_matrix e t) (extend_submodule_to_product valuation_frame_bundle e S) =
        2 * A.local_relation_at_prime ℓ (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω t) (valuation_frame_bundle.st.e ι S) := by
  classical
  have hV : repr_matrix_inverse ω e ι * repr_matrix_forward ω e ι = 1 := matrix_inverse_right ω e
  have hV' : repr_matrix_forward ω e ι * repr_matrix_inverse ω e ι = 1 := matrix_inverse_left ω e
  have h_k_upper : repr_matrix_inverse ω e κ * repr_matrix_forward ω e κ = 1 := matrix_inverse_right ω e
  have div_in_ring : matrix_map_int_to_ring ℚ (repr_matrix_inverse ω e ι) * matrix_map_int_to_ring ℚ (repr_matrix_forward ω e ι) = 1 := by
    rw [← integer_matrix_height_bounds.map_matrix_mul_submodule_elimination_and_entropy, hV, integer_matrix_height_bounds.map_matrix_one_is_one]
  have h_mul_inv_eq_one : matrix_map_int_to_ring ℚ (repr_matrix_forward ω e ι) * matrix_map_int_to_ring ℚ (repr_matrix_inverse ω e ι) = 1 := by
    rw [← integer_matrix_height_bounds.map_matrix_mul_submodule_elimination_and_entropy, hV', integer_matrix_height_bounds.map_matrix_one_is_one]
  have h_matrix_inverse_mul : matrix_map_int_to_ring ℚ (repr_matrix_inverse ω e κ) * matrix_map_int_to_ring ℚ (repr_matrix_forward ω e κ) = 1 := by
    rw [← integer_matrix_height_bounds.map_matrix_mul_submodule_elimination_and_entropy, h_k_upper, integer_matrix_height_bounds.map_matrix_one_is_one]
  have hc := matrix_block_intertwining ω e t
  set Z := adelic_structure.sub_equiv_congr (valuation_frame_bundle.st.e ι S) (valuation_frame_bundle.st.e ι S)
  have ha := adelic_structure.valuation_subadditivity_submodule_elimination_and_entropy ℓ (scaled_repr_matrix e t) (repr_matrix_forward ω e ι) Z
  have hb := adelic_structure.valuation_subadditivity_submodule_elimination_and_entropy ℓ (repr_matrix_forward ω e κ)
      (Matrix.fromBlocks (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω t) 0 0 (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω t)) Z
  rw [adelic_structure.valuation_of_inverse_zero ℓ hV, add_zero] at ha
  rw [adelic_structure.valuation_of_inverse_zero ℓ h_k_upper, zero_add] at hb
  have diophantine_approximation_property_holds_integral_extension_auto : adelic_structure.psi_bot_comap (repr_matrix_forward ω e κ)
      (adelic_structure.mapped_sub (Matrix.fromBlocks (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω t) 0 0 (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω t)) Z) = ⊥ := by
    rw [adelic_structure.psi_bot_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_bot_eq_bot h_matrix_inverse_mul, inf_bot_eq]
  rw [diophantine_approximation_property_holds_integral_extension_auto, adelic_structure.lattice_map_bot_is_bot, (A.pl ℓ).T.rel_eq_zero_of_le_modular_lattice_metric bot_le, add_zero, hc] at hb
  have hka : adelic_structure.psi_bot_comap (scaled_repr_matrix e t) (adelic_structure.mapped_sub (repr_matrix_forward ω e ι) Z) =
      adelic_structure.mapped_sub (repr_matrix_forward ω e ι) (adelic_structure.psi_bot_comap (scaled_repr_matrix e t * repr_matrix_forward ω e ι) Z) := by
    rw [adelic_structure.mapped_sub, adelic_structure.mapped_sub, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_2 h_mul_inv_eq_one div_in_ring, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_2 h_mul_inv_eq_one div_in_ring, adelic_structure.psi_bot_comap,
        adelic_structure.psi_bot_comap,
      matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_inf, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap, integer_matrix_height_bounds.map_matrix_mul_submodule_elimination_and_entropy, Matrix.mul_assoc, h_mul_inv_eq_one, Matrix.mul_one]
  rw [hka, adelic_structure.lattice_map_of_inverse ℓ hV, (A.pl ℓ).T.rel_eq_zero_of_le_modular_lattice_metric le_rfl, add_zero] at ha
  show A.local_relation_at_prime ℓ (scaled_repr_matrix e t) (adelic_structure.mapped_sub (repr_matrix_forward ω e ι) Z) = _
  rw [← ha, hb, adelic_structure.smith_normal_form_block_diagonal, two_mul]

theorem l_function_integer_matrix_scaling (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.local_relation_at_prime ℓ (scalar_block_matrix_algebraic_number_theory_minkowski_3 (integral_data F) t) (extend_submodule_to_product valuation_frame_bundle e S) = 2 * finrank ℚ F * B.local_relation_at_prime ℓ t S := by
  have h := doubling_identity_for_A valuation_frame_bundle e ℓ (matrix_map_int_to_ring (𝓞 F) t) S
  rw [integer_matrix_to_e_basis, integer_matrix_to_q_basis, ← valuation_frame_bundle.tau ℓ ι κ t S] at h
  rw [h, mul_assoc]

omit valuation_frame_bundle e in
theorem rank_times_B_equals_A (power_2 : graded_module_with_power_structure (ω := ω) B) (ℓ : Nat.Primes)
    (t : Matrix κ ι (𝓞 F))
    (S : B.M.Sub ι) : (finrank ℚ F : ℝ≥0∞) * B.relation_defect ℓ t S =
        A.local_relation_at_prime ℓ (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω t) (power_2.st.e ι S) := by
  have hp := (power_2.pow ℓ).rel (B.map_stab ℓ (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t))) (B.op ℓ t (B.map_stab ℓ S))
  rw [Fintype.card_fin, power_2.pow_e_comm, power_2.e_op, power_2.pow_e_comm, power_2.st.map,
      block_matrix_lattice_determinant.basis_map_commutes_with_lifting ω power_2.b_eq] at hp
  exact hp

end number_field_moment_matrix

end bounded_height_framework.algebraic_number_theory_minkowski
