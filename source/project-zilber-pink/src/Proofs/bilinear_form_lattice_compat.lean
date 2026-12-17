import Proofs.bilinear_form_height_correction

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace lattice_map_transform_properties

variable (A : masking_structure) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_sub_top_eq_pow : A.B.conjugate_tau ℓ (⊤ : A.M.Sub ι) = (A.filter_add_step ℓ).T.o.pow ι :=
  eigenvalue_scaling_condition_p_adic_valuation_galois_2.equal_measure_and_leq_implies_eq (A.B.approx_dual_basis ℓ ⊤).1 eigenvalue_scaling_condition_p_adic_valuation_galois_2.full_space_is_valid (A.B.approx_dual_basis ℓ ⊤).1.2.1 (by
    rw [(A.B.approx_dual_basis ℓ ⊤).2, eigenvalue_scaling_condition_p_adic_valuation_galois_2.full_space_measure_is_card, finite_strict_complete_distance.rank_top_formula, A.lift_sum_formula, mul_one])

theorem lattice_map_bot_is_bot : A.B.conjugate_tau ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (eigenvalue_scaling_condition_p_adic_valuation_galois_2.equal_measure_and_leq_implies_eq eigenvalue_scaling_condition_p_adic_valuation_galois_2.bottom_is_valid (A.B.approx_dual_basis ℓ ⊥).1 bot_le
    (by rw [(A.B.approx_dual_basis ℓ ⊥).2, eigenvalue_scaling_condition_p_adic_valuation_galois_2.bot_val_is_zero, finite_strict_complete_distance.rank_bot_zero])).symm

theorem eq_inf_x (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.B.conjugate_tau ℓ (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring A.F t) (⊥ : A.M.Sub κ)) = A.B.conjugate_tau ℓ S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥ := by
  rw [A.B.image_intersection, lattice_map_bot_is_bot]

omit [Fintype ι] [Fintype κ] in
theorem ring_hom_map_matrix_id (t : Matrix κ ι ℤ) : quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_map_int_to_ring (𝓞 A.F) t) = matrix_map_int_to_ring A.F t := by
  ext k i
  simp [quotient_alg_hom_cyclotomic_quotient_ring_construction, matrix_map_int_to_ring]

theorem lattice_map_le_map_of_transformed (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.B.conjugate_tau ℓ S).map t ≤ A.B.conjugate_tau ℓ (S.map (matrix_map_int_to_ring A.F t)) :=
  calc (A.B.conjugate_tau ℓ S).map t = A.B.op ℓ (matrix_map_int_to_ring (𝓞 A.F) t) (A.B.conjugate_tau ℓ S) := (A.B.op_matrix_map_eq ℓ t _).symm
    _ ≤ A.B.conjugate_tau ℓ (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_map_int_to_ring (𝓞 A.F) t))) := A.B.tate_data ℓ _ S
    _ = A.B.conjugate_tau ℓ (S.map (matrix_map_int_to_ring A.F t)) := by rw [ring_hom_map_matrix_id]

end lattice_map_transform_properties

theorem bilinear_form_top_bottom_condition_holds : lattice_map_transform_properties := fun A ℓ _ _ _ _ t S =>
  ⟨lattice_map_transform_properties.matrix_sub_top_eq_pow A ℓ, lattice_map_transform_properties.lattice_map_bot_is_bot A ℓ, lattice_map_transform_properties.eq_inf_x A ℓ t S, lattice_map_transform_properties.lattice_map_le_map_of_transformed A ℓ t S⟩

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
