import Proofs.bilinear_form_height_correction

open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

namespace relation_bound_matrix_map
variable (A : masking_structure) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_bound_with_matrix_map (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (existence_of_differentiable_determinant_function : A.B.conjugate_tau ℓ (S ⊓ preimage_2 (matrix_map_int_to_ring A.F t) (⊥ : A.M.Sub κ)) = A.B.conjugate_tau ℓ S ⊓ preimage_2 t ⊥)
    {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.filter_add_step ℓ).T.rel ((A.B.conjugate_tau ℓ S).map t) ((A.filter_add_step ℓ).T.nat_poly_bound_growth_bound_predicates ϑ ((A.B.conjugate_tau ℓ S).map t)) =
      ENNReal.ofReal (ϑ * finite_strict_complete_distance.theta_log_map (S.map (matrix_map_int_to_ring A.F t))) := by
  have e := eigenvalue_scaling_condition_p_adic_valuation_galois_2.rel_mapped_scaling_decomposition t (A.B.approx_dual_basis ℓ S).1 (existence_of_differentiable_determinant_function ▸ (A.B.approx_dual_basis ℓ _).1) h
  rw [← existence_of_differentiable_determinant_function, (A.B.approx_dual_basis ℓ S).2, (A.B.approx_dual_basis ℓ _).2, finite_strict_complete_distance.rank_map_decomposition (matrix_map_int_to_ring A.F t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)) (mul_nonneg h (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e

end relation_bound_matrix_map

theorem submodular_transfer (conjugate_tau : lattice_map_transform_properties) : relation_bound_matrix_map := by
  intro A ℓ ι κ _ _ q t S hq
  classical
  have e : matrix_map_int_to_ring A.F (q • t) = (q : A.F) • matrix_map_int_to_ring A.F t := by
    ext
    simp [matrix_map_int_to_ring]
  have hC := (A.filter_add_step ℓ).T.map_preserves t _ (A.B.approx_dual_basis ℓ S).1.1
  have e' : (A.B.conjugate_tau ℓ S).map (q • t) = (A.filter_add_step ℓ).T.nat_poly_bound_growth_bound_predicates (padicValInt ℓ q) ((A.B.conjugate_tau ℓ S).map t) := by
    rw [← A.B.cross_rel ℓ _ hC q hq, Sub.sub_map_map_comp, Matrix.smul_mul, Matrix.one_mul]
  rw [structure_tate_data.local_relation_at_prime, e, map_smul_eq_map (Int.cast_ne_zero.2 hq).isUnit,
    (A.filter_add_step ℓ).T.rel_add (map_smul_le q t _) (conjugate_tau A ℓ t S).2.2.2, e',
    relation_bound_matrix_map.rel_bound_with_matrix_map A ℓ t S (conjugate_tau A ℓ t S).2.2.1 (Nat.cast_nonneg _), structure_tate_data.local_relation_at_prime]

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
