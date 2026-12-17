import Proofs.bilinear_form_height_correction

open scoped ENNReal
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant NumberField bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

namespace relation_bound_matrix_map
variable (A : masking_structure) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_bound_with_matrix_map (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (existence_of_differentiable_determinant_function : A.B.d_minus ℓ (S ⊓ reindex_T (matrix_map_int_to_ring A.F t) (⊥ : A.M.Sub κ)) = A.B.d_minus ℓ S ⊓ reindex_T t ⊥)
    {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.prime_subgroup ℓ).T.rel ((A.B.d_minus ℓ S).map t) ((A.prime_subgroup ℓ).T.power_sum_product_bound ϑ ((A.B.d_minus ℓ S).map t)) =
      ENNReal.ofReal (ϑ * finite_strict_complete_distance.r_log_bound (S.map (matrix_map_int_to_ring A.F t))) := by
  have e := shifted_submodule_shift.matrix_map_submodular_identity t (A.B.approx_dual_basis ℓ S).1 (existence_of_differentiable_determinant_function ▸ (A.B.approx_dual_basis ℓ _).1) h
  rw [← existence_of_differentiable_determinant_function, (A.B.approx_dual_basis ℓ S).2, (A.B.approx_dual_basis ℓ _).2, finite_strict_complete_distance.entropy_map_add_comap (matrix_map_int_to_ring A.F t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)) (mul_nonneg h (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e

end relation_bound_matrix_map

theorem submodular_transfer (d_minus : lattice_map_transform_properties) : relation_bound_matrix_map := by
  intro A ℓ ι κ _ _ q t S hq
  classical
  have e : matrix_map_int_to_ring A.F (q • t) = (q : A.F) • matrix_map_int_to_ring A.F t := by
    ext
    simp [matrix_map_int_to_ring]
  have hC := (A.prime_subgroup ℓ).T.map_preserves t _ (A.B.approx_dual_basis ℓ S).1.1
  have e' : (A.B.d_minus ℓ S).map (q • t) = (A.prime_subgroup ℓ).T.power_sum_product_bound (padicValInt ℓ q) ((A.B.d_minus ℓ S).map t) := by
    rw [← A.B.cross_rel ℓ _ hC q hq, Sub.sub_map_map, Matrix.smul_mul, Matrix.one_mul]
  rw [structure_tate_data.local_relation_at_prime, e, submodule_map_smul_matrix_eq (Int.cast_ne_zero.2 hq).isUnit,
    (A.prime_subgroup ℓ).T.rel_add (integral_smul_weight_bound q t _) (d_minus A ℓ t S).2.2.2, e',
    relation_bound_matrix_map.rel_bound_with_matrix_map A ℓ t S (d_minus A ℓ t S).2.2.1 (Nat.cast_nonneg _), structure_tate_data.local_relation_at_prime]

end bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
