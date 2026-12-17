import Proofs.witt_vector_divisibility

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.complex_structure_matrix.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski

namespace witt_vector_polynomial_factorization_2

theorem witt_vector_polynomial_factorization (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    eval2_witt_map_weighted_homogeneous_ideal_bound p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      (teichm_ller_lift p (ring_dim r m) K move_type.index_one_index_type_constructors_3 - WittVector.map C (θ v) * teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3) *
        interpolation_product p K r m g₀ θ v := by
  simp only [eval2_witt_map_weighted_homogeneous_ideal_bound, interpolation_product, eval₂_mul, eval₂_C, eval₂_prod, eval₂_sub, eval₂_X, base_pair,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  ring

end witt_vector_polynomial_factorization_2

theorem witt_vector_result_alias : witt_vector_polynomial_factorization_2 := by
  intro p _ K _ r m q g₀ θ v w h
  rw [witt_vector_polynomial_factorization_2.witt_vector_polynomial_factorization, mul_assoc, map_add, map_mul _ (_ - _), h, ← map_mul, ← map_add]
  generalize (WittVector.teichmuller p ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) :
    WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))) = t
  generalize teichm_ller_lift p (ring_dim r m) K move_type.index_one_index_type_constructors_3 = b
  generalize teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3 = a
  generalize WittVector.map C (θ v) = s
  exact congrArg _ (by ring)

end bounded_height_framework.algebraic_number_theory_minkowski.complex_structure_matrix.polynomial_data_structure
