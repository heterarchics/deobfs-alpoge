module
public import Proofs.witt_weighted_homogeneous_ideal

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace witt_vector_polynomial_factorization

theorem polynomial_evaluation_expansion (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    eval2_witt_map_weighted_homogeneous_ideal_bound p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      (teichm_ller_lift p (ring_dim r m) K move_type.reduce_b_x - WittVector.map C (θ v) * teichm_ller_lift p (ring_dim r m) K move_type.reduce_a_x) *
        interpolation_product p K r m g₀ θ v := by
  simp only [eval2_witt_map_weighted_homogeneous_ideal_bound, interpolation_product, eval₂_mul, eval₂_C, eval₂_prod, eval₂_sub, eval₂_X, base_pair,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  ring

end witt_vector_polynomial_factorization

theorem witt_vector_result_alias : witt_vector_polynomial_factorization := by
  intro p _ K _ r m q g₀ θ v w h
  rw [witt_vector_polynomial_factorization.polynomial_evaluation_expansion, mul_assoc, map_add, map_mul _ (_ - _), h, ← map_mul, ← map_add]
  congr 1
  ring

end bounded_height_framework.height_bound_framework.polynomial_data_structure
