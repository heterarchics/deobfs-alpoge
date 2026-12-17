module
public import Proofs.integral_lift_descent_bounds
public import Proofs.dual_basis_filtration_transfer
public import Proofs.adjoin_simple_basis

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.heights_valuations_kahler

open Polynomial Finset

theorem kernel_factorization_trivial_proposition : kernel_factorization_existence := by
  intro k K _ _ _ _ 𝓑 ι _ P Y e
  refine ⟨{
    O := adjoin_simple_basis_and_fiber.integral_element_subalgebra Y e
    mat := adjoin_simple_basis_and_fiber.def_left_mul_matrix Y e
    upper_range_set_is_closed := fun j _ hf => adjoin_simple_basis_and_fiber.pd_mem_integral_subalgebra j hf
    mat_map_eq := fun j f => adjoin_simple_basis_and_fiber.thm_matrix_map_pd e j f
    kernel_in_filtration := fun p => adjoin_simple_basis_and_fiber.thm_kernel_in_algebra e p
    mat_filtration := fun p a b => adjoin_simple_basis_and_fiber.resolvent_entry_in_span e p a b
    trace_eq_inv := fun p => adjoin_simple_basis_and_fiber.resolvent_trace_formula e p }, fun p a b => ?_⟩
  have hmem := adjoin_simple_basis_and_fiber.thm_kernel_in_algebra (Y := Y) e p
  simp only [matrix_filtration_data.matrix_of_element, hmem, ↓reduceDIte]
  change adjoin_simple_basis_and_fiber.def_left_mul_matrix Y e (adjoin_simple_basis_and_fiber.def_kernel_element Y e p) a b = _
  rw [adjoin_simple_basis_and_fiber.resolvent_matrix_decomposition, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, adjoin_simple_basis_and_fiber.thm_matrix_entry_aeval]
  rw [dual_basis_coefficient, map_div₀, map_sum, map_sub, AlgHom.commutes, div_eq_inv_mul]
  congr 1
  · rw [← map_natCast (algebraMap k P.L)]
  · refine sum_congr rfl fun l _ => ?_
    rw [map_mul, AlgHom.commutes, ← map_natCast (algebraMap k P.L), aeval_algebraMap_apply_eq_algebraMap_eval]

end valuation_height_bounds_4.heights_valuations_kahler
