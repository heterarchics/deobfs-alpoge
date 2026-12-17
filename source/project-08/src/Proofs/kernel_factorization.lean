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
    O := structure_nonempty_property.integral_element_subalgebra Y e
    mat := structure_nonempty_property.def_left_mul_matrix Y e
    upper_range_set_is_closed := fun j _ hf => structure_nonempty_property.pd_mem_integral_subalgebra j hf
    mat_map_eq := fun j f => structure_nonempty_property.thm_matrix_map_pd e j f
    kernel_in_filtration := fun p => structure_nonempty_property.thm_kernel_in_algebra e p
    mat_filtration := fun p a b => structure_nonempty_property.resolvent_entry_in_span e p a b
    trace_eq_inv := fun p => structure_nonempty_property.resolvent_trace_formula e p }, fun p a b => ?_⟩
  have hmem := structure_nonempty_property.thm_kernel_in_algebra (Y := Y) e p
  simp only [matrix_filtration_data.matrix_of_element, hmem, ↓reduceDIte]
  change structure_nonempty_property.def_left_mul_matrix Y e (structure_nonempty_property.def_kernel_element Y e p) a b = _
  rw [structure_nonempty_property.resolvent_matrix_decomposition, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, structure_nonempty_property.thm_matrix_entry_aeval]
  rw [dual_basis_coefficient, map_div₀, map_sum, map_sub, AlgHom.commutes, div_eq_inv_mul]
  congr 1
  · rw [← map_natCast (algebraMap k P.L)]
  · refine sum_congr rfl fun l _ => ?_
    rw [map_mul, AlgHom.commutes, ← map_natCast (algebraMap k P.L), aeval_algebraMap_apply_eq_algebraMap_eval]

end valuation_height_bounds_4.heights_valuations_kahler
