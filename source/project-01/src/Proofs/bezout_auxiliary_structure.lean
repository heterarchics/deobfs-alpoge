import Proofs.bounded_star_subalgebra
import Proofs.matrix_polarization_star
import Proofs.block_matrix_reindex
import Proofs.computable_fn_closure

namespace matrix_quadratic_forms_2

open Matrix bounded_star_subalgebra Module

theorem conditional_set_family : auxiliary_structure_algebraic_number_theory_minkowski := by
  refine ⟨dimension_bound_formula_bounded_star_subalgebra, by unfold dimension_bound_formula_bounded_star_subalgebra; fun_prop, fun κ _ _ j E N hN h hF T hT => ?_⟩
  obtain ⟨_, hs⟩ := h.star_ring_instance_from_E
  let i : integer_centralizer_subring j →ₗ[ℤ] Matrix κ κ ℤ := (integer_centralizer_subring j).subtype.toAddMonoidHom.toIntLinearMap
  have hi : Function.Injective i := Subtype.val_injective
  have : Module.Finite ℤ (integer_centralizer_subring j) := .of_injective i hi
  have : Module.IsTorsionFree ℤ (integer_centralizer_subring j) := hi.moduleIsTorsionFree i (map_smul i)
  obtain ⟨n, hn, hx⟩ := (hF.block_diagonal_preserves_property_matrix_quadratic_forms h hs).bounded_element_in_closure (h.of_trace_composed_with_subtype hs) (by simpa using hN)
    ((LinearMap.finrank_le_finrank_of_injective hi).trans (by
      rw [finrank_matrix, finrank_self, mul_one, sq]
      exact Nat.mul_le_mul hN hN)) ⟨T, hT⟩
  refine ⟨n, hn, ?_⟩
  have := AddSubgroup.mem_map_of_mem (integer_centralizer_subring j).subtype.toAddMonoidHom hx
  rw [AddMonoidHom.map_closure] at this
  refine AddSubgroup.closure_mono ?_ this
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y.2, le_of_eq_of_le ?_ hy⟩
  change (y.1 * (E⁻¹ * y.1ᵀ * E)).trace = ((star y).1 * y.1).trace
  rw [mul_assoc, ← hs, nonsing_inv_mul_cancel_left _ _ h.det_is_unit_5, trace_mul_comm]

end matrix_quadratic_forms_2
