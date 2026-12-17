import Proofs.galois_span_factorization
import Proofs.galois_analytic_approximation
import Proofs.scalar_mul_congruence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up)

theorem summand_weight (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) : prop_holds_diophantine_approximation_and_covering_11 := fun D => by
  obtain ⟨c, u, trace_zero_sl2_subalgebra, h⟩ := (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.rational_num_bound (M := 3) ⟨cn, L.arc_relation_property_instance, L.eventual_algebraicity_holds, L.lie_algebra_property_instance, matrix_entry_bound_conjTranspose, L.field_property_instance⟩ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V (D := D))).sum
  obtain ⟨C, c', hC, -⟩ := (cn D).2.2.2.2
  refine ⟨c, fun γ => (1 + C) ^ c * u γ, trace_zero_sl2_subalgebra.mul_left _, fun y hy γ => ?_⟩
  obtain ⟨a, b, d, -, e⟩ := hC _ (group_action_analytic_solution.polynomial_data_structure.group_action_preserves_subset (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition γ.2) hy)
  have C0 : 0 ≤ 1 + C := add_nonneg zero_le_one ((norm_nonneg _).trans e)
  have k : inner_product_of_Z_up D (multiplicative_action_instance γ.1 y) ≤ (1 + ‖y‖) * ((1 + C) * ((1 + ‖y‖) * (1 + ‖multiplicative_action_instance γ.1 y‖))⁻¹) := by
    rw [mul_left_comm, mul_inv, mul_inv_cancel_left₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  refine (pow_le_pow_left₀ a.le k c).trans ?_
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h γ y hy) (pow_nonneg C0 _)) (by positivity)

end almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
