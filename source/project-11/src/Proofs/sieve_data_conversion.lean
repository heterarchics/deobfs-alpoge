import Proofs.sieve_main_bounds_2
import Proofs.extended_graph_local_field

noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant bounded_height_framework.E

variable {T : problem_data} {s : module_map_teichmuller.scale_params} {m : ℕ}

theorem condition_a_implies_condition_b_power_of_two_bounds (h : local_field_graph_evaluation.wellformedness_conditions T s m) : multivariate_polynomial_homogeneous.sieve_main_bounds.sieve_hypotheses_sieve_main_bounds T s m :=
  ⟨h.wf, h.tau, h.k, h.A, h.e, h.N, h.nilpotent_part_in_domain⟩

def extracted_data_to_lattice {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : multivariate_polynomial_homogeneous.sieve_main_bounds.sieve_data_sieve_main_bounds T s m dp w ε) : local_field_graph_evaluation.local_field_structure T s m dp w ε where
  𝔏 := L.carrier
  rk := L.h_rank
  val := L.value
  Ψ := L.slope
  io := L.carrier_to_real_2
  fintype_index := L.carrier_to_real
  io_nonneg := L.h_sieve_nonneg
  upper_bound_sieve_tower_construction := L.sieve_condition
  triangle_inequality_sieve_tower_construction_2 := L.sieve_rule_bound
  sup_subadditivity_sieve_tower_construction := L.rule_formula_bound
  inf_subadditivity := L.rule_satisfaction
  top := L.max_difference_of_two_omegas_bound
  classified_sets_in := L.h_sieve_bound_2
  kernel_trivial_on_subspace := L.slope_lower_bound_2
  con := L.rules_forall
  conjugate_bound_inequality := L.liouville

def lattice_to_extracted_data {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : local_field_graph_evaluation.local_field_structure T s m dp w ε) : multivariate_polynomial_homogeneous.sieve_main_bounds.sieve_data_sieve_main_bounds T s m dp w ε where
  carrier := L.𝔏
  h_rank := L.rk
  value := L.val
  slope := L.Ψ
  carrier_to_real_2 := L.io
  carrier_to_real := L.fintype_index
  h_sieve_nonneg := L.io_nonneg
  sieve_condition := L.upper_bound_sieve_tower_construction
  sieve_rule_bound := L.triangle_inequality_sieve_tower_construction_2
  rule_formula_bound := L.sup_subadditivity_sieve_tower_construction
  rule_satisfaction := L.inf_subadditivity
  max_difference_of_two_omegas_bound := L.top
  h_sieve_bound_2 := L.classified_sets_in
  slope_lower_bound_2 := L.kernel_trivial_on_subspace
  rules_forall := L.con
  liouville := L.conjugate_bound_inequality

end bounded_height_framework.power_of_two_bounds_2
