import Proofs.gamma_decomposition_representation
import Proofs.bounded_field_degree_2
import Proofs.iterative_approximation
import Proofs.teichmuller_derivation_property
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.T
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition modulus_exponent_shifted K A MvPowerSeries
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound refined_local_solution_data)
open frobenius_lift_framework (OpSubgroupStructure complex_structure_matrix map_int_to_rat)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p d M M' B : ℕ} [Fact p.Prime] {e : p_adic_data_structure D C p} {P Q Q' : triplet_structure e} {y y' : vec_2 D.n ℝ} {F F' : symplectic_change_of_basis e}
  {a a' k k' : sq_matrix D.n (contraction_like_map p)} {α : sq_matrix D.n ℚ} {c c' : refined_local_solution_data e.w C e.s 3} {x x' : c.R →+* e.w.V} {g h h' κ : sq_matrix e.s.N ℂ}
  {j Y : sq_matrix e.s.N e.w.V} {Z : vec_2 e.s.N e.w.V} {z : vec_2 e.s.N ℂ}
section
variable (h3 : 3 < p)
include h3
end
namespace bounded_commutator_data
variable (E : bounded_commutator_data e)
include E
end bounded_commutator_data
variable (ty : hensel_lift_step2) (nat : hensel_lift_step1) (gl_int_to_matrix_R : matrix_factorization_step2) (fb : teichmuller_lift_step2) (property_N : algebraic_group_decomposition.integral_lattice_basis_property) (leaf_2 : loc_global_hypotheses) (red : filtration_structure_module_map_teichmuller_2.equivalence_relation_and_approximation) (lx : exponential_map_uniqueness_condition)
include ty nat gl_int_to_matrix_R fb property_N leaf_2 red lx
theorem main_theorem_14_tower_positive_condition : tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 14)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun e _ => bounded_commutator_data e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := hensel_lift_consequence_under_seven_hypotheses ty nat gl_int_to_matrix_R fb property_N leaf_2 red D C g s
  obtain ⟨c2, -, h2⟩ := strong_equivalence_integral_property ty nat gl_int_to_matrix_R fb property_N leaf_2 red D C g s
  exact ⟨c1 + c2, by omega, fun p _ e q l => ⟨h1 p e q (by omega), lx, fun n =>
    ((h2 p e q (by omega)).1 _ _ n).imp_right fun a => a.2.2.2⟩⟩
theorem intermediate_result_approximation_to_power_series (main_result_Q : function_space_approximation_property) : multivariate_power_series_bound := fun D C g s => (main_theorem_14_tower_positive_condition ty nat gl_int_to_matrix_R fb property_N leaf_2 red lx D C g s).compose_bounded_search_witness fun _ h => ⟨h.1,
  fun p _ e q l _ _ _ _ _ _ _ _ L u _ _ co _ _ => (h.2 p e q l).final_property main_result_Q L u co⟩
theorem solution_uniqueness_and_transfer_result : solution_uniqueness_and_transfer := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := main_theorem_14_tower_positive_condition ty nat gl_int_to_matrix_R fb property_N leaf_2 red lx D C g s
  obtain ⟨c2, -, h2⟩ := red D C g s
  refine ⟨c1 + c2, by omega, fun p _ e q l => ?_⟩
  have E := h1 p e q (by omega)
  refine ⟨fun P o => ?_, fun M k P y F L r => ⟨fun _ _ => injective_hom_iff E.p_gt_three L r, fun Q s _ => existence_via_morphism E.p_gt_three L r s,
    fun _ _ _ _ _ => existence_of_alpha_linking_representations E.p_gt_three L.2.1 r⟩, fun P h p_lifts_to_ring => ?_⟩
  · obtain ⟨P', -, u, -, m, -⟩ := ((h2 p e q (by omega)).1 P o).1
    exact ⟨P'.a, P'.y, P'.E, fun M => ⟨m, 1, one_in_modular_set, by rwa [one_mul]⟩⟩
  obtain ⟨i, c, x, j, a, f, u⟩ := id p_lifts_to_ring
  have a : weight_condition_and_lattice_diff e.H ⊤ j := ⟨a, fun _ _ _ => trivial⟩
  refine ⟨fun M k y F ⟨_, _, _, w⟩ => (lie_condition_equivalence lx (unique_representation_of_bounded_integer_structure u w) (nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i))
    (map_weight_support_and_adic_conditions_3 a _).1).2 (quotient_ker_map_first f _), fun z s => ?_⟩
  obtain ⟨Z, rfl, t⟩ := exists_b_matching_v s
  rw [pow_one]
  have t := double_iterate_property t p
  obtain ⟨x', Y, -, y, -, f'⟩ := count_in_set (E.K ⊤) (integral_at_top u.1) E.predicate_from_base_condition x (bounded_mul_F (ex_in E.h_mu_property (ad_neg_nilpotent t) fun _ _ => trivial) a) (ex_off_diagonal_divisibility f)
  exact ⟨(E.mk' t i a f u y f').1, fun Q s => ⟨E.p_lifts_to_ring t p_lifts_to_ring s, fun _ => E.is_lift_unique t p_lifts_to_ring s⟩⟩
end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.T
