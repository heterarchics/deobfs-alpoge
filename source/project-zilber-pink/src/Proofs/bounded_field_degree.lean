import Proofs.bounded_field_degree_height
import Proofs.vanishing_bound_witnesses
import Proofs.integral_adjoin_bounds
import Proofs.exponential_decay_covering
import Proofs.zeta_frobenius_hypotheses_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_field_degree_framework
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 fast_growing_bounds_algebraic.gl_scaling_invariance NumberField
open almost_complex_lattice_automorphic.frobenius_lift_framework (rule_entry)
variable (S : zeta_measure_structure) (D : data_bundle_almost_complex_lattice_automorphic) (R : ℕ)
def implication_via_conjunction_with_S := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.main_claim_60_from S ∧ matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D => h.1 D h.2
def implication_via_conjunction_left_alt := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.prop_step_bound_10_to_30 ∧ matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D => h.1 D h.2
def combined_hypothesis_with_condition_k (k : ℕ) := extract_witness_from_existential_bounded_field_degree_framework fun h : H.m_def_14 ∧ ∀ i, D.symplectic_change_of_basis 3 k fun y => (S.C D).θ 3 y i => h.1 D _ k h.2
def galois_representation_property : Prop := ∃ (g : local_data_structure_weight_decomposition_proximity D (S.C D)) (ζ : ℂ), quadratic_form_bound_span R g ∧ vanishing_ideal_cone_geometry R ζ ∧
  ∀ (p : ℕ) [Fact p.Prime] (v : rule_entry p), R < p → diophantine_valuation_approximation.has_relatively_compact_range v → v.σ ζ = ζ → ∃ e : p_adic_data_structure D (S.C D) p, e.v = v ∧ e.tolocal_data_structure_weight_decomposition_proximity = g
structure monotone_predicate_le : Prop where
  abs : covering_by_dependence R
  env : galois_representation_property S D R
  epsilon_M : vanishing_ideal_cone_geometry R ((S.C D).ζ 3)
  opaque_lie_decomposition_result : matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D → (∃ c ≤ R, implication_via_conjunction_with_S S D c) ∧ (∃ c ≤ R, implication_via_conjunction_left_alt D c) ∧ (∃ c ≤ R, galois_descent_iterated_bounds.exists_decomposition_with_denominator_bound S D c) ∧
    ∀ k, (∀ i, D.symplectic_change_of_basis 3 k fun y => (S.C D).θ 3 y i) → ∃ ζ, vanishing_ideal_cone_geometry R ζ ∧ combined_hypothesis_with_condition_k S D k ζ
def flow_uniqueness_and_extension : Prop := zeta_frobenius_hypotheses_2.combined_hypotheses_zeta_frobenius_hypotheses_2 → ∀ S D R (r₀ : ℕ) [Fact r₀.Prime], Top.is_zero_or_monomial D → monotone_predicate_le S D R → 2 < r₀ → r₀ ≤ R → main_conjunction_structure S D (ack 8 R) r₀

def bounded_approximation_with_bound_bounded_field_degree_framework : Prop := ∀ (s : approx_condition_A) R, growth_param_conditions R → choice_admissibility s.s.L R → ∀ a, ∃ c ≤ A 9 R, extract_witness_from_existential_bounded_field_degree_framework (fun h : transfer_data_structure_lie_adjugation_intertwining.linear_relation_integrality_bound => h s a) c
def bounded_approximation_with_two_bounds : Prop := ∀ (s : approx_condition_A) R, growth_param_conditions R → choice_admissibility s.s.L R → ∃ c ≤ A 9 R, ∃ r ≤ A 9 R, extract_witness_from_exists_bounded_complexity_and_field_extension (fun h : transfer_data_structure_lie_adjugation_intertwining.rational_point_approximation_bound => h s) c r
def bounded_approximation_for_parameters : Prop := ∀ d J R, growth_param_conditions R → d ≤ R → J ≤ R → ∃ c ≤ A 9 R, extract_witness_from_existential_bounded_field_degree_framework (fun h : transfer_data_structure_lie_adjugation_intertwining.coefficient_integrality_bound => h d J) c
def bounded_approximation_for_n : Prop := ∀ n R, growth_param_conditions R → n ≤ R → ∃ c ≤ A 9 R, extract_witness_from_existential_bounded_field_degree_framework (fun h : transfer_data_structure_lie_adjugation_intertwining.discriminant_and_approximation_bound => h n) c
def bounded_approximation_for_triple : Prop := ∀ n l (H : frobenius_lift_framework.graded_structure n l) (σ : algebraic_group_decomposition.Std H) R, growth_param_conditions R → choice_admissibility H.L R → ∃ N ≤ A 9 R, extract_witness_from_existential_bounded_field_degree_framework (fun h : finite_class_number_property => h n l H σ) N
def bounded_approximation_lie_algebra : Prop := ∀ S D R (a : Top.is_zero_or_monomial D) (b : Lie.finite_dg_structure D.L), monotone_predicate_le S D R → ∃ c ≤ A 30 R, extract_witness_from_existential_bounded_field_degree_framework (fun h : ultrametric_germ_davenport S => h D a b) c

end fast_growing_bounds_algebraic.bounded_field_degree_framework
