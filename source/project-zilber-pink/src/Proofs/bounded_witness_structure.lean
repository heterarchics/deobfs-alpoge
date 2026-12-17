import Proofs.constructible_curve_infimum
import Proofs.bounded_complex_properties
import Proofs.lie_algebra_det_bounds
import Proofs.bounded_growth_transcendence
import Proofs.analytic_chart_group_action
import Proofs.transcendence_valuation_bounds_2
import Proofs.transcendence_basis_transfer
import Proofs.representation_denominator_bound
import Proofs.bounded_height_solutions
import Proofs.diophantine_transfer_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.H
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.group_action_analytic_chart_data gl_scaling_invariance
variable (S : zeta_measure_structure) (D : data_bundle_almost_complex_lattice_automorphic) (R : ℕ)
def Le (j : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ A j R, P c

def h_apply_property_1 := extract_witness_from_existential_bounded_field_degree_framework fun h : analytic_equivalence_bound_instance => h D
structure h_structure : Prop where
  tower_one_lower_bound : growth_param_conditions R
  sz : gl_scaling_invariance.spectral_gap_data D R
  y0_in_domain_X : ‖D.y₀‖ ≤ R
  co : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ R
  us : ∃ c ≤ R, h_apply_property_1 D c
def h_apply_property_2 := extract_witness_from_existential_bounded_field_degree_framework fun h : group_action_bounds => h D
def h_apply_property_3 := extract_witness_from_existential_bounded_field_degree_framework fun h : subvariety_rank_equivalence => h D
def h_apply_property_4 (n : ℕ) := extract_witness_from_existential_bounded_field_degree_framework fun h : gl_n_over_l => h n
def h_apply_property_5 := extract_witness_from_existential_bounded_field_degree_framework fun h : core_or_divisibility_statement => h D
def h_apply_property_6 := extract_witness_from_existential_bounded_field_degree_framework fun h : uniqueness_claim => h D
def identity_on_E := extract_witness_from_existential_bounded_field_degree_framework fun h : group_action_analytic_chart_data.arc_relation_property => h D
def h_apply_property_8 (c₀ : ℕ) := extract_witness_from_existential_bounded_field_degree_framework fun h : growth_bound_def => h D c₀
def h_apply_property_9 (c₀ : ℕ) (d : Type) [Fintype d] := extract_witness_from_existential_bounded_field_degree_framework fun h : finite_chart_decomposition => h D c₀ d
def h_main_conjunction : Prop := ∀ D R c₀, h_structure D R → c₀ ≤ R → Le R 120 (h_apply_property_2 D) ∧ Le R 120 (h_apply_property_3 D) ∧ Le R 120 (h_apply_property_4 D.n) ∧ Le R 120 (h_apply_property_5 D) ∧
  Le R 120 (h_apply_property_6 D) ∧ Le R 120 (identity_on_E D) ∧ Le R 120 (h_apply_property_8 D c₀)
def hypothesis_chain_to_special_submonoid : Prop := N.arc_relation_property → N.structural_axioms → F.theta_abelian_variety_heights → F.gram_matrix_determinant → F.galois_gl_finite_fiber → F.field_descent_valuation → matrix_quadratic_form_bounds.number_theoretic_transfer.carlson_prop → matrix_quadratic_form_bounds.number_theoretic_transfer.bounded_linear_independence_and_denominators → h_main_conjunction
def main_statement_univ : Prop := ∀ D R c₀ (d : Type) [Fintype d], h_structure D R → c₀ ≤ R → Le R 200 (h_apply_property_9 D c₀ d)
def main_convergence_implication : Prop := group_action_analytic_solution.galois_module_decomposition → matrix_quadratic_form_bounds.number_theoretic_transfer.diophantine_approximation_property_number_theoretic_transfer → matrix_quadratic_form_bounds.number_theoretic_transfer.uniform_pair_reduction → matrix_quadratic_form_bounds.number_theoretic_transfer.interpolation_property → main_statement → h_main_conjunction → main_statement_univ

section
variable {D} (C : D.galois_descent_data_approximation_admissibility) (ζ : ℂ)
def apply_h_to_D_C := extract_witness_from_existential_bounded_field_degree_framework fun h : trivial_function_construction => h D C
def apply_to_D (m : ℕ) := extract_witness_from_existential_bounded_field_degree_framework fun h : existence_of_zeta_m_c C ζ m => h
def exists_family_with_bound : Prop := ∀ c₀, ∃ 𝓔, (∀ f ∈ 𝓔, matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.integer_matrix_properties f R (2 ^ R)) ∧ extract_witness_from_existential_bounded_field_degree_framework (fun h : h_zero_set_characterization ∧ is_admissible_algebraic_number C ζ => h.1 D C ζ h.2 c₀) 𝓔
structure main_hypothesis_structure_hypothesis_chains_and_bounded_existence : Prop where
  mk_derivative_from_leibniz : h_structure D R
  epsilon_M : is_admissible_algebraic_number C ζ
  cast_vec_int_to_rat : bounded_growth_height_transcendence.main_hypothesis_structure_hypothesis_chains_and_bounded_existence C ζ R
  weight_div_mul_left : ∃ b ≤ R, apply_h_to_D_C C (b : ℕ)
  modular_form_norm_estimates : ∃ c ≤ R, fast_growing_bounds_algebraic.bounded_truncation_existence C c
  eqn : exists_family_with_bound R C ζ
def lift_combined_hypothesis_mn_diophantine_approximation_lift (m n : ℕ) := extract_witness_from_existential_bounded_field_degree_framework fun h : theta_abelian_variety_heights ∧ is_admissible_algebraic_number C ζ ∧ H.bounded_truncation_existence C => h.1 D C ζ h.2.1 m n h.2.2
def lift_combined_hypothesis_m0mc1_diophantine_approximation_lift (m₀ m c₁ : ℕ) := extract_witness_from_existential_bounded_field_degree_framework fun h : list_extension_existence ∧ is_admissible_algebraic_number C ζ ∧ H.bounded_truncation_existence C ∧ existence_of_zeta_m_c C ζ m₀ => h.1 D C ζ h.2.1 m₀ m c₁ h.2.2.1 h.2.2.2
def existence_of_zeta_m_c : Prop := ∃ ζ, vanishing_ideal_cone_geometry R ζ ∧ is_admissible_algebraic_number C ζ ∧ ∃ m ≤ R, ∃ c ≤ R, apply_to_D C ζ m c
end
def apply_h_to_D_from_S := extract_witness_from_existential_bounded_field_degree_framework fun h : degree_bound_from_log_prime S => h D
def apply_h_to_D_from_S2 := extract_witness_from_existential_bounded_field_degree_framework fun h : prime_sum_vs_height_bound S => h D
def bounded_le_260_statement : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) ζ R m n, main_hypothesis_structure_hypothesis_chains_and_bounded_existence R C ζ → m ≤ R → n ≤ R → Le R 260 (lift_combined_hypothesis_mn_diophantine_approximation_lift C ζ m n)
def main_to_algebraic_independence : Prop := group_action_analytic_solution.domain_topology_conditions → group_action_analytic_solution.derivation_approximation_framework → matrix_quadratic_form_bounds.good_uniformization_hypotheses.eigenvalue_bound_set → group_action_analytic_solution.field_ring_hom_injective_nonsingular_lift → group_action_analytic_solution.connected_component_subgroup → group_action_analytic_solution.galois_module_decomposition → matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.poly_q → matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.ideal_generation_bounds → matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.algebra_extension_step → bilinear_form_shift_operator.zmod_two → matrix_quadratic_form_bounds.number_theoretic_transfer.norm_torsion_bound →
  matrix_quadratic_form_bounds.number_theoretic_transfer.transcendence_basis_auxiliary_polynomial → matrix_quadratic_form_bounds.number_theoretic_transfer.embedding_continuity → linear_independence_and_finite_rank → tate_curve_property → solution_space_is_ideal → parametric_extension_lemma → nilpotent_monodromy_condition → matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_embedding_counting → matrix_quadratic_form_bounds.number_theoretic_transfer.analytic_growth_rate_existence → matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_growth_ordering → matrix_quadratic_form_bounds.number_theoretic_transfer.cardinality_bound_via_normal_subgroup → matrix_quadratic_form_bounds.number_theoretic_transfer.cardinality_bound_union_of_parts_number_theoretic_transfer → main_statement_univ → bounded_le_260_statement
def bounded_le_320_statement : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) ζ R m₀ m c₁, main_hypothesis_structure_hypothesis_chains_and_bounded_existence R C ζ → m₀ ≤ R → m ≤ R → c₁ ≤ R → (∃ c ≤ R, apply_to_D C ζ m₀ c) →
  Le R 320 (lift_combined_hypothesis_m0mc1_diophantine_approximation_lift C ζ m₀ m c₁)
def secondary_theorem_implication : Prop := matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.nonvanishing_or_extension_property_transcendence_valuation_bounds → matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.valuation_subring_bound_transcendence_valuation_bounds → matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.equivariance_valuation_approximation → matrix_quadratic_form_bounds.number_theoretic_transfer.norm_torsion_bound → matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_bound_under_galois → matrix_quadratic_form_bounds.number_theoretic_transfer.main_axiom_system → matrix_quadratic_form_bounds.number_theoretic_transfer.height_inequality_with_valuation_constraints → h_field_automorphism_extension → field_automorphism_transfer → matrix_quadratic_form_bounds.F.structural_axioms →
  bounded_le_260_statement → bounded_le_320_statement
def main_bessel_function_bound : Prop := ∀ (S : zeta_measure_structure) D ζ R m₀, main_hypothesis_structure_hypothesis_chains_and_bounded_existence R (S.C D) ζ → commutativity_under_transfer (S.C D) → m₀ ≤ R → (∃ c ≤ R, apply_to_D (S.C D) ζ m₀ c) → Le R 360 (apply_h_to_D_from_S2 S D)
def main_conjecture_chain_3 : Prop := F.gram_matrix_determinant → matrix_quadratic_form_bounds.number_theoretic_transfer.existence_of_c_n → bounded_le_320_statement → bounded_growth_height_transcendence.def_family_of_subgroups true → bounded_growth_height_transcendence.def_family_of_subgroups false → main_bessel_function_bound
def radius_growth_property : Prop := ∀ (S : zeta_measure_structure) D R, growth_param_conditions R → (∃ c ≤ R, apply_h_to_D_from_S S D c) → (∃ c ≤ R, apply_h_to_D_from_S2 S D c) → alternative_bound_or_subalgebra (S.C D) (A 9 R)
def local_section_existence_hypothesis_chains_and_bounded_existence : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) R, growth_param_conditions R → C.r 3 + 2 ≤ R → bounded_growth_height_transcendence.evaluation_set_equivalence C R → existence_of_zeta_m_c R C →
  ∃ ζ, vanishing_ideal_cone_geometry (A 20 R) ζ ∧ is_admissible_algebraic_number C ζ ∧ exists_family_with_bound (A 20 R) C ζ ∧ ∃ m ≤ R, ∃ c ≤ R, apply_to_D C ζ m c

structure monotone_predicate_le : Prop where
  mk_derivative_from_leibniz : h_structure D R
  r : (S.C D).r 3 + 2 ≤ R
  cl : bounded_growth_height_transcendence.evaluation_set_equivalence (S.C D) R
  weight_div_mul_left : ∃ b ≤ R, apply_h_to_D_C (S.C D) (b : ℕ)
  modular_form_norm_estimates : ∃ c ≤ R, fast_growing_bounds_algebraic.bounded_truncation_existence (S.C D) c
  sz : ∃ c ≤ R, apply_h_to_D_from_S S D c
  submatrix_2 : existence_of_zeta_m_c R (S.C D)
def large_radius_conclusion : Prop := ∀ S D R, monotone_predicate_le S D R → alternative_bound_or_subalgebra (S.C D) (A 400 R)
def main_conjecture_chain_4 : Prop := (∀ (S : zeta_measure_structure) D, commutativity_under_transfer (S.C D)) → local_section_existence_hypothesis_chains_and_bounded_existence → main_bessel_function_bound → radius_growth_property → large_radius_conclusion
end fast_growing_bounds_algebraic.H
