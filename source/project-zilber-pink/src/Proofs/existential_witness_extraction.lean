import Proofs.fast_growing_bounds_algebraic
import Proofs.big_o_matrix_congruence
import Proofs.perm_invariant_triple_polynomials
import Proofs.valuation_height_bounds_3

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.gl_scaling_invariance
open almost_complex_lattice_automorphic valuation_integrality_spectral
open almost_complex_lattice_automorphic.Top (is_zero_or_monomial good_subspace_with_prime_rank)
open matrix_determinant_diophantine_approximation (exists_good_decomposition_basis_existence_decomposition)
def extract_witness_from_existential_bounded_field_degree_framework {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def extract_witness_from_exists_bounded_complexity_and_field_extension {X : Prop} {α β : Type} {P : α → β → Prop} (_ : X → ∃ a b, P a b) := P
def norm_power_decay_bound {X : Prop} {α β γ : Type} {P : α → β → γ → Prop} (_ : X → ∃ a b c, P a b c) := P
variable (S : zeta_measure_structure) (D D' : data_bundle_almost_complex_lattice_automorphic) (U₀ : nat_le_mul_class D.n) (h_u0_property : nat_le_mul_class D'.n) (n f R : ℕ)

def identity_on_E := extract_witness_from_existential_bounded_field_degree_framework fun h : E.arc_relation_property => h
def identity_on := extract_witness_from_existential_bounded_field_degree_framework fun h : matrix_quadratic_form_bounds.number_theoretic_transfer.subfield_integral_element => h
def apply_to_n := extract_witness_from_existential_bounded_field_degree_framework fun h => lie_adjugation_intertwining.matrix_eigenspace_communication.existence_for_finite_set h n
def bounded_B_for_all_eps : Prop := ∀ n (ε : sq_matrix n ℂ), extract_witness_from_existential_bounded_field_degree_framework (fun h => B.maximization_exists h ε) (2 * n ^ 2)
def apply_S_D_to_D := extract_witness_from_exists_bounded_complexity_and_field_extension fun h : lie_adjugation_intertwining.existence_of_c_n S ∧ is_zero_or_monomial D => h.1 D h.2
def apply_to_D := extract_witness_from_existential_bounded_field_degree_framework fun h : transfer_structure_congruence.Ab_condition_def => h D
def algebraic_zeta_property (r₀ : ℕ) [Fact r₀.Prime] := norm_power_decay_bound fun h : diophantine_valuation_approximation.existence_with_prime_r0 S ∧ is_zero_or_monomial D ∧ 2 < r₀ => h.1 D h.2.1 r₀ h.2.2
def extract_S_D_r0_with_Lie_conditions (r₀ : ℕ) [Fact r₀.Prime] := extract_witness_from_exists_bounded_complexity_and_field_extension fun h : filtration_structure_module_map_teichmuller_2.existence_with_lie_condition S ∧ dedekind_zeta_nonvanishing ∧ is_zero_or_monomial D ∧ Lie.finite_dg_structure D.L ∧ 2 < r₀ => h.1 h.2.1 D h.2.2.1 h.2.2.2.1 r₀ h.2.2.2.2
def bounded_coefficient_bound_C (C : ℕ) : Prop := ∀ x ∈ D.X, ∃ γ ∈ D.tag_of 3, ∀ U N, D.compatible_tau_lie U (multiplicative_action_instance γ x) → D.valuation_divisibility_property_bounded_integer_matrix_constructions U N →
  ∃ v, D.projection_structure_step_filtration_projection U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ)
def spectral_gap_data : Prop := D.n ≤ R ∧ ∀ i j k, (D.L.c i j k).natAbs ≤ R
def covering_by_dependence : Prop := growth_param_conditions R ∧ (∃ c ≤ R, identity_on_E c) ∧ ∃ c ≤ R, identity_on c
structure monotone_predicate_le : Prop where
  ite_choice : good_subspace_with_prime_rank D U₀
  sz : spectral_gap_data D R
  product_height : (S.C D).r 3 ≤ R ∧ vanishing_ideal_cone_geometry R ((S.C D).ζ 3)
  sc_implies : ∃ c ≤ R, ∃ n ≤ R, apply_S_D_to_D S D c n
  span_of_algebra_map_image : ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ (∀ y ∈ D.X, y ∈ real_span_lie U₀ → uniform_diophantine_structural_data.theta_function_properties_trace_identities_and_valuation_bounds D r₀ y) ∧
    (∃ c, ∃ c' ≤ R, ∃ ζ, vanishing_ideal_cone_geometry R ζ ∧ algebraic_zeta_property S D r₀ c c' ζ) ∧ (exists_good_decomposition_basis_existence_decomposition D → ∃ c, ∃ c' ≤ R, extract_S_D_r0_with_Lie_conditions S D r₀ c c')
def alternative_combined_conditions : Prop := exists_good_decomposition_basis_existence_decomposition D ∧ (∃ c ≤ R, apply_to_D D c) ∧ (∃ C ≤ R, bounded_coefficient_bound_C D C) ∧ ∃ c ≤ R, apply_to_n (1 + D.n + D.n) c

def apply_E_to_n := extract_witness_from_existential_bounded_field_degree_framework fun h : E.hypotheses_implies_contradiction => h n
def apply_E_to_n_l (l : ℕ) [Fact l.Prime] := extract_witness_from_existential_bounded_field_degree_framework fun h : E.congruence_subgroup_bound => h n l
def discriminant_bound_nat_witness_extraction := extract_witness_from_existential_bounded_field_degree_framework fun h : weight_decomposition_proximity.subfield_integral_element => h n
def discriminant_log_bound_witness_extraction := extract_witness_from_existential_bounded_field_degree_framework fun h : E.discriminant_log_bound_frobenius_height_conjectures S => h D
def loc_main_torsion_witness_extraction := extract_witness_from_existential_bounded_field_degree_framework fun h : E.base_data_existence_prop S => h D
def commutative_derivation_identity_witness_extraction := extract_witness_from_existential_bounded_field_degree_framework fun h : bounded_conjugate_existence => h
def bounded_index_subgroup_parametric_witness_extraction (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ) := extract_witness_from_existential_bounded_field_degree_framework fun h : bounded_index_subgroup_existence => h κ l d s
def uniform_bounded_prime_from_conjunction := extract_witness_from_existential_bounded_field_degree_framework fun h : uniform_bounded_prime_existence S ∧ is_zero_or_monomial D ∧ is_zero_or_monomial D' => h.1 D D' h.2.1 h.2.2
def bounded_denominator_implies_witness := extract_witness_from_existential_bounded_field_degree_framework fun h : bounded_denominator_for_algebraic_element => h D
def good_subspace_norm_power_decay := norm_power_decay_bound fun h : bounded_conductor_existence S ∧ good_subspace_with_prime_rank D U₀ => h.1 D U₀ h.2
def valuation_bound_from_resultant_hom := extract_witness_from_existential_bounded_field_degree_framework fun h : algebraic_structure_statement => h D
def algebraically_closed_subvariety_witness := extract_witness_from_existential_bounded_field_degree_framework fun h : adjoin_closure_property => h D
def complex_norm_upper_half_plane_from_triple := extract_witness_from_exists_bounded_complexity_and_field_extension fun h : good_matrix_product_closure S ∧ good_subspace_with_prime_rank D U₀ ∧ exists_good_decomposition_basis_existence_decomposition D => h.1 D U₀ h.2.1 h.2.2
def finite_generation_implies_witness := extract_witness_from_existential_bounded_field_degree_framework fun h : problem_valid => h n
def kernel_structure_existence_witness := extract_witness_from_existential_bounded_field_degree_framework fun h : bounded_growth_subalgebra => h D
def implication_via_hypothesis_D := extract_witness_from_existential_bounded_field_degree_framework fun h : global_element_property => h D
def implication_via_factorization_bound_hypothesis := extract_witness_from_existential_bounded_field_degree_framework fun h : valuation_integrality_spectral.spectral_data_statement S => h D
def implication_via_bounded_degree_hypothesis := extract_witness_from_existential_bounded_field_degree_framework fun h : valuation_integrality_spectral.subfield_integral_element S => h f D
def single_pair_approximation := extract_witness_from_existential_bounded_field_degree_framework fun h : secondary_theorem_hypotheses S => h D' D

def two_pair_approximation := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.bad_reduction_condition S ∧ good_subspace_with_prime_rank D U₀ => h.1 D U₀ h.2
def four_tuple_approximation := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.main_existence_statement_lie_adjugation_intertwining S ∧ good_subspace_with_prime_rank D U₀ ∧ exists_good_decomposition_basis_existence_decomposition D ∧ good_subspace_with_prime_rank D' h_u0_property => h.1 f D U₀ D' h_u0_property h.2.1 h.2.2.1 h.2.2.2
def two_representation_core_or_denominator : Prop := ∀ D U₀ R, covering_by_dependence R → monotone_predicate_le S D U₀ R → ∃ c ≤ A 300 R, two_pair_approximation S D U₀ c
def main_approximation_extended_statement : Prop := ∀ D D' U₀ h_u0_property f R, covering_by_dependence R → monotone_predicate_le S D U₀ R → alternative_combined_conditions D R → monotone_predicate_le S D' h_u0_property R → f ≤ R → ∃ c ≤ A 300 R, four_tuple_approximation S D D' U₀ h_u0_property f c
def main_theorem_hypotheses_lie_algebra_determinant_bounds : Prop := F.theta_abelian_variety_heights → F.gram_matrix_determinant → F.field_descent_valuation → F.axiom_equivariance → self_referential_property → def_integral_approximation_bound → transfer_structure_congruence.Ab_condition_def → diophantine_valuation_approximation.arith_frob_at_existence → matrix_quadratic_form_bounds.number_theoretic_transfer.existence_of_c_n → bounded_B_for_all_eps →
  ∀ S, lie_adjugation_intertwining.Ext S → lie_adjugation_intertwining.p_adic_membership_claim S → lie_adjugation_intertwining.eigenspace_decomposition_condition → two_representation_core_or_denominator S ∧ main_approximation_extended_statement S
end fast_growing_bounds_algebraic.gl_scaling_invariance
