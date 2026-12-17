import Proofs.valuation_frame_bounds

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

def finite_solution_set_eighth_powers : Prop := ∀ c : Fin 4 → ℤ, (∀ i, c i ≠ 0) →
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ ∑ i, c i * y i ^ 8 = 0 ∧ (∀ i, y i ≠ 0) ∧
    ∀ i j, i ≠ j → c i * y i ^ 8 + c j * y j ^ 8 ≠ 0}.Finite

def holds_free_lattice_evaluation (P : ∀ (K F : Type) [NormedField K] [Field F] [Algebra K F], Derivation K F F → (Fin 4 → F) → K → Prop) :
    Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (la : K), ‖(2 : K)‖ = 1 / 2 → P K F D a la

def conjecture_variant_1 : Prop := holds_free_lattice_evaluation fun K F _ _ _ D a _ => derivation_kernel_condition D → transcendental_degree_one_with_rational_algebraic K F → integral_section_main D → valuation_family_main_theorem.sub_equiv_inductive D a → eighth_power_decomposition (closure_set a)
def conjecture_variant_padic : Prop := schanuel_constants fun p _ F _ _ D => p = 2 → derivation_kernel_condition D ∧ transcendental_degree_one_with_rational_algebraic (PadicAlgCl p) F ∧ integral_section_main D
def frobenius_energy_measure : Prop := ∀ (R : Type) [Field R] [CharZero R],
  {u : Fin 4 → ℚ | u 0 = 1 ∧ (∀ i, u i ≠ 0) ∧ eighth_power_decomposition fun i => (u i : R)}.Finite

def approximation_lower_bounds : Prop := holds_free_lattice_evaluation fun K F _ _ _ _ a _ => transcendental_degree_one_with_rational_algebraic K F → Transcendental K (a 1) → Spec K (a 1)
def conjecture_variant_over_padic : Prop := Over fun p _ F _ _ D => p = 2 → ∀ l (A : full_covering_structure l D), A.approximation_conditions_one_point_action_gl_transform → derivation_kernel_condition D →
  transcendental_degree_one_with_rational_algebraic (PadicAlgCl p) F → integral_section_main D
def conjecture_variant : Prop := holds_free_lattice_evaluation fun _ _ _ _ _ D a la => integral_section_main D → mirror_pair_structure D a la → algebraic_cocycle_data D a la
def conjecture_variant_eighth_root_neg_one : Prop := holds_free_lattice_evaluation fun K F _ _ _ D a ζ => ζ ^ 8 = -1 → derivation_kernel_condition D → transcendental_degree_one_with_rational_algebraic K F → integral_section_main D → valuation_family_main_theorem.sub_equiv_inductive D a →
  ∃ i la, let b := valuation_family_main_theorem.flat_case_split (algebraMap K F ζ) i a; let b' := fun j => b j / b 3
    mirror_pair_structure D b' la ∧ (good_hypothesis K b' ∨ circuit_complexity_encoding K b' ∧ support_function_maximizer_membership K b')
def One : Prop := holds_free_lattice_evaluation fun K _ _ _ _ D a la => valuation_compatibility_state_machine_expansion D a la → good_hypothesis K a ∨ circuit_complexity_encoding K a → ¬ le_bound_one_quarter K a → congruence_subgroups_units K a
def choice_flat_bound : Prop := holds_free_lattice_evaluation fun K F _ _ _ D a la => valuation_compatibility_state_machine_expansion D a la → ∀ (v j k k' : K) (m : ℝ), 0 < m → ‖v‖ < 1 → ‖j‖ ≤ ‖v‖ →
  Lt_relation K (a 1) (element_a2_minus_one a ^ 2 + algebraMap K F j * element_a2_minus_one a - (algebraMap K F v * (1 + a 1)) ^ 2) (‖v‖ ^ 2) →
  Lt_relation K (a 1) (element_a0_minus_a1 a ^ 2 + algebraMap K F j * element_a0_minus_a1 a * a 1 - (algebraMap K F v * (1 + a 1)) ^ 2) (‖v‖ ^ 2) →
  Le K (a 1) (matrix_entry_ratio D a la 0 1 - algebraMap K F k * a 0 * a 1) m → Le K (a 1) (matrix_entry_ratio D a la 2 3 - algebraMap K F k' * a 2) m →
  v ≠ 0 → ∃ c : K, Le K (a 1) (matrix_entry_ratio D a la 0 2 - algebraMap K F c * a 0 * a 2) (m / ‖v‖)
def paired_orthogonality : Prop := holds_free_lattice_evaluation fun K _ _ _ _ D a la => valuation_compatibility_state_machine_expansion D a la → congruence_subgroups_units K a →
  aeval_valuation_expansion D a la ∧ gowers_sphere_energy_bounds K (a 1) (a 0) (a 1) (a 2) (pair_lift_map (1 / 2))
def eventually_rat_approximation_pow4 : Prop := holds_free_lattice_evaluation fun K _ _ _ _ D a la => valuation_compatibility_state_machine_expansion D a la → support_function_maximizer_membership K a → ¬ le_bound_one_quarter K a
def single_map_equivalence_data : Prop := holds_free_lattice_evaluation fun K _ _ _ _ D a la => valuation_compatibility_state_machine_expansion D a la → aeval_valuation_expansion D a la → witt_congruence_pair K a (pair_lift_map (1 / 2)) →
  ∃ r < pair_lift_map (1 / 2), witt_congruence_pair K a r
def diophantine_height_bounds : Prop := holds_free_lattice_evaluation fun K _ _ _ _ D a la => valuation_compatibility_state_machine_expansion D a la → aeval_valuation_expansion D a la → ∀ r < pair_lift_map (1 / 2), witt_congruence_pair K a r →
  witt_congruence_pair K a (pair_lift_map (7 / 4))
def final_witness : Prop := holds_free_lattice_evaluation fun K _ _ _ _ D a la => valuation_compatibility_state_machine_expansion D a la → aeval_valuation_expansion D a la → witt_congruence_pair K a (pair_lift_map (7 / 4)) → eighth_power_decomposition (closure_set a)

def main_implication_a_valuation_derivation_core : Prop := approximation_lower_bounds → existence_of_tree → valuation_dichotomy_main.prime_two_valuation_decomposition → conjecture_variant_over_padic
def main_implication_b_valuation_derivation_core : Prop := padic_logarithm_existence_derivation_valuation_complex_2 → auxiliary_structure_system_frame → cubic_discriminant_nonzero_implies_property → norm_le_one_case → norm_gt_one_case → conjecture_variant_over_padic → conjecture_variant_padic
def main_implication_c_valuation_derivation_core : Prop := valuation_family_main_theorem.uniform_shift_bound_section_bundle_quotient → valuation_family_main_theorem.Choice → valuation_family_main_theorem.choice_nonvanishing → valuation_family_main_theorem.wronskian_linear_combination → valuation_family_main_theorem.bounded_index_compression → valuation_family_main_theorem.decomposition_data_submodule_elimination_and_entropy_2 → conjecture_variant_eighth_root_neg_one
def conjunction_implies_opaque_result_def : Prop := choice_flat_bound → paired_orthogonality
def lemma_b_implication_def : Prop := choice_flat_bound → eventually_rat_approximation_pow4
def main_chain : Prop := approximation_lower_bounds → conjecture_variant → conjecture_variant_eighth_root_neg_one → One → paired_orthogonality → eventually_rat_approximation_pow4 → single_map_equivalence_data → diophantine_height_bounds → final_witness → conjecture_variant_1
def main_implication_d_valuation_derivation_core : Prop := step_function_structure_matrix_step_filtration_foundations → conjecture_variant_padic → valuation_family_main_theorem.wronskian_linear_combination → valuation_family_main_theorem.derivation_valuation_existence_valuation_family_main_theorem → conjecture_variant_1 → frobenius_energy_measure → finite_solution_set_eighth_powers

theorem main_theorem_valuation_derivation_core (r : valuation_family_main_theorem.uniform_shift_bound_section_bundle_quotient) (c : valuation_family_main_theorem.Choice) (t : valuation_family_main_theorem.choice_nonvanishing) (w : valuation_family_main_theorem.wronskian_linear_combination) (p : valuation_family_main_theorem.bounded_index_compression)
    (y : valuation_family_main_theorem.decomposition_data_submodule_elimination_and_entropy_2) (h1 : approximation_lower_bounds) (h2 : conjecture_variant) (h3 : main_implication_c_valuation_derivation_core) (h4 : One) (h5 : choice_flat_bound) (reduction_coordinate_height_dichotomy : conjunction_implies_opaque_result_def)
    (h7 : lemma_b_implication_def) (z_sub_x_ne_zero : single_map_equivalence_data) (h_sub_ne_zero : diophantine_height_bounds) (eval_sum_result : final_witness) (hd_one_one : main_chain) : conjecture_variant_1 :=
  hd_one_one h1 h2 (h3 r c t w p y) h4 (reduction_coordinate_height_dichotomy h5) (h7 h5) z_sub_x_ne_zero h_sub_ne_zero eval_sum_result

end bounded_height_framework.valuation_derivation_core
