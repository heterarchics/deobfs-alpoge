import Proofs.bounded_approximation
import Proofs.lie_algebra_det_bounds
import Proofs.polynomial_eval_growth
import Proofs.graded_analytic_functions
import Proofs.submodule_height_bounds
import Proofs.approximation_data_valuation

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.galois_descent_iterated_bounds
open almost_complex_lattice_automorphic gl_scaling_invariance bounded_approximation_properties_2 Matrix
open almost_complex_lattice_automorphic.Top (good_subspace_with_prime_rank)
open matrix_determinant_diophantine_approximation (exists_good_decomposition_basis_existence_decomposition)
abbrev exists_le_witness (R : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ R, P c
variable (S : zeta_measure_structure) (D D' : data_bundle_almost_complex_lattice_automorphic) (U₀ : nat_le_mul_class D.n) (h_u0_property : nat_le_mul_class D'.n) (n s a R : ℕ)

def polynomial_vanishing_bound_witness_extraction := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.polynomial_vanishing_bound_lie_adjugation_intertwining => h n
def perturbed_evaluation_nonvanishing_witness_extraction := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.perturbed_evaluation_nonvanishing => h n
def limit_polynomial_integral_coefficient_witness_extraction := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.lub_bound_property => h n
def common_denominator_bound_witness_extraction := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.common_denominator_bound_lie_adjugation_intertwining => h n
def uniform_vanishing_bound_witness_extraction := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.T_property_with_injective_weight_bound => h n s
def trivial_hypothesis_gives := extract_witness_from_existential_bounded_field_degree_framework fun _ : True => transfer_structure_congruence.integral_lift_result.equiv_extension_pointwise_iff n
def adjoin_computation_bound_witness_extraction := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.main_claim_30 => h D
def apply_nonvanishing_integer_point_at_D := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.nonvanishing_integer_point => h D
def apply_existence_of_approximation_data_at_D := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.main_claim_40_from_2 => h D
def apply_field_extension_congruence_at_D_S := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.field_extension_congruence S => h D
def apply_homogeneous_polynomial_vanishing_at_D_S := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.homogeneous_polynomial_vanishing_lie_adjugation_intertwining S => h D
def implication_via_conjunction_left := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.main_claim_40_from ∧ exists_good_decomposition_basis_existence_decomposition D => h.1 D h.2
def implication_via_conjunction_left_alt := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.prop_step_bound_10_to_30 ∧ exists_good_decomposition_basis_existence_decomposition D => h.1 D h.2
def eval_conj_from_valuation_extension_auxiliary_evaluations_2 := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.valuation_log_growth S ∧ exists_good_decomposition_basis_existence_decomposition D => h.1 D h.2
def implication_via_conjunction_with_S := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.main_claim_60_from S ∧ exists_good_decomposition_basis_existence_decomposition D => h.1 D h.2
def implication_via_conjunction_with_S_alt := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.real_field_extension_bound S ∧ exists_good_decomposition_basis_existence_decomposition D => h.1 D h.2
def apply_finite_coloring_units_to_D_g := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.def_conjecture_hypothesis_coercions_4 S ∧ exists_good_decomposition_basis_existence_decomposition D => h.1 D h.2
def implication_via_conjunction_W := extract_witness_from_existential_bounded_field_degree_framework fun h : weight_decomposition_proximity.existence_of_reduction ∧ W.irreducibility_and_nonzero D => h.1 D h.2
def implication_via_conjunction_W_n := extract_witness_from_existential_bounded_field_degree_framework fun h : weight_decomposition_proximity.transfer_existence_weight_decomposition_proximity ∧ W.irreducibility_and_nonzero D => h.1 D h.2 n
def implication_via_conjunction_W_alt := extract_witness_from_exists_bounded_complexity_and_field_extension fun h : lie_adjugation_intertwining.prop_step_bound_9_to_20 ∧ W.irreducibility_and_nonzero D => h.1 D h.2
def eval_at_n_from_valuation_extension_auxiliary_evaluations_6 := extract_witness_from_existential_bounded_field_degree_framework fun h : matrix_determinant_diophantine_approximation.ackermann_growth_bounds_3 => h n
def eval_at_n_from_valuation_extension_auxiliary_evaluations_7 := extract_witness_from_existential_bounded_field_degree_framework fun h : matrix_determinant_diophantine_approximation.self_referential_bounded_existence_a => h n
def eval_at_n_from_valuation_extension_auxiliary_evaluations_8 := extract_witness_from_existential_bounded_field_degree_framework fun h : matrix_determinant_diophantine_approximation.sum_decay_bound => h n
def implication_via_W_direct := extract_witness_from_existential_bounded_field_degree_framework fun h : W.lift_property_through_extension => h n
def eval_at_n_from_valuation_extension_auxiliary_evaluations_4 := extract_witness_from_existential_bounded_field_degree_framework fun h : analytic_functions_and_graded_rings.auxiliary_condition_f S => h n
def eval_triple_from := extract_witness_from_existential_bounded_field_degree_framework fun h : analytic_functions_and_graded_rings.construction_condition S ∧ exists_good_decomposition_basis_existence_decomposition D ∧ schwarz_vanishing_approximation.polynomial_data_structure (S.C D) => h.1 D h.2.1 h.2.2 n
def eval_conj_from_valuation_extension_auxiliary_evaluations_4 := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.prop_step_bound_20_to_40 S ∧ exists_good_decomposition_basis_existence_decomposition D => h.1 D h.2 n
def indexed_implication_via_conjunction (j : ℕ) := extract_witness_from_existential_bounded_field_degree_framework fun h : extract_witness_from_existential_bounded_field_degree_framework (fun h : lie_adjugation_intertwining.reduction_and_galois_descent ∧ exists_good_decomposition_basis_existence_decomposition D => h.1 D D' h.2) n => h j
def decompose_multi_conjunction_implication := extract_witness_from_existential_bounded_field_degree_framework fun h : lie_adjugation_intertwining.proportional_to_algebraic S ∧ good_subspace_with_prime_rank D U₀ ∧ exists_good_decomposition_basis_existence_decomposition D ∧ good_subspace_with_prime_rank D' h_u0_property => h.1 D U₀ D' h_u0_property h.2.1 h.2.2.1 h.2.2.2
def implication_via_hom_conjunction (α : lie_adjugation_intertwining.compatible_embedding_structure D D') := extract_witness_from_existential_bounded_field_degree_framework fun h : E.homomorphism_degree_bound S ∧ D.Hom D' α => h.1 D D' α h.2
def bounded_degree_property_via_witness_extraction := extract_witness_from_existential_bounded_field_degree_framework fun h : E.definition_coefficient_bounds_4 S => h D
def implication_via_conjunction := trivial_prop_to_predicate fun h : matrix_determinant_diophantine_approximation.parametric_transfer_property S ∧ exists_good_decomposition_basis_existence_decomposition D => h.1 D h.2 n
def implication_via_conjunction_alt := trivial_prop_to_predicate fun h : smoothness_elimination_density.parametric_transfer_property S ∧ exists_good_decomposition_basis_existence_decomposition D => h.1 D h.2 n

structure h_structure : Prop where
  tower_one_lower_bound : growth_param_conditions R
  sz : gl_scaling_invariance.spectral_gap_data D R
  red : polynomial_set_property D R
  submatrix_2 : exists_le_witness R (apply_to_D D)
  exists_integer_vector_sequence : exists_le_witness R (apply_nonvanishing_integer_point_at_D D)
  adjoin_computation_bound_from_galois : exists_le_witness R (adjoin_computation_bound_witness_extraction D)
def height_bound_with_degree_condition : Prop := (S.C D).r 3 ≤ R ∧ ∃ k ≤ R, good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 ((S.C D).θ 3) k
def quadratic_form_bound_under_symplectic_action_matrix_determinant_diophantine_approximation : Prop := ∃ c ≤ R, ∃ r z, implication_via_conjunction S D n c r z
abbrev determinant_nat_abs : ℕ := (transpose_relation D.L ℤ).det.natAbs
def exists_bounded_solution_with_divisibility : Prop := ∃ c ≤ R, ∃ r z, implication_via_conjunction_alt S D n c r z ∧ ∀ Q : ℕ, ∃ Ξ, W.is_zariski_dense_subset D 3 Q Ξ ∧ ∀ y ∈ Ξ,
  W.multiplicative_submultiplicative D ((determinant_nat_abs D + Q + 5) ^ c) y ∧ W.nonvanishing_up_to_scalar ((determinant_nat_abs D + Q + 5) ^ c : ℕ) (z D 3 y)
def existence_of_nonzero_scaling_with_bound_galois_descent_iterated_bounds {r : ℕ} (z : vec_2 D.n ℝ → Fin r → ℂ) : Prop := ∀ w, W.embedding_data_automorphic_transfer_framework D 3 w z a →
  ∃ ρ d : ℂ, ∃ k ≤ R, ρ ≠ 0 ∧ d ≠ 0 ∧ W.bounded_integral_element_conjecture_hypothesis_coercions R d ∧ 0 < k ∧ W.paired_relation_structure D.X R d k w (fun x => ρ • z x) ((S.C D).θ 3)
def separation_implies_finiteness : Prop := ∃ c ≤ R, ∃ r z, implication_via_conjunction_alt S D n c r z ∧ existence_of_nonzero_scaling_with_bound_galois_descent_iterated_bounds S D ((determinant_nat_abs D + 5) ^ c) R (z D 3)
def exists_decomposition_with_denominator_bound (c : ℕ) : Prop := ∃ e w w' : ℕ, 0 < e ∧ 0 < w ∧ 0 < w' ∧ e + w + w' ≤ c ∧ ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧
  W.bounded_integral_element_conjecture_hypothesis_coercions ((Real.log N + 2) ^ c) d ∧ ∀ α, W.theta_functoriality D D α N (determinant_nat_abs D + 3) → (∀ i k, (α i k).den ∣ N) → ∃ j, D.smooth_decay_condition j ∧
    W.paired_relation_structure D.X ((Real.log N + 2) ^ c) d w w' (fun y i => j y * (S.C D).θ 3 (W.integrality_conditions_main α y) i ^ e) ((S.C D).θ 3)

def h_injectivity_bound : Prop := ∀ e, polynomial_vanishing_bound_witness_extraction e (e.factorial + 3 * e + 4) ∧ perturbed_evaluation_nonvanishing_witness_extraction e (2 * e + 3) ∧ limit_polynomial_integral_coefficient_witness_extraction e (e + 4) ∧ common_denominator_bound_witness_extraction e (e + 2) ∧
  ∀ s, uniform_vanishing_bound_witness_extraction e s (e * e * s + e + (e.factorial + 2 * e + (1 + e ^ 2 + 3 * e ^ 2)))
def bounded_kernel_degree_bound : Prop := ∀ n R, growth_param_conditions R → n ≤ R → exists_le_witness (A 20 R) (trivial_hypothesis_gives n)
def main_claim_30 : Prop := ∀ D R, growth_param_conditions R → gl_scaling_invariance.spectral_gap_data D R → exists_le_witness R (apply_to_n (1 + D.n + D.n)) → exists_le_witness (A 30 R) (adjoin_computation_bound_witness_extraction D)
def nonvanishing_integer_point : Prop := bounded_kernel_degree_bound → ∀ D R, growth_param_conditions R → gl_scaling_invariance.spectral_gap_data D R → bounded_integer_vector_property_bounded_approximation_properties_2 D R → exists_le_witness (A 60 R) (apply_nonvanishing_integer_point_at_D D)
def main_claim_40_from_2 : Prop := quadratic_bound_property_bounded_approximation_properties_2 → ∀ D R, h_structure D R → exists_le_witness R (apply_to_n (1 + D.n + D.n)) → exists_le_witness (A 40 R) (apply_existence_of_approximation_data_at_D D)
def main_claim_40_from : Prop := h_injectivity_bound → ∀ D R, exists_good_decomposition_basis_existence_decomposition D → h_structure D R → quadratic_form_bound_under_symplectic_action_matrix_determinant_diophantine_approximation S D D.n R → exists_le_witness (A 40 R) (implication_via_conjunction_left D)
def main_claim_60_from : Prop := h_injectivity_bound → ∀ D R, growth_param_conditions R → D.n ≤ R → height_bound_with_degree_condition S D R → exists_le_witness R (apply_homogeneous_polynomial_vanishing_at_D_S S D) → exists_le_witness R (eval_conj_from_valuation_extension_auxiliary_evaluations_2 S D) → exists_le_witness (A 60 R) (implication_via_conjunction_with_S S D)
def field_extension_congruence : Prop := ∀ D R, h_structure D R → exists_le_witness (A 40 R) (apply_field_extension_congruence_at_D_S S D)
def real_field_extension_bound : Prop := h_injectivity_bound → ∀ D R, h_structure D R → height_bound_with_degree_condition S D R → exists_le_witness R (implication_via_conjunction_left D) → exists_le_witness R (implication_via_conjunction_with_S S D) → exists_le_witness R (apply_field_extension_congruence_at_D_S S D) → exists_le_witness (A 40 R) (implication_via_conjunction_with_S_alt S D)
def def_conjecture_hypothesis_coercions_4 : Prop := bounded_kernel_degree_bound → ∀ D R, h_structure D R → exists_le_witness R (implication_via_conjunction_with_S_alt S D) →
  (∃ y k, (S.C D).monotone_predicate_le k y ∧ (S.C D).bounded_growth_embeddings k y R ∧ Module.finrank ℚ k ≤ R) → exists_le_witness (A 60 R) (apply_finite_coloring_units_to_D_g S D)
def prop_step_bound_9_to_20 : Prop := factorial_divisibility_property → ∀ D R R', W.irreducibility_and_nonzero D → growth_param_conditions R → D.n ≤ R → R ≤ R' → exists_le_witness R' (apply_existence_of_approximation_data_at_D D) → exists_le_witness R' (implication_via_conjunction_W D) →
  (∀ f ≤ A 9 R, exists_le_witness R' (discriminant_bound_nat_witness_extraction f) ∧ exists_le_witness R' (implication_via_conjunction_W_n D f)) → ∃ n ≤ R', exists_le_witness (A 20 R') (implication_via_conjunction_W_alt D n)
def prop_step_bound_10_to_30 : Prop := ∀ D n R, exists_good_decomposition_basis_existence_decomposition D → growth_param_conditions R → gl_scaling_invariance.spectral_gap_data D R → n ≤ R → exists_le_witness R (implication_via_conjunction_W_alt D n) → quadratic_form_bound_under_symplectic_action_matrix_determinant_diophantine_approximation S D (n + D.n) R → exists_le_witness (A 30 R) (implication_via_conjunction_left_alt D)
def auxiliary_condition_f : Prop := ∀ n R, growth_param_conditions R → n ≤ R → exists_le_witness R (eval_at_n_from_valuation_extension_auxiliary_evaluations_6 n) → exists_le_witness R (eval_at_n_from_valuation_extension_auxiliary_evaluations_7 n) → exists_le_witness R (eval_at_n_from_valuation_extension_auxiliary_evaluations_8 n) → exists_le_witness (A 60 R) (eval_at_n_from_valuation_extension_auxiliary_evaluations_4 S n)
def prop_step_bound_20_to_40 : Prop := ∀ D n R, exists_good_decomposition_basis_existence_decomposition D → growth_param_conditions R → D.n ≤ R → exists_le_witness R (eval_triple_from S D n) → exists_le_witness R (eval_at_n_from_valuation_extension_auxiliary_evaluations_4 S n) → exists_le_witness R (eval_conj_from_valuation_extension_auxiliary_evaluations_2 S D) → exists_le_witness (A 40 R) (eval_conj_from_valuation_extension_auxiliary_evaluations_4 S D n)
def prop_theta3_transfer : Prop := ∀ F, fast_growing_structure F → uniform_filtration_lift_structure F S → ∀ D R y, bounded_integral_element_bounded_integrality D R → irreducible_triple_structure.main_structure_valuation_subgroup_factorization D R y → irreducible_triple_structure.contraction_like_map (iterate_99 F R) ((S.C D).θ 3 y)
def prop_step_bound_20_to_9 : Prop := ∀ D n R R', growth_param_conditions R → gl_scaling_invariance.spectral_gap_data D R → height_bound_with_degree_condition S D R → exists_le_witness R (implication_via_W_direct D.n) → exists_bounded_solution_with_divisibility S D n R → A 20 R ≤ R' →
  (∀ y, W.multiplicative_submultiplicative D (A 20 R) y → W.nonvanishing_up_to_scalar R' ((S.C D).θ 3 y)) → separation_implies_finiteness S D n (A 9 R')
def construction_condition : Prop := ∀ D n R, exists_good_decomposition_basis_existence_decomposition D → growth_param_conditions R → gl_scaling_invariance.spectral_gap_data D R → separation_implies_finiteness S D (n + D.n) R →
  exists_le_witness (A 30 R) (eval_triple_from S D n) ∧ exists_le_witness (A 30 R) (exists_decomposition_with_denominator_bound S D) ∧ exists_le_witness (A 40 R) (eval_conj_from_valuation_extension_auxiliary_evaluations_2 S D)
def proportional_to_algebraic : Prop := ∀ D U₀ D' h_u0_property R n c_i_in_E nat_seq_to_real_seq, growth_param_conditions R → eval_conj_from_valuation_extension_auxiliary_evaluations_4 S D n c_i_in_E → apply_finite_coloring_units_to_D_g S D nat_seq_to_real_seq → exists_le_witness R (indexed_implication_via_conjunction D D' n ((2 * nat_seq_to_real_seq + 4) * c_i_in_E)) →
  exists_le_witness R (four_tuple_approximation S D D' U₀ h_u0_property (n + 1)) → exists_le_witness (A 60 R) (decompose_multi_conjunction_implication S D D' U₀ h_u0_property)
def with_gamma_bound : Set (nat_le_mul_class D.n) := {W | ∃ γ ∈ D.tag_of 3, W = U₀.map (int_vec_to_rat γ).mulVecLin}
variable {D D'} in
structure good_homomorphism_data (α : lie_adjugation_intertwining.compatible_embedding_structure D D') : Prop where
  hom : D.Hom D' α ∧ good_subspace_with_prime_rank D' h_u0_property ∧ (∀ a, α *ᵥ a ∈ h_u0_property) ∧ ∃ N ≤ R, D'.valuation_divisibility_property_bounded_integer_matrix_constructions h_u0_property N
  mk_derivative_from_leibniz : h_structure D' R ∧ bounded_integer_vector_property_bounded_approximation_properties_2 D' R
  ht : exists_le_witness R (implication_via_hom_conjunction S D D' α) ∧ exists_le_witness R (implication_via_conjunction_with_S_alt S D') ∧ ∀ W ∈ with_gamma_bound D' h_u0_property, exists_le_witness R (two_pair_approximation S D' W)
def self_referential_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R (ι : Type) [Fintype ι] (E : ι → data_bundle_almost_complex_lattice_automorphic) (α : ∀ j, lie_adjugation_intertwining.compatible_embedding_structure D (E j)) (β : ∀ j, lie_adjugation_intertwining.compatible_embedding_structure (E j) D) (U₀ : ∀ j, nat_le_mul_class (E j).n),
  growth_param_conditions R → D.n ≤ R → Fintype.card ι ≤ R → (∀ j, good_homomorphism_data S (U₀ j) R (α j) ∧ neighborhood_structure R (β j) ∧ ∀ j', ∀ W ∈ with_gamma_bound _ (U₀ j), ∀ W' ∈ with_gamma_bound _ (U₀ j'),
    exists_le_witness R (decompose_multi_conjunction_implication S (E j) (E j') W W')) → (∀ U y, almost_complex_lattice_automorphic.E.valuation_det_bounds D U y → Minimal (fun V => D.stewart_theorem_identity V y ∧ V ≠ ⊥) U → ∀ a ∈ U,
      ∑ j, β j *ᵥ α j *ᵥ a = a) → exists_le_witness (A 99 R) (bounded_degree_property_via_witness_extraction S D)
end fast_growing_bounds_algebraic.galois_descent_iterated_bounds
