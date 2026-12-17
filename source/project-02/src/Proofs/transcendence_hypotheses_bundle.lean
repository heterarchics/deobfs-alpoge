import Proofs.transcendence_main_implications
import Proofs.transcendence_degree_height_bounds
import Proofs.bounded_height_approximation
import Proofs.good_element_bounds
import Proofs.submatrix_determinant_system

noncomputable section

set_option linter.unusedVariables false

namespace bounded_height_framework.algebraic_independence_bounding

open Module reduced_basis_valuation IntermediateField special_subvariety_dynamical_conjectures scheme_height_bounds scheme_height_bounds.matrix_step_function_data_structure scheme_height_bounds.ultraproduct_transfer_framework
open scheme_height_bounds.binary_tree (top_determinant_sup height_bound_valuation_norm_height_bounds column_update_ratio)
open scoped Classical

structure main_hypotheses_bundle_transcendence_main_implications : Prop where
  defs : forcing_relation_axioms
  cutoff_function_def : definable_complex_functions_axioms
  uniform_finite_bound : uniform_finite_solution_bound
  element_degree_as_nat : height_axioms_hold_transcendence_main_implications
  form : frame_properties_hold
  half_module : transcendence_degree_bound_transcendence_main_implications_2
  q_cross_term : complex_encoding_properties
  fn : extended_defining_structure
  pl : full_module_structure
  cur : definable_enumeration_structure
  alg : measurable_function_class
  mon : ratio_suprema_closure
  trop : log_ratio_closure
  height : height_and_minimal_polynomial_bound
  clear : nonarchimedean_log_bound
  transfer : transcendence_height_bounds

structure valuation_frame_bundle : Prop where
  extended_scheme_structure_instance : main_prop_structure
  exact_transcendence_degree_integrality : coordinate_jacobian_bound
  val : Val.entropy_admissibility
  place : main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem
  term : binary_tree.entropy_admissibility
  lift_to_QD : ultraproduct_transfer_framework.entropy_admissibility

instance : has_nat_size hyperbolic_graph_data := ⟨fun S => S.g + S.n₀ + S.n₁ + S.A + S.m + S.s + S.r + S.M + S.M' + S.M₁ + S.L + S.L' + S.L₁⟩

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def auxiliary_polynomial_system_height_bound_transcendence {n : ℕ} (a : Fin (n + 1) × Fin (n + 1) → k) (z : Fin 2 → K) : Prop :=
  a ≠ 0 ∧ ∑ t, a t • (z 0 ^ (t.1 : ℕ) * z 1 ^ (t.2 : ℕ)) = 0

def bounded_coefficient_condition_transcendence_main_implications (N : ℕ) (X : Frame k K) {s : ℕ} (b : Fin s → k) : Prop :=
  ∀ i, (∃ n ≤ N, b i = (n : ℕ)) ∨ ∃ y : valuation_subring_data_reduced_basis_valuation k K, y.upper_tail_sup 0 X.x ∧ X.K y ≠ 0 ∧ y.val X.x = b i

end

abbrev graded_index_type (g n₀ n₁ : ℕ) : Type := Σ w : weight_set n₀ n₁, Fin (dim g w)

structure frame_data_structure_transcendence_main_implications (Γ : reduction_problem_data) (C : ∀ π, Γ.X π → two_generator_field_structure) (X : ∀ π x, Frame ℂ (C π x).K) (s : Γ.P → ℕ)
    (b : ∀ π, Γ.X π → Fin (s π) → ℂ) : Prop where
  cur : transcendental_extension_transcendental_valuation_approximation_2 Γ C
  x : bounded_and_interpolates Γ C fun π x => (X π x).x
  card : admissible_growth s
  adjoin_element_of_sequence : is_section_with_fiber Γ (fun π => Fin (s π)) b

structure main_transfer_properties : Prop where
  model {Γ : reduction_problem_data} {C} {n : Γ.P → ℕ} {a} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → admissible_growth n → is_section_with_fiber Γ (fun π => Fin (n π + 1) × Fin (n π + 1)) a →
    norm_decomposition Γ fun π x => auxiliary_polynomial_system_height_bound_transcendence (a π x) (C π x).z
  branch {Γ C X s b} : frame_data_structure_transcendence_main_implications Γ C X s b → norm_decomposition Γ fun π x => tower_solution (X π x) (b π x)
  exact {Γ : reduction_problem_data} {C X s b} {N : Γ.P → ℕ} : frame_data_structure_transcendence_main_implications Γ C X s b → admissible_growth N → norm_decomposition Γ fun π x => bounded_coefficient_condition_transcendence_main_implications (N π) (X π x) (b π x)
  clamped_quantized_step {Γ : reduction_problem_data} {C X s b} {L M : Γ.P → ℕ} {Q} : frame_data_structure_transcendence_main_implications Γ C X s b → admissible_growth L → admissible_growth M →
    vanishes_with_type Γ C (fun π => Fin (M π)) Q → norm_decomposition Γ fun π x => Set.range (Q π x) = clamped_quantized_step (X π x) (b π x) (L π)
  submodule_family_from_aux {Γ : reduction_problem_data} {C X s b} {w L : Γ.P → ℕ} : frame_data_structure_transcendence_main_implications Γ C X s b → admissible_growth L →
    norm_decomposition Γ fun π x => approximation_conditions_one_point_action_gl_transform (X π x) (s π) (w π) (L π)
  basis {Γ : reduction_problem_data} {C X s b} {w r : Γ.P → ℕ} {f} : frame_data_structure_transcendence_main_implications Γ C X s b → admissible_growth w → admissible_growth r →
    bounded_and_interpolates_with_type Γ C (fun π => Fin (r π)) f → norm_decomposition Γ fun π x => dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 (X π x) (w π) (f π x)
  pair {Γ : reduction_problem_data} {C X s b u φ} : frame_data_structure_transcendence_main_implications Γ C X s b → is_section_with_fiber Γ (fun π => Fin (s π)) u → bounded_and_interpolates Γ C φ →
    (∀ π x, tower_solution (X π x) (b π x) ∧ φ π x ∈ (X π x).R 2 0) → is_section_transcendence_main_implications Γ fun π x => prod_mk_2 (X π x) (b π x) (u π x) (φ π x)
  fixed {Γ : reduction_problem_data} {C X s b} {g n₀ n₁ N : Γ.P → ℕ} {e : ∀ π x w, Fin (dim (g π) w) → (C π x).K} :
    frame_data_structure_transcendence_main_implications Γ C X s b → admissible_growth g → admissible_growth n₀ → admissible_growth n₁ → admissible_growth N →
    (bounded_and_interpolates_with_type Γ C (fun π => graded_index_type (g π) (n₀ π) (n₁ π)) fun π x j => e π x j.1 j.2) →
      norm_decomposition Γ fun π x => frame_branch_basis_condition (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z (X π x) (b π x) (e π x)
  forcing_parametrized_solution_with_property {Γ : reduction_problem_data} {C} {s g n₀ n₁ N : Γ.P → ℕ} {b : ∀ π, Γ.X π → Fin (s π) → ℂ}
    {R : ∀ π x, Frame ℂ (C π x).K → (graded_index_type (g π) (n₀ π) (n₁ π) → (C π x).K) → Prop} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → admissible_growth s →
    is_section_with_fiber Γ (fun π => Fin (s π)) b → admissible_growth g → admissible_growth n₀ → admissible_growth n₁ → admissible_growth N → (∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ)
      (X : ∀ π x, Frame ℂ (ρ.pull_2 C π x).K) (e : ∀ π x w, Fin (dim (g (ρ.par π)) w) → (ρ.pull_2 C π x).K),
      (bounded_and_interpolates Γ' (ρ.pull_2 C) fun π x => (X π x).x) → (bounded_and_interpolates_with_type Γ' (ρ.pull_2 C)
        (fun π => graded_index_type (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π))) fun π x j => e π x j.1 j.2) →
      (∀ π x, frame_branch_basis_condition (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π)) (N (ρ.par π)) (N (ρ.par π)) (ρ.pull_2 C π x).z (X π x)
        (b _ (ρ.pt x)) (e π x)) → norm_decomposition Γ' fun π x => R _ (ρ.pt x) (X π x) fun j => e π x j.1 j.2) →
      norm_decomposition Γ fun π x => ∃ X e, frame_branch_basis_condition (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z X (b π x) e ∧
        R π x X fun j => e j.1 j.2
  construction_for_polynomial_evaluation {Γ : reduction_problem_data} {s r n' a : Γ.P → ℕ} {b} {u : ∀ π, Γ.X π → Fin (r π) → Fin (s π) → ℂ}
    (p : ∀ π, Fin (n' π) → MvPolynomial (Fin (s π)) ℤ) : admissible_growth s → admissible_growth r → admissible_growth n' → admissible_growth a →
    (∀ π j, mv_poly_size (p π j) ≤ a π) → is_section_with_fiber Γ (fun π => Fin (s π)) b →
    (is_section_with_fiber Γ (fun π => Fin (r π) × Fin (s π)) fun π x j => u π x j.1 j.2) → norm_decomposition Γ fun π x => singular_system_condition (p π) (b π x) (u π x)

def countability_condition : Prop := valuation_transcendence_main fun k K _ _ _ => ∀ (z : Fin 2 → K) (g n₀ n₁ N s : ℕ),
  {X : Frame k K | ∃ (j : Fin 2) (l l' : ℕ), X.x = l' + (z j - l)⁻¹}.Countable ∧ ∀ X : Frame k K,
    {b : Fin s → k | bounded_coefficient_condition_transcendence_main_implications N X b}.Countable ∧ ∀ b : Fin s → k, {f : graded_index_type g n₀ n₁ → K |
      ∃ e, frame_branch_basis_condition g n₀ n₁ N N z X b e ∧ f = fun j => e j.1 j.2}.Countable

def vanishing_criterion_frame : Prop := ∃ c : ℕ × ℕ × ℕ → ℕ, admissible_growth c ∧ ∀ (K : Type) [Field K] [Algebra dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K]
  (z : Fin 2 → K) (G : MvPolynomial (Fin 2) dual_algebraic_closure_Q) (g n n₀ n₁ N : ℕ), smooth_proper_integral_curve.quadratic_extension_data n z G → genus_2 dual_algebraic_closure_Q K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → c (n, n₀, n₁) ≤ N → ∃ (X : Frame dual_algebraic_closure_Q K) (s : ℕ) (b : Fin s → dual_algebraic_closure_Q)
    (e : ∀ w, Fin (dim g w) → K), bounded_coefficient_condition_transcendence_main_implications N X b ∧ frame_branch_basis_condition g n₀ n₁ N N z X b e

def range_finiteness_condition : Prop := Val.property_transfer_to_separable fun k K _ _ _ X s b => ∀ L, ∃ M ≤ s * s * (L + 1) * degree_2 X,
  ∃ Q : Fin M → valuation_subring_data_reduced_basis_valuation k K, Set.range Q = clamped_quantized_step X b L

def Lift : Prop := ∀ (K : Type) [Field K] [Algebra dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K] (z : Fin 2 → K) (X : Frame dual_algebraic_closure_Q K),
  adjoin dual_algebraic_closure_Q (Set.range z) = ⊤ → ∃ (σ : dual_algebraic_closure_Q →+* ℂ) (C : two_generator_field_structure) (j : K →+* C.K) (X' : Frame ℂ C.K)
    (sp : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K → valuation_subring_data_reduced_basis_valuation ℂ C.K), C.z = j ∘ z ∧ X'.x = j X.x ∧
    structure_good_function (pure () : Ultrafilter Unit) (F := fun _ => C.K) (fun _ => σ) (fun _ => j) ∧
    ideal_transfer_structure (pure () : Ultrafilter Unit) (F := fun _ => C.K) (fun _ => σ) (fun _ => j) (fun _ => sp) ∧
    (∀ (n : ℕ) (a : Fin (n + 1) × Fin (n + 1) → dual_algebraic_closure_Q), auxiliary_polynomial_system_height_bound_transcendence a z → auxiliary_polynomial_system_height_bound_transcendence (σ ∘ a) C.z ∧ C.filtered_ring_structure_witt_verschiebung_filtration (2 * n)) ∧
    ∀ (N s : ℕ) (b : Fin s → dual_algebraic_closure_Q), bounded_coefficient_condition_transcendence_main_implications N X b → bounded_coefficient_condition_transcendence_main_implications N X' (σ ∘ b)

def matrix_weighted_sum_identity : Prop := ∀ (P : Type) [has_nat_size P] (V J : P → Type) (r : P → ℕ)
  (A : ∀ π (τ : valuation_data_valuation_norm_height_bounds (V π)), Matrix (Fin (r π)) (J π) τ.k) (ω : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → J π → ℝ), admissible_growth r → uniform_measure_bound J →
  (uniformly_satisfies (fun π => Fin (r π) × J π) fun _ _ ρ j => polynomial_data_structure (fun π => V (ρ π)) fun π τ => A (ρ π) τ (j π).1 (j π).2) →
  (uniformly_satisfies J fun _ _ ρ j => grid_index_type (fun π => V (ρ π)) fun π τ => ω (ρ π) τ (j π)) →
    (grid_index_type V fun π τ => top_determinant_sup τ.v (A π τ) (ω π τ)) ∧ (grid_index_type V fun π τ => height_bound_valuation_norm_height_bounds τ.v (A π τ) (ω π τ)) ∧
      ∀ p : ∀ π (τ : valuation_data_valuation_norm_height_bounds (V π)), Fin (r π) → τ.k, indexed_compatible_family V (fun π => Fin (r π)) p →
        grid_index_type V fun π τ => column_update_ratio τ.v (A π τ) (ω π τ) (p π τ)

def basis_vector_weighted_sum_property_transcendence_main_implications : Prop := ∀ (P : Type) [has_nat_size P] (V : P → Type) (s M w : P → ℕ) (b : ∀ π, Fin (s π) → V π)
  (ξ : ∀ π, Fin (M π) → V π) (j : ∀ π, Fin (M π)), admissible_growth s → admissible_growth w →
    grid_index_type V fun π τ => wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π) (j π)

def mapped_vector_sum_property : Prop := ∀ (P : Type) [has_nat_size P] (V : P → Type) (S : P → hyperbolic_graph_data) (z : ∀ π, solution_data_main_conjecture_and_valuation_frame (V π) (S π)) (J : P → ℕ),
  admissible_growth S → admissible_growth J → is_log_ratio_of_suprema V fun π τ => ((z π).map τ.φ).final_bound_expression (J π) τ.v

def triple_mapped_vector_sum_property : Prop := ∀ (P : Type) [has_nat_size P] (V : P → Type) (g s M : P → ℕ)
  (z : ∀ π, main_arithmetic_geometry_results.pairing_pattern_structure.matrix_system_data (V π) (g π) (s π) (M π)), admissible_growth g → admissible_growth s → admissible_growth M →
    (is_log_ratio_of_suprema V fun π τ => ((z π).map τ.φ).neg_log_V1_weight τ.v) ∧ (is_log_ratio_of_suprema V fun π τ => ((z π).map τ.φ).neg_log_V2_weight τ.v) ∧
      is_log_ratio_of_suprema V fun π τ => ((z π).map τ.φ).top_index τ.v

def degree_injection_augmented_domain_implies_transfer : Prop := valuation_frame_bundle → main_hypotheses_bundle_transcendence_main_implications → main_transfer_properties
def cond_a_implies_b_d_e : Prop := valuation_frame_bundle → main_hypotheses_bundle_transcendence_main_implications → countability_condition
def uniform_bound_from_transfer_and_lift : Prop := valuation_frame_bundle → main_hypotheses_bundle_transcendence_main_implications → main_transfer_properties → Lift → vanishing_criterion_frame
def range_finiteness_from_injection_and_domain : Prop := valuation_frame_bundle → main_hypotheses_bundle_transcendence_main_implications → range_finiteness_condition
def lift_from_setup_hypotheses : Prop := valuation_frame_bundle → Lift
def matrix_norm_and_weighted_sum_from_valuations : Prop := measurable_function_class → ratio_suprema_closure → matrix_weighted_sum_identity ∧ basis_vector_weighted_sum_property_transcendence_main_implications
def mapped_vector_sum_from_valuations : Prop := measurable_function_class → ratio_suprema_closure → log_ratio_closure → matrix_weighted_sum_identity → basis_vector_weighted_sum_property_transcendence_main_implications → mapped_vector_sum_property
def triple_mapped_vector_sum_from_valuations : Prop := measurable_function_class → ratio_suprema_closure → log_ratio_closure → matrix_weighted_sum_identity → basis_vector_weighted_sum_property_transcendence_main_implications → triple_mapped_vector_sum_property
def main_implication_to_frame_data_existence_transcendence_main_implications_3 : Prop := valuation_frame_bundle → main_hypotheses_bundle_transcendence_main_implications → main_transfer_properties → countability_condition → vanishing_criterion_frame → range_finiteness_condition → Lift → matrix_weighted_sum_identity → basis_vector_weighted_sum_property_transcendence_main_implications → matrix_step_function_data_structure.existence_of_frame_data
def main_implication_to_multivariate_polynomial_frame_bound : Prop := valuation_frame_bundle → main_hypotheses_bundle_transcendence_main_implications → hypotheses_conjunction_scheme_height_bounds → main_conjecture_statement_scheme_height_bounds_2 → main_transfer_properties → countability_condition → range_finiteness_condition → Lift → mapped_vector_sum_property →
  matrix_step_function_data_structure.field_setup.indexed_bundle_construction
def main_implication_to_combined_volume_place_bound : Prop := valuation_frame_bundle → main_hypotheses_bundle_transcendence_main_implications → norm_compatibility_property → main_arithmetic_geometry_results.height_degree_inequality → main_arithmetic_geometry_results.frame_span_condition → main_arithmetic_geometry_results.index_type_resolution_approximation_system → main_transfer_properties → countability_condition → range_finiteness_condition → Lift →
  triple_mapped_vector_sum_property → matrix_step_function_data_structure.existence_of_frame_data → main_arithmetic_geometry_results.combined_volume_place_bound

end bounded_height_framework.algebraic_independence_bounding
