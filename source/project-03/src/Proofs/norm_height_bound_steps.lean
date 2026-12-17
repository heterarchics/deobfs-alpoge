module
public import Proofs.witt_eval_approximation
public import Proofs.p_adic_height_bound
public import Proofs.witt_vector_teichmuller_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open bounded_height_framework.V.number_field_p_adic_transfer (height_function_axioms_number_field_p_adic_transfer_2 approximate_element_in_ideal denominator_clearing_for_generating_tuple)
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial combined_conclusion_height_bound_roth_theorem)
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open Fintype (card)

def modular_polynomial_factorization_condition {ι : Type} (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (u : ι) (k : ℕ) (τ : ι → ℝ)
    (γ : ℝ) : Prop := ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : tree_truncation_data p ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), good_point_with_nonzero_eval S D x₀ →
  ∃ P R : witt_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 ι, P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ γ ∧ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x₀ P ≠ 0 ∧ ∀ x : tree_truncation_data p ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), good_point_with_nonzero_eval S D x →
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x P = (x u).coeff 0 ^ p * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x R

variable (G : ℕ → ℕ)

def norm_bound_single_variable : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : decomposition_data_ball_containment_transcendence ι) (u : ι) (g : ℕ), 𝒟.conditions g →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ (J γ : ℝ) (x : ι → 𝓞 F) (τ : ι → ℝ),
    G g * discr_log_bound_height_bound_monomial_system F ≤ J → common_zeros_of_set (Set.range 𝒟.rel) x → aeval x 𝒟.E ≠ 0 → (∀ l, log_house (x l) ≤ τ l * J ∧ τ l ≤ g) → 0 ≤ γ →
    modular_polynomial_factorization_condition (Set.range 𝒟.rel) 𝒟.E u g τ γ → negation_vector (Algebra.norm ℤ (x u)) < (finrank ℚ F * γ + 1 / g) * J

def norm_bound_merged_variables : Prop := ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (S : Set (MvPolynomial (ι ⊕ ι') ℤ))
  (u : ι) (g : ℕ), card ι + card ι' ≤ g → set_has_degree_bound g S →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ (J γ : ℝ) (x : ι → 𝓞 F) (t : ι' → F) (τ : ι → ℝ),
    G g * discr_log_bound_height_bound_monomial_system F ≤ J → common_zeros_of_set S (Sum.elim (fun l => (x l : F)) t) → (∀ l, log_house (x l) ≤ τ l * J ∧ τ l ≤ g) → 0 ≤ γ →
    p_adic_dependent_variable_condition (Ideal.span S) u g τ γ → negation_vector (Algebra.norm ℤ (x u)) < (finrank ℚ F * γ + 1 / g) * J

def height_bound_auxiliary : Prop :=
  ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι)
    (g : ℕ), card ι + card ζ + card φ ≤ g → set_has_degree_bound g S → p_adic_independence_condition_linear_recurrence_and_polynomial_bounds (Ideal.span S) z β g →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), G g * discr_log_bound_height_bound_monomial_system F ≤ J → common_zeros_of_set S t →
        (∀ f i, ht (t (z f i)) ≤ g * J) → (∀ f, t (β f) ≠ 0 ∧ ht (t (β f)) ≤ g * J) →
        (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, G g * Real.log (v (t (z (a v) i))) ≤ J) →
        g * logarithmic_height_sum_diophantine_approximation_framework_2 (fun f => t (β f)) a b < J

def diagonal_step : Prop := height_function_axioms_number_field_p_adic_transfer_2 → combined_conclusion_height_bound_roth_theorem → coeff_truncation_and_eval_property → ∀ G G', Lift G G' → nullstellensatz_witt G →
  specialization_height_bound_teichmuller_lift_construction G → diagonal_lift_relation_property G → conditional_aeval_evaluation G → product_nullstellensatz_bound G → norm_bound_single_variable G'
def integral_step : Prop := height_function_axioms_number_field_p_adic_transfer_2 → ∀ G G', Lift G G' → hilbert_irreducibility_data G → dual_differential_bound G →
  norm_bound_single_variable G → norm_bound_merged_variables G'
def point_step : Prop := height_function_axioms_number_field_p_adic_transfer_2 → combined_conclusion_height_bound_roth_theorem → ∀ G G', Lift G G' → denominator_clearing_teichmuller_lift_construction G → norm_bound_merged_variables G →
  height_bound_auxiliary G'
def final_conclusion_ball_containment_transcendence : Prop := height_function_axioms_number_field_p_adic_transfer_2 → ∀ G, good_function_structure_probabilistic_independence_bounds G → height_bound_auxiliary G → main_height_bound_statement_linear_recurrence_and_polynomial_bounds

structure main_theorem_structure_entropy_axioms_and_sumset_bounds : Prop where
  f_is_additive : growth_hierarchy_axioms_algebraic_independence_bounding
  house : height_function_axioms_number_field_p_adic_transfer_2
  iterated_exp_properties_hold : combined_conclusion_height_bound_roth_theorem
  theorem_b_approximate_element_in_ideal : approximate_element_in_ideal
  denominator : denominator_clearing_for_generating_tuple
  dual : height_bound_implications.Core.basis_existence_property_core_diophantine_approximation
  wide : lift_preserves_nullstellensatz
  specialize : specialization_house_bound
  height_poly_eval : conditional_lift_preserves_properties_d_e
  merge : height_place_bounds
  power : division_with_coefficient_bound
  extract : elimination_step_ball_containment_transcendence
  root : hensel_lift_witt_vector_ball_containment_transcendence
  cond_implication_b : lift_preserves_property_a_ball_containment_transcendence
  determinant : main_implication_chain_two_weighted_degree_support
  cone_normalization : lift_preserves_property_c_ball_containment_transcendence
  transfer : implication_transfer_to_dichotomy
  lower_bound_on_true_count : lift_preserves_property_e_ball_containment_transcendence_3
  step : witt_vector_ideal_bounds
  adjoin_subalgebra : dual_long_implication_to_lift_preserves_base_transfer
  lift_implies_growth_bound : det_and_poly_imp_submodule
  projection : lift_preserves_all_embedding_transfer_ball_containment_transcendence
  components : coeff_truncation_and_eval_property
  simple : simple_zero_ideal_membership
  reduced : degree_bound_ideal_membership
  power_series_ratio : lift_preserves_relation_property_ball_containment_transcendence_3
  retraction : implies_coeff_truncation_to_witness
  one : implies_coeff_truncation_to_approximation
  zero : fourth_implication
  normal : cond_a_implies_b_f
  kill : nullity_monotonicity
  algebra : lift_implies_target_property_ball_containment_transcendence_3
  diagonal : diagonal_step
  integral : integral_step
  point : point_step

theorem iterate_lift_composition (f_is_additive : growth_hierarchy_axioms_algebraic_independence_bounding) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (i j : ℕ) :
    level_relation 1 (iterated_99_composition^[i] G) (iterated_99_composition^[1 + j + i] G) ∧ Lift (iterated_99_composition^[i] G) (iterated_99_composition^[1 + j + i] G) := by
  have good : ∀ i, good_function_structure_probabilistic_independence_bounds (iterated_99_composition^[i] G) := fun i => by
    induction i with
    | zero => exact hG
    | succ i ih => rw [Function.iterate_succ_apply']; exact (f_is_additive _ ih).2.2.1
  have h : level_relation 1 (iterated_99_composition^[i] G) (iterated_99_composition^[1 + j + i] G) := by
    rw [Function.iterate_add_apply]
    exact (f_is_additive _ (good i)).2.2.2.2.2.2.2.2.2.1 1 j
  exact ⟨h, ((f_is_additive _ (good i)).2.2.2.2.2.2.2.2.2.2 0 _ h).1⟩

theorem height_bound_at_seven_iterations (s : main_theorem_structure_entropy_axioms_and_sumset_bounds) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (bound_with_fin_indices : uniform_bound_existence_height_and_lattice_definitions G) :
    height_bound_auxiliary (iterated_99_composition^[7] G) := by
  have L := fun i j => (iterate_lift_composition s.f_is_additive hG i j).2
  have J := fun i j => (iterate_lift_composition s.f_is_additive hG i j).1
  have det := s.determinant s.power _ _ (L 0 0)
  have alg_closed_filtration_parametrization := s.cone_normalization _ _ (L 0 0)
  have lower_bound_on_true_count := s.lower_bound_on_true_count _ _ (L 0 0)
  have eval_exponential_tensor := fun j => s.power_series_ratio _ _ (L 0 j)
  have form := s.normal s.components s.root s.simple s.reduced _ _ (L 2 0) (eval_exponential_tensor 1)
    (s.one s.components _ _ (L 1 0) (eval_exponential_tensor 0)) (s.zero s.components s.power _ _ (L 1 0) (eval_exponential_tensor 0))
  have kill := s.kill s.components (s.retraction s.components) _ _ (L 3 0) (eval_exponential_tensor 2) form
  have diag := s.diagonal s.house s.iterated_exp_properties_hold s.components _ _ (L 4 0) (s.wide _ _ (L 0 3) bound_with_fin_indices)
    (s.specialize _ _ (L 0 3)) (eval_exponential_tensor 3) kill (s.algebra s.iterated_exp_properties_hold s.components _ _ (L 0 3))
  have adjoin_subalgebra := s.adjoin_subalgebra s.extract _ _ (J 2 2) (s.transfer _ _ (L 1 0) det alg_closed_filtration_parametrization) (s.step _ _ (L 1 0) det alg_closed_filtration_parametrization lower_bound_on_true_count)
  have proj := s.projection _ _ (J 2 2)
    (s.lift_implies_growth_bound s.root _ _ (L 1 0) (s.cond_implication_b s.power _ _ (L 0 0)) det alg_closed_filtration_parametrization lower_bound_on_true_count)
  exact s.point s.house s.iterated_exp_properties_hold _ _ (L 6 0)
    (s.merge s.theorem_b_approximate_element_in_ideal s.denominator _ _ (L 1 4) (s.height_poly_eval s.dual _ _ (L 0 0)).1)
    (s.integral s.house _ _ (L 5 0) proj adjoin_subalgebra diag)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
