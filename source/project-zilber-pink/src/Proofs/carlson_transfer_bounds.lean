import Proofs.bounded_cocycle_span
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def carlson_prop : Prop := ∀ (F : ℂ → ℂ) (c : ℂ) (R M : ℝ), 0 < R → DifferentiableOn ℂ F (ball c R) →
  (∀ t ∈ closedBall c (R / 2), ‖F t‖ ≤ M) →
  (∀ m, (∀ t ∈ closedBall c (R / 18), ‖F t‖ ≤ m) → ∀ t ∈ closedBall c (R / 6), ‖F t‖ ^ 2 ≤ m * M) ∧
  ∀ Z : Finset ℂ, (∀ z ∈ Z, z ∈ closedBall c (R / 18) ∧ F z = 0) →
    ∀ t ∈ closedBall c (R / 18), ‖F t‖ ≤ M * (1 / 4) ^ Z.card
def transfer_carlson_bound : Prop := ∀ (g k n : ℕ) (a b : bounded_by_iterated g) (f : upper_triangle_function g → ℂ) (M : ℝ) (Z : Finset ℂ), a.integral_at_top → Differentiable ℂ f →
  relation_path_of_length weight_split_data k a b → (∀ w ∈ transcendence_flatness_framework g, Eqv (3 * 2 ^ k) (sym (a.β a.c)) (sym w) → ‖f w‖ ≤ M) →
  (∀ z ∈ Z, z ∈ closedBall a.c (a.R / 18) ∧ f (a.β z) = 0) → n * 2 ^ k ≤ Z.card →
    ∀ t ∈ closedBall b.c (b.R / 18), ‖f (b.β t)‖ ≤ M * (1 / 4) ^ n ∧ Eqv (3 * 2 ^ k) (sym (a.β a.c)) (sym (b.β t))
def main_hypothesis_set_1 : Prop := equiv_ratio_beta → group_action_bounds → arc_relation_property → carlson_prop → transfer_carlson_bound
def cubic_annihilator {A : Type} [Ring A] [Algebra ℂ A] (a : A) : A := a * (a - (2 * I) • 1) * (a - (4 * I) • 1)
def annihilator_ratio_prop : Prop := ∃ r₀ r₁ : ℂ, ∀ (A : Type) [Ring A] [Algebra ℂ A] (a b : A), b * (b ^ 2 + 4) * (b ^ 2 + 16) = 0 →
  b * (a - b) - (a - b) * b = (2 * I) • (a - b) → cubic_annihilator a = cubic_annihilator a * (r₀ • 1 + r₁ • b) * cubic_annihilator b
def smooth_function_bound_prop : Prop := ∀ g, ∃ c : ℕ, ∀ y : indexed_function g ℝ, ∃ F : upper_triangle_function g → indexed_function g ℂ, (∀ p q, Differentiable ℂ fun w => F w p q) ∧
  ∀ w ∈ transcendence_flatness_framework g, (diophantine_approx_class (upper_to_real_block w) (upper_to_real_block w) y = 0 → F w = 0) ∧ ∀ B μ : ℝ, 2 ≤ B → shift_le_out B (upper_to_real_block w) →
    (shift_le_out μ y → shift_le_out (B ^ c * μ) (F w)) ∧ (shift_le_out μ (F w) → shift_le_out (B ^ c * μ) ((diophantine_approx_class (upper_to_real_block w) (upper_to_real_block w) ^ 2) y))
def main_hypothesis_set_2 : Prop := inverse_sq_list → group_action_bounds → ring_homomorphism_properties → annihilator_ratio_prop → smooth_function_bound_prop
def diophantine_approximation_prop_number_theoretic_transfer : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) 𝒯 A a τ₀ (Y Z : ℝ),
  hypothesis_structure_nonzero_weights c₀ ρ 𝒯 A a τ₀ Y → shift_le_out (Real.exp Y) (cast_to_complex (τ₀ false)) → Y ≤ Z → ∃ (v : indexed_function g ℤ) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ shift_le_out (Real.exp (Z ^ c)) v ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧
      ∃ τ ∈ 𝒯, τ false = sym (a.β t) ∧ ∃ 𝔥 N, unimodular_closure_property 𝔥 (τ false) ∧ projection_structure_step_filtration_projection 𝔥 N v ∧ (N : ℝ) ≤ Z ^ c
def main_hypothesis_set_3 : Prop := gram_matrix_determinant → axiom_dimension_formula → equiv_ratio_beta → group_action_bounds → bounded_communicator_existence → diophantine_approximation_prop_number_theoretic_transfer
def vanishing_propagation_prop : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) 𝒯 (A : Set G) (B η : ℝ) (v : indexed_function g ℤ),
  compatible_family_truncated_gauge_approximation ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → approx_condition_A (ρ false) A B → shift_le_out B v → ∀ τ ∈ 𝒯, shift_le_out B (cast_to_complex (τ false)) →
  diophantine_approx_class (cast_to_complex (τ false)) (cast_to_complex (τ false)) (int_to_real_matrix v) = 0 → η * B ^ c ≤ 1 → (∀ γ, sub_module_closure_inductive A c γ →
    shift_le_out η ((diophantine_approx_class (cast_to_complex (multiplicative_action_instance (ρ false γ).1 (τ false))) (cast_to_complex (multiplicative_action_instance (ρ false γ).1 (τ false))) ^ 2) (int_to_real_matrix v))) →
  ∀ τ' ∈ 𝒯, diophantine_approx_class (cast_to_complex (τ' false)) (cast_to_complex (τ' false)) (int_to_real_matrix v) = 0
def main_hypothesis_set_4 : Prop := inverse_sq_list → symplectic_action_axiom → bounded_linear_independence_and_determinant → ring_homomorphism_properties → subvariety_rank_equivalence → injective_indexing_and_centralizer_stability → vanishing_propagation_prop
def growth_bound_def : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) 𝒯 A a τ₀ (Y : ℝ),
  hypothesis_structure_nonzero_weights c₀ ρ 𝒯 A a τ₀ Y → shift_le_out (Real.exp Y) (cast_to_complex (τ₀ false)) → ∃ τ ∈ 𝒯, ∃ (𝔥 : Lie g) (N : ℕ), unimodular_closure_property 𝔥 (τ false) ∧
    valuation_divisibility_property_bounded_integer_matrix_constructions (𝔥 : Set (matrix_over g ℚ)) N ∧ (N : ℝ) ≤ Y ^ c ∧ ∀ τ' ∈ 𝒯, compatible_tau_lie 𝔥 (τ' false)
def lie_implies_decomposition : Prop := good_uniformization_hypotheses.s_unit_equation_bound → analytic_coordinate_subalgebra → axiom_dimension_formula → group_action_bounds → arc_relation_property → bounded_communicator_existence → transfer_carlson_bound → smooth_function_bound_prop → diophantine_approximation_prop_number_theoretic_transfer → vanishing_propagation_prop → growth_bound_def
def map_submodule_by_linear (α : Bool → multiplicative_submultiplicative g) (τ : Bool → triplet_structure g) : Bool → triplet_structure g := fun j => multiplicative_action_instance (α j).1 (τ j)
def inductive_step_and_transfer_properties : Prop := ∀ g, (∀ c₀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) 𝒯 A a τ₀ (Y : ℝ) (α : Bool → multiplicative_submultiplicative g),
    hypothesis_structure_nonzero_weights c₀ ρ 𝒯 A a τ₀ Y → hypothesis_structure_nonzero_weights c₀ (fun j => conjugated_representation (α j) (ρ j)) (map_submodule_by_linear α '' 𝒯) A (a.map (extend_action (α false))) (map_submodule_by_linear α τ₀) (Y + 1)) ∧
  ∀ (α : multiplicative_submultiplicative g), ∀ τ ∈ symm_implies g, (∀ Y, choice_admissibility (multiplicative_action_instance α.1 τ) Y → choice_admissibility τ Y) ∧
    ∀ 𝔥, unimodular_closure_property 𝔥 τ → ∃ witness_lie, compatible_data (omega_is_good α.1) 𝔥 witness_lie ∧ unimodular_closure_property witness_lie (multiplicative_action_instance α.1 τ)
def hypothesis_chain_for_inductive_step : Prop := good_uniformization_hypotheses.s_unit_equation_bound → good_uniformization_hypotheses.strip_domain_existence → symplectic_action_axiom → axiom_equivariance → additive_combinatorics_sieve → group_action_bounds → arc_relation_property → ring_homomorphism_properties → inductive_step_and_transfer_properties
def diophantine_approximation_case : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) 𝒯 A a τ₀ (Y : ℝ) (α κ : multiplicative_submultiplicative g) b 𝔥 N v
  (K : ℕ), hypothesis_structure_nonzero_weights c₀ ρ 𝒯 A a τ₀ Y → shift_le_out (Real.exp Y) (cast_to_complex (multiplicative_action_instance α.1 (τ₀ false))) → ∀ s ∈ 𝒯, unimodular_closure_property 𝔥 (s false) →
  projection_structure_step_filtration_projection 𝔥 N v → (N : ℝ) ≤ Real.exp Y → b ∈ symm_implies g → (fun j => cond j (multiplicative_action_instance κ.1 b) b) ∈ closure 𝒯 →
  Eqv (Real.exp Y) (τ₀ false) b → Eqv (Real.exp Y) (τ₀ true) (multiplicative_action_instance κ.1 b) → s true ≠ multiplicative_action_instance κ.1 (s false) →
  choice_admissibility (s false) (Y ^ c) ∨ ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class →
    ∀ v' : indexed_function g ℤ, fraction_ring_embedding K c fun γ =>
      p_adic_valuation_bound_spectral_decomposition_core l (kronecker_conjugation_matrix (ρ true γ * κ * (ρ false γ)⁻¹) * v - v' * kronecker_conjugation_matrix (ρ true γ * κ * (ρ false γ)⁻¹))
def hypothesis_chain_for_diophantine_case : Prop := symplectic_action_axiom → axiom_dimension_formula → group_action_bounds → ring_homomorphism_properties → subvariety_rank_equivalence → bounded_communicator_existence → gl_n_over_l → injective_indexing_and_centralizer_stability → bad_reduction_condition → uniqueness_claim → growth_bound_def → inductive_step_and_transfer_properties → diophantine_approximation_case
def unipotent_element_case : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) 𝒯 A a τ₀ (Y : ℝ) (α : multiplicative_submultiplicative g) (T : G) 𝔥 N v
  (K : ℕ), hypothesis_structure_nonzero_weights c₀ ρ 𝒯 A a τ₀ Y → shift_le_out (Real.exp Y) (cast_to_complex (multiplicative_action_instance α.1 (τ₀ false))) → ∀ s ∈ 𝒯, unimodular_closure_property 𝔥 (s false) →
  projection_structure_step_filtration_projection 𝔥 N v → (N : ℝ) ≤ Real.exp Y → Eqv (Real.exp Y) (τ₀ false) (multiplicative_action_instance (ρ false T).1 (τ₀ false)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → anti_commutes_with_J ((ρ false T).1 - 1) →
  choice_admissibility (s false) (Y ^ c) ∨ ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class →
    fraction_ring_embedding K c fun γ => p_adic_valuation_bound_spectral_decomposition_core l (commutator_kronecker ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * commutator_kronecker ((ρ false (γ * T * γ⁻¹)).1 - 1))
def hypothesis_chain_for_unipotent_case_number_theoretic_transfer : Prop := symplectic_action_axiom → axiom_dimension_formula → group_action_bounds → ring_homomorphism_properties → subvariety_rank_equivalence → bounded_communicator_existence → gl_n_over_l → galois_root_adjoin → uniqueness_claim → growth_bound_def → inductive_step_and_transfer_properties → unipotent_element_case
def main_convergence_implication : Prop := good_uniformization_hypotheses.s_unit_equation_bound → pairing_axiom → main_approximation_theorem_number_theoretic_transfer → diophantine_approximation_case → unipotent_element_case → finite_chart_decomposition

theorem derive_from_many_hypotheses (delta_x_expansion_sum : good_uniformization_hypotheses.galois_sum_bound) (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (h_main_implication : good_uniformization_hypotheses.strip_domain_existence) (nonvanishing_foundation : good_uniformization_hypotheses.nonvanishing_set_connected_symmetric_matrix_foundation) (fiber_nonempty_under_nonvanishing : good_uniformization_hypotheses.galois_module_decomposition) (covering_map_on_nonzero_locus_lemma : good_uniformization_hypotheses.projection_is_covering_map) (analytic_section_extension_lemma : good_uniformization_hypotheses.analytic_lift_along_path)
    (h_flat_case_2 : pairing_axiom) (height_bind_le : main_statement) (construct_submodule_family : additive_combinatorics_sieve) (main_implication_one_holds_number_theoretic_transfer : equiv_ratio_beta) (equiv_preserves_unit_coordinate : group_action_bounds) (ch : arc_relation_property)
    (uniq : analytic_continuation_uniqueness_number_theoretic_transfer_3) (lift : global_from_local_section_number_theoretic_transfer_3) (hl : bounded_at_level) (push : complement_retraction_property) (move : combined_induction_conclusion) (p_adic_norm_bound : extension_existence_property) (root : lift_decomposition_property)
    (main_implication_transfer : main_implication_chain_number_theoretic_transfer_3) (nonvanishing_dense : nonvanishing_set_preconnected_dense) (joining_from_preconds : joining_from_preconditions_number_theoretic_transfer_3) (zeta_eval_triple : full_joining_chain) (slice_by_index : finite_set_linear_traversal) (two : complex_traversal_chain) (submatrix_2 : group_generation_from_axioms) (fiber_chain_relation_proof : covering_from_preconditions_number_theoretic_transfer)
    (short : main_bounded_extension_chain) (analytic_equiv_property_implication : main_implication_3_number_theoretic_transfer) (teichm_ller_lift : jet_uniqueness_up_to_twist) (affine_transform : analytic_periodic_implication) (combined_theorem_implication_instance : combined_theorem_implication) (commutator_x : covering_space_implication) (Z_satisfies_relation : local_equivalence_implication)
    (sep : uniqueness_via_bilinear_form) (res : lift_property_through_extension) (nonvanishing_near_integer_point : nonvanishing_near_point_number_theoretic_transfer) (ind : interpolation_property) (bp : fiber_structure_implication_number_theoretic_transfer_2) (main_theorem_conjunction_fifteen_hypotheses : conjunction_of_fifteen_hypotheses) : main_approximation_theorem_number_theoretic_transfer :=
  have _ := delta_x_expansion_sum
  have monomial_to_poly := move hl push
  main_theorem_conjunction_fifteen_hypotheses delta_eq_difference h_main_implication fiber_nonempty_under_nonvanishing construct_submodule_family (zeta_eval_triple h_main_implication covering_map_on_nonzero_locus_lemma (main_implication_transfer nonvanishing_foundation p_adic_norm_bound root monomial_to_poly) nonvanishing_dense (joining_from_preconds hl p_adic_norm_bound))
    (short delta_eq_difference covering_map_on_nonzero_locus_lemma construct_submodule_family monomial_to_poly (two construct_submodule_family slice_by_index) (submatrix_2 construct_submodule_family) (fiber_chain_relation_proof delta_eq_difference h_main_implication uniq (lift analytic_section_extension_lemma))) equiv_preserves_unit_coordinate ch
    (combined_theorem_implication_instance delta_eq_difference h_main_implication equiv_preserves_unit_coordinate (analytic_equiv_property_implication main_implication_one_holds_number_theoretic_transfer equiv_preserves_unit_coordinate) teichm_ller_lift (affine_transform main_implication_one_holds_number_theoretic_transfer equiv_preserves_unit_coordinate)) (commutator_x delta_eq_difference h_main_implication analytic_section_extension_lemma uniq) (Z_satisfies_relation delta_eq_difference h_main_implication main_implication_one_holds_number_theoretic_transfer equiv_preserves_unit_coordinate) ind
    (bp p_adic_norm_bound sep res nonvanishing_near_integer_point) h_flat_case_2 height_bind_le

theorem derive_from_all_hypotheses (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (m_divisible_by_three : pade_approximation_main) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (le_H_plus_one_times_pi : gram_matrix_determinant) (galois_gl_finite_fiber_3 : galois_gl_finite_fiber) (field_descent_valuation_3 : field_descent_valuation) (lie_algebra_decomp : axiom_dimension_formula) (action_preserves_subspace_and_rank : axiom_equivariance) (witt_ideal : lie_ideal_nerette_bound)
    (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (h_main_implication : good_uniformization_hypotheses.strip_domain_existence) (h_flat_case_2 : pairing_axiom) (main_theorem_conjunction_fifteen_hypotheses : main_approximation_theorem_number_theoretic_transfer) (construct_submodule_family : additive_combinatorics_sieve) (main_implication_one_holds_number_theoretic_transfer : equiv_ratio_beta) (equiv_preserves_unit_coordinate : group_action_bounds) (ch : arc_relation_property)
    (one_point_determinant_nonzero : nonvanishing_eval_bound) (divisor_x_is_variable : existence_of_approximating_projection) (pos : main_implication_group) (gram : bounded_linear_independence_and_determinant) (gp : ext_implies_lie_algebra_height_and_submodule_3) (t1 : ring_homomorphism_properties) (scaled_sum_in_span : ring_homomorphism_properties_imply_lattice_extension) (gamma_component_divisibility : adjugate_trace_bound)
    (t2 : main_implication_positive_definite_number_theoretic_transfer) (sum_bounded_by_next_growth : bounded_communicator_implication_number_theoretic_transfer) (group_property_a_holds : linear_independent_divisibility_implication) (group_property_b_holds : injective_indexing_implication) (r1 : bounded_communicator_or_core_implication) (r2 : orthogonal_complement_implies_valuation_condition) (en : conditional_core_propagation) (complex_analytic_bound : carlson_prop)
    (prop : main_hypothesis_set_1) (ops : annihilator_ratio_prop) (paired_weight_bracket_h_e_op_o : main_hypothesis_set_2) (main_hypothesis_set_3_holds : main_hypothesis_set_3) (main_hypothesis_set_four_conjunction : main_hypothesis_set_4) (combined_gauge_map : lie_implies_decomposition) (existence_of_transition_matrix : hypothesis_chain_for_inductive_step)
    (trivial_intertwining_iff_identity : hypothesis_chain_for_diophantine_case) (main_valuation_existence : hypothesis_chain_for_unipotent_case_number_theoretic_transfer) (to_transfer_data : main_convergence_implication) : finite_chart_decomposition :=
  have s := scaled_sum_in_span t1
  have h_t_prop_2 := t2 l1 t1
  have h_bound_92 := sum_bounded_by_next_growth l1 m_divisible_by_three choice_cp_log_q_bound le_H_plus_one_times_pi t1 h_t_prop_2
  have cg := group_property_a_holds gamma_component_divisibility h_t_prop_2 h_bound_92
  have A_factorial_bound := group_property_b_holds l1 choice_q_H_pi_bound t1
  have w_ij_in_sphere_radius_two := gp (pos one_point_determinant_nonzero divisor_x_is_variable) gram
  have e := en l1 choice_q_H_pi_bound m_divisible_by_three choice_cp_log_q_bound le_H_plus_one_times_pi galois_gl_finite_fiber_3 field_descent_valuation_3 lie_algebra_decomp action_preserves_subspace_and_rank witt_ideal
  have n := combined_gauge_map delta_eq_difference choice_cp_log_q_bound lie_algebra_decomp equiv_preserves_unit_coordinate ch h_bound_92 (prop main_implication_one_holds_number_theoretic_transfer equiv_preserves_unit_coordinate ch complex_analytic_bound) (paired_weight_bracket_h_e_op_o l1 equiv_preserves_unit_coordinate t1 ops) (main_hypothesis_set_3_holds le_H_plus_one_times_pi lie_algebra_decomp main_implication_one_holds_number_theoretic_transfer equiv_preserves_unit_coordinate h_bound_92)
    (main_hypothesis_set_four_conjunction l1 choice_q_H_pi_bound gram t1 s A_factorial_bound)
  have m := existence_of_transition_matrix delta_eq_difference h_main_implication choice_q_H_pi_bound action_preserves_subspace_and_rank construct_submodule_family equiv_preserves_unit_coordinate ch t1
  to_transfer_data delta_eq_difference h_flat_case_2 main_theorem_conjunction_fifteen_hypotheses (trivial_intertwining_iff_identity choice_q_H_pi_bound lie_algebra_decomp equiv_preserves_unit_coordinate t1 s h_bound_92 w_ij_in_sphere_radius_two A_factorial_bound (r1 l1 t1 s h_bound_92 cg A_factorial_bound) e n m)
    (main_valuation_existence choice_q_H_pi_bound lie_algebra_decomp equiv_preserves_unit_coordinate t1 s h_bound_92 w_ij_in_sphere_radius_two (r2 l1 t1 s h_bound_92 cg) e n m)
end matrix_quadratic_form_bounds.number_theoretic_transfer
