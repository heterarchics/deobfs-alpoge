import Proofs.param_degree_bound_statement
import Proofs.diophantine_witt_vector
import Proofs.parametrization_transfer

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds height_bound_monomial_system
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

variable [has_nat_size]

def over_base_case_monomial : Prop := monotone_in_data → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) →
    ∀ (i : Fin s) (B : grid_index_type (fun _ : κ => n)) (A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) (derivative_extension_analytic : ℝ),
      3 * base_scale_factor k s * N < degree_2 p 1 B → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 derivative_extension_analytic → k * degree_2 p 1 B + derivative_extension_analytic < N →
      element_in_term_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl) (atom_collection κ n i ⊓ base_atom_hilbert_nullstellensatz_core κ n)
        (pair_shift (κ := κ) (φ := Unit) (s := s) p n
          (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) (wit_vector_polynomial_eval p n ρ) (monomial B 1)) * A)

def over_atom_case : Prop := monotone_in_data → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) (derivative_extension_analytic : ℝ),
      0 ≤ gg → (gg + 3 * base_scale_factor k s) * N < E → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 derivative_extension_analytic → k * (E : ℝ) + derivative_extension_analytic < N →
      element_in_term_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl)
        (atom_collection κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + base_scale_factor k s)))
        (pair_shift (κ := κ) (φ := Unit) (s := s) p n (map_stab p _ _ (X (pl i))) ^ E * A)

def over_inductive_step : Prop := monotone_in_data → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (C : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n)) (A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) (complex_invariance derivative_extension_analytic : ℝ),
      0 < (i : ℕ) → C ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 complex_invariance → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 derivative_extension_analytic → complex_invariance + derivative_extension_analytic < N →
      ∃ S : Finset (grid_index_type (fun _ : ι => n)), (∀ J ∈ S, degree_2 p 1 J ≤ 2 * base_scale_factor k s * N ∧
          rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (poly_difference_map (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) ∈
              weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 complex_invariance ∧
          ∀ i' : Fin s, i' < i → rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (poly_difference_map (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) ∈
              weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i')) (2 * base_scale_factor k s * N)) ∧
        element_in_term_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl) (atom_collection κ n i) (pair_shift (κ := κ) (φ := Unit) (s := s) p n C * A -
          ∑ J ∈ S, rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (poly_difference_map (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) * A)


def over_product_case : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → tree_data_validity ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : configuration_type_transcendence_size_parameter_2 ι Unit s k) (N : ℝ),
    valid_assignment_conditions x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    has_nat_size.sz k < p → (has_nat_size.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    ∀ (i : Fin s) (P : Fin (floor_scaled_decay k s (i + 1) N) → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n)),
      (∀ a, P a ∈ submodule_intersection_condition p n k (wit_vector_polynomial_eval p n ρ) τ γ (fun j (_ : Unit) => map_stab p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s), R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i)) (linear_weighted_base k s (i + 1) * N) →
        R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (accumulated_bound k s (i + 1) * N) →
        element_in_term_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl) (rule_kernel_hilbert_nullstellensatz_core κ n x i)
          ((∏ a, pair_shift (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)

def mapped_submodule_properties : Prop := monotone_in_data → product_in_ideal_class_ideal_membership_bounds → degree_membership_lemma → over_base_case_monomial → over_atom_case → over_inductive_step → over_product_case

def over_main_bound_statement : Prop := dual_annihilator_axioms → monotone_in_data → parameterized_paulson_type has_nat_size.clamped_quantized_step → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → tree_data_validity ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι)
    (x : configuration_type_transcendence_size_parameter_2 ι Unit s k) (N : ℝ) (dp : message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    has_nat_size.sz k < p → (has_nat_size.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → exp_dominance_condition x dq →
    E.length_bound_condition (main_structure_instance_transcendence_size_parameter ι κ Unit n s k x) (normalized_eval_ratio p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl)) dp (1 / (has_nat_size.sz k : ℝ)) →
    ∀ i : Fin s, normalized_eval_ratio p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl) (atom_construction_hilbert_nullstellensatz_core_2 κ n i) (rule_kernel_hilbert_nullstellensatz_core κ n x i) ≤ growth_factor_expr k s i / has_nat_size.sz k

def evaluation_tower_height : Prop := dual_annihilator_axioms → rank_ratio_bound → monotone_in_data → parameterized_paulson_type has_nat_size.clamped_quantized_step → over_product_case → over_main_bound_statement → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → tree_data_validity ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : configuration_type_transcendence_size_parameter_2 ι Unit s k) (N : ℝ)
    (dp : message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    has_nat_size.sz k < p → (has_nat_size.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → exp_dominance_condition x dq →
    E.length_bound_condition (main_structure_instance_transcendence_size_parameter ι κ Unit n s k x) (normalized_eval_ratio p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl)) dp (1 / (has_nat_size.sz k : ℝ)) →
    valid_assignment_conditions x (fun j _ => g j) τ γ → Witt_vector_vanishing_condition p n s k z ρ pl g τ γ

def over_statement : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (x : configuration_type_transcendence_size_parameter_2 ι Unit s k),
  rules_have_short_pl (main_structure_instance_transcendence_size_parameter ι κ Unit n s k x)

def height_integer_embedding : Prop := evaluation_log_bound → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → tree_data_validity ι κ Unit n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : configuration_type_transcendence_size_parameter_2 ι Unit s k),
    (((Q + 1) * has_nat_size.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ cone_height (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * has_nat_size.sz k : ℕ) : ℝ) * (log_house (y l) - e l * Real.log q) ≤ J) →
    (∀ i, bounded_polynomial_condition_algebraic_number_theory_minkowski_2 k ((Q + 1) * has_nat_size.sz k) J (ρ i)) → (∀ j < s, y (pl j) = w j) → valid_assignment_conditions x (fun j _ => g j) τ γ →
    diophantine_approximation_data_algebraic_number_theory_minkowski (main_structure_instance_transcendence_size_parameter ι κ Unit n s k x) Q J q M (truncated_oval_component (s := s) (k := k) n y ρ pl)
      (truncated_exponent_component (s := s) (k := k) n e pl)

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
