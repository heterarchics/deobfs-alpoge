import Proofs.param_degree_bound_statement
import Proofs.diophantine_witt_vector
import Proofs.parametrization_transfer

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds height_bound_monomial_system
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

variable [size_bound_class]

def over_base_case_monomial : Prop := monotone_in_data → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) →
    ∀ (i : Fin s) (B : spanning_communicator_condition (fun _ : κ => n)) (A : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) (derivative_extension_analytic : ℝ),
      3 * base_scale_factor k s * N < degree_2 p 1 B → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 derivative_extension_analytic → k * degree_2 p 1 B + derivative_extension_analytic < N →
      element_in_term_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl) (atom_collection κ n i ⊓ scaled_zeta_value κ n)
        (pair_shift (κ := κ) (φ := Unit) (s := s) p n
          (ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : κ => n) (wit_vector_polynomial_eval p n ρ) (monomial B 1)) * A)

def over_atom_case : Prop := monotone_in_data → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) (derivative_extension_analytic : ℝ),
      0 ≤ gg → (gg + 3 * base_scale_factor k s) * N < E → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 derivative_extension_analytic → k * (E : ℝ) + derivative_extension_analytic < N →
      element_in_term_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl)
        (atom_collection κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + base_scale_factor k s)))
        (pair_shift (κ := κ) (φ := Unit) (s := s) p n (conjugate_tau p _ _ (X (pl i))) ^ E * A)

def over_inductive_step : Prop := monotone_in_data → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (C : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => n)) (A : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) (complex_invariance derivative_extension_analytic : ℝ),
      0 < (i : ℕ) → C ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 complex_invariance → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 derivative_extension_analytic → complex_invariance + derivative_extension_analytic < N →
      ∃ S : Finset (spanning_communicator_condition (fun _ : ι => n)), (∀ J ∈ S, degree_2 p 1 J ≤ 2 * base_scale_factor k s * N ∧
          rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.positive_valuation_set p) J C) *
            ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => n) (poly_difference_map (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) ∈
              weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 complex_invariance ∧
          ∀ i' : Fin s, i' < i → rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.positive_valuation_set p) J C) *
            ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => n) (poly_difference_map (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) ∈
              weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (coefficients_small_mod_p (prefix_filter_set κ i')) (2 * base_scale_factor k s * N)) ∧
        element_in_term_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl) (atom_collection κ n i) (pair_shift (κ := κ) (φ := Unit) (s := s) p n C * A -
          ∑ J ∈ S, rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.positive_valuation_set p) J C) *
            ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => n) (poly_difference_map (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) * A)


def over_product_case : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → good_state_structure ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : index_data_structure ι Unit s k) (N : ℝ),
    valid_assignment_conditions x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    size_bound_class.sz k < p → (size_bound_class.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    ∀ (i : Fin s) (P : Fin (floor_scaled_decay k s (i + 1) N) → main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => n)),
      (∀ a, P a ∈ submodule_intersection_condition p n k (wit_vector_polynomial_eval p n ρ) τ γ (fun j (_ : Unit) => conjugate_tau p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s), R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (coefficients_small_mod_p (prefix_filter_set κ i)) (linear_weighted_base k s (i + 1) * N) →
        R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (accumulated_bound k s (i + 1) * N) →
        element_in_term_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl) (rule_kernel_hilbert_nullstellensatz_core κ n x i)
          ((∏ a, pair_shift (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)

def mapped_submodule_properties : Prop := monotone_in_data → product_in_ideal_class_ideal_membership_bounds → degree_membership_lemma → over_base_case_monomial → over_atom_case → over_inductive_step → over_product_case

def over_main_bound_statement : Prop := dual_annihilator_axioms → monotone_in_data → parameterized_paulson_type size_bound_class.scaled_product_sum → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → good_state_structure ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι)
    (x : index_data_structure ι Unit s k) (N : ℝ) (dp : lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k) → structure_equiv_lift ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    size_bound_class.sz k < p → (size_bound_class.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → transcendence_structure_bounded_growth_height_transcendence x dq →
    E.length_bound_condition (main_structure_instance_transcendence_size_parameter ι κ Unit n s k x) (normalized_eval_ratio p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl)) dp (1 / (size_bound_class.sz k : ℝ)) →
    ∀ i : Fin s, normalized_eval_ratio p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl) (is_killing_subalgebra κ n i) (rule_kernel_hilbert_nullstellensatz_core κ n x i) ≤ growth_factor_expr k s i / size_bound_class.sz k

def evaluation_tower_height : Prop := dual_annihilator_axioms → rank_ratio_bound → monotone_in_data → parameterized_paulson_type size_bound_class.scaled_product_sum → over_product_case → over_main_bound_statement → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → good_state_structure ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : index_data_structure ι Unit s k) (N : ℝ)
    (dp : lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k) → structure_equiv_lift ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    size_bound_class.sz k < p → (size_bound_class.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → transcendence_structure_bounded_growth_height_transcendence x dq →
    E.length_bound_condition (main_structure_instance_transcendence_size_parameter ι κ Unit n s k x) (normalized_eval_ratio p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl)) dp (1 / (size_bound_class.sz k : ℝ)) →
    valid_assignment_conditions x (fun j _ => g j) τ γ → Witt_vector_vanishing_condition p n s k z ρ pl g τ γ

def over_statement : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (x : index_data_structure ι Unit s k),
  rules_have_short_pl (main_structure_instance_transcendence_size_parameter ι κ Unit n s k x)

def height_integer_embedding : Prop := evaluation_log_bound → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → good_state_structure ι κ Unit n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : index_data_structure ι Unit s k),
    (((Q + 1) * size_bound_class.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ local_height_weight (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * size_bound_class.sz k : ℕ) : ℝ) * (log_house (y l) - e l * Real.log q) ≤ J) →
    (∀ i, bounded_polynomial_condition_algebraic_number_theory_minkowski_2 k ((Q + 1) * size_bound_class.sz k) J (ρ i)) → (∀ j < s, y (pl j) = w j) → valid_assignment_conditions x (fun j _ => g j) τ γ →
    admissible_data_algebraic_number_theory_minkowski (main_structure_instance_transcendence_size_parameter ι κ Unit n s k x) Q J q M (truncated_oval_component (s := s) (k := k) n y ρ pl)
      (truncated_exponent_component (s := s) (k := k) n e pl)

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
