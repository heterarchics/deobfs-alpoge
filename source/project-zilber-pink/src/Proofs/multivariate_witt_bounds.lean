import Proofs.dual_annihilator_rank
import Proofs.hilbert_nullstellensatz_core

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField hilbert_nullstellensatz_core
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

def over_product_case : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : index_data_structure ι Unit s k) (N : ℝ),
    valid_assignment_conditions x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    tower_height k < p → (tower_height k : ℝ) ≤ N → N ^ 3 ≤ p →
    ∀ (i : Fin s) (P : Fin (floor_scaled_decay k s (i + 1) N) → main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => n)),
      (∀ a, P a ∈ submodule_intersection_condition p n k (wit_vector_polynomial_eval p n ρ) τ γ (fun j (_ : Unit) => conjugate_tau p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s), R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (coefficients_small_mod_p (prefix_filter_set κ i)) (linear_weighted_base k s (i + 1) * N) →
        R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (accumulated_bound k s (i + 1) * N) →
        element_in_term_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl) (rule_kernel_hilbert_nullstellensatz_core κ n x i)
          ((∏ a, pair_shift (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)

def over_base_case_monomial : Prop := monotone_in_data → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) → tower_height k < p → (tower_height k : ℝ) ≤ N →
    ∀ (i : Fin s) (B : spanning_communicator_condition (fun _ : κ => n)) (A : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) (derivative_extension_analytic : ℝ),
      3 * base_scale_factor k s * N < degree_2 p 1 B → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 derivative_extension_analytic → k * degree_2 p 1 B + derivative_extension_analytic < N →
      element_in_term_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl) (atom_collection κ n i ⊓ scaled_zeta_value κ n)
        (pair_shift (κ := κ) (φ := Unit) (s := s) p n
          (ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : κ => n) (wit_vector_polynomial_eval p n ρ) (monomial B 1)) * A)

def over_atom_case : Prop := monotone_in_data → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι) (N : ℝ),
    tower_height k < p → (tower_height k : ℝ) ≤ N →
    ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) (derivative_extension_analytic : ℝ),
      0 ≤ gg → (gg + 3 * base_scale_factor k s) * N < E → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 derivative_extension_analytic → k * (E : ℝ) + derivative_extension_analytic < N →
      element_in_term_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl)
        (atom_collection κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + base_scale_factor k s)))
        (pair_shift (κ := κ) (φ := Unit) (s := s) p n (conjugate_tau p _ _ (X (pl i))) ^ E * A)

def over_inductive_step : Prop := monotone_in_data → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι) (N : ℝ),
    tower_height k < p → (tower_height k : ℝ) ≤ N →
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

def degree_membership_lemma : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι), 0 < n → 1 ≤ k → (∀ c, (ρ c).totalDegree ≤ k) →
  (∀ j, j < s → pair_shift (κ := κ) (φ := Unit) (s := s) p n (conjugate_tau p _ _ (X (pl j))) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.positive_valuation_set p) 1 k) ∧
  ∀ B : spanning_communicator_condition (fun _ : κ => n), pair_shift (κ := κ) (φ := Unit) (s := s) p n
      (ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : κ => n) (wit_vector_polynomial_eval p n ρ) (monomial B 1)) ∈
    weight_le_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.positive_valuation_set p) 1 (k * degree_2 p 1 B)

def mapped_submodule_properties : Prop := monotone_in_data → parameter_growth_conditions → product_in_ideal_class_ideal_membership_bounds → degree_membership_lemma → over_base_case_monomial → over_atom_case → over_inductive_step → over_product_case

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
