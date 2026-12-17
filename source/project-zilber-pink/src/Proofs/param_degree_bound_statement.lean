import Proofs.multivariate_witt_bounds
import Proofs.parameterized_paulson_type

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField hilbert_nullstellensatz_core
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

def over_main_bound_statement : Prop := dual_annihilator_axioms → monotone_in_data → paulson_type_abbreviation → parameter_growth_conditions → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι)
    (x : index_data_structure ι Unit s k) (N : ℝ) (dp : lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k) → structure_equiv_lift ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    tower_height k < p → (tower_height k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → transcendence_structure_bounded_growth_height_transcendence x dq →
    E.length_bound_condition (main_structure_instance_transcendence_size_parameter ι κ Unit n s k x) (normalized_eval_ratio p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl)) dp (1 / (tower_height k : ℝ)) →
    ∀ i : Fin s, normalized_eval_ratio p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl) (is_killing_subalgebra κ n i) (rule_kernel_hilbert_nullstellensatz_core κ n x i) ≤ growth_factor_expr k s i / tower_height k

def evaluation_tower_height : Prop := dual_annihilator_axioms → rank_ratio_bound → monotone_in_data → paulson_type_abbreviation → over_product_case → over_main_bound_statement → parameter_growth_conditions → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : index_data_structure ι Unit s k) (N : ℝ)
    (dp : lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k) → structure_equiv_lift ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    tower_height k < p → (tower_height k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → transcendence_structure_bounded_growth_height_transcendence x dq →
    E.length_bound_condition (main_structure_instance_transcendence_size_parameter ι κ Unit n s k x) (normalized_eval_ratio p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl)) dp (1 / (tower_height k : ℝ)) →
    valid_assignment_conditions x (fun j _ => g j) τ γ → Witt_vector_vanishing_condition p n s k z ρ pl g τ γ

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
