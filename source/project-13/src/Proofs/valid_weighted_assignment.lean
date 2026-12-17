import Proofs.size_parameter_config
import Proofs.admissible_approximation_framework
import Proofs.filtration_submodule_def

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)
open bounded_height_framework.E

variable [size_parameter_class]

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def valid_assignment_conditions (x : double_coset_submodule_action ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + inverse_twelve_k_sq k / k ≤ normalized_index_value x l ∧ (normalized_index_value x l : ℝ) ≤ τ l + inverse_twelve_k_sq k / k + 3 / size_parameter_class.sz k) ∧
  (∀ i : Fin s, γ i + 2 * inverse_twelve_k_sq k ≤ normalized_coordinate_transcendence_size_parameter x i)

open Classical in
def exp_dominance_condition (x : double_coset_submodule_action ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, affine_bound_expr k s (i + 1) (normalized_coordinate_transcendence_size_parameter x i) + geometric_decay_term_power_sum_bounds k s (i + 1) * inverse_twelve_k_sq k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * nonneg_gap k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * nonneg_gap k s (i + 1) (x.2.2.1 i f) ≤ geometric_decay_term_power_sum_bounds k s (i + 1) * (k : ℝ) ^ 2 / 3)
end

def sz_bound_and_solution_property_ideal_membership_bounds : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → good_state_structure ι κ φ n s k →
  k < size_parameter_class.sz k ∧ ∀ x : double_coset_submodule_action ι φ s k, (main_structure_instance_transcendence_size_parameter ι κ φ n s k x).problem_valid

def existence_of_valid_assignment : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k →
    Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (p_adic_solution_uniqueness_implies_norm_bound : ℕ → φ → ℝ),
      (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ p_adic_solution_uniqueness_implies_norm_bound j f ∧ p_adic_solution_uniqueness_implies_norm_bound j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f,
        g j f * p_adic_solution_uniqueness_implies_norm_bound j f) →
    ∃ x : double_coset_submodule_action ι φ s k, valid_assignment_conditions x g τ γ ∧ exp_dominance_condition x (fun i f => p_adic_solution_uniqueness_implies_norm_bound i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (size_parameter_class.sz k : ℝ) ≤ p_adic_solution_uniqueness_implies_norm_bound i f)

def product_membership_in_module : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : double_coset_submodule_action ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    valid_assignment_conditions x g τ γ → (size_parameter_class.sz k : ℝ) ≤ N →
        ∀ (i : Fin s) (m : ℕ) (P : Fin m → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n)),
    (m : ℝ) ≤ geometric_decay_term_power_sum_bounds k s (i + 1) * N → (∀ a, P a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ (γ i)) →
    ∀ R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s),
        R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i)) (linear_weighted_base k s (i + 1) * N) →
      (∏ a, pair_shift (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        weight_lt_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun l => (indicator_weight_function_transcendence_size_parameter κ x i l : ℝ))
                                                              (affine_bound_expr k s (i + 1) (normalized_coordinate_transcendence_size_parameter x i) * N)

def tau_bounded_by_one : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (x : double_coset_submodule_action ι φ s k), 1 ≤ k →
  ∀ l, (main_structure_instance_transcendence_size_parameter ι κ φ n s k x).τ l ≤ 1

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter
