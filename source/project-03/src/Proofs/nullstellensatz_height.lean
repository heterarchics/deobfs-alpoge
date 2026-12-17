module
public import Proofs.height_data_rules

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def nullstellensatz_submodule_height_and_lattice_definitions (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ : Type} (d m k : ℕ)
    (r : tree_truncation_data p (κ × Fin d) (computable_with_exp_bound K fun _ : ι × Fin d => m + 1)) (index_to_variable : ℕ → ι) (τ : ι → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (computable_with_exp_bound K fun _ : ι × Fin d => m + 1) :=
  null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p K (m + 1) k r (fun x => τ x.1) γ
    (fun j _ => (∏ i, map_stab p _ K (X (index_to_variable j, i))) ^ g j)

def recursive_degree_bound_height_and_lattice_definitions_3 (d κ : ℕ) (G : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * κ
  | j + 2 => recursive_degree_bound_height_and_lattice_definitions_3 d κ G (j + 1) + κ + (d - 1) * G (j + 2)

def main_nullstellensatz_statement_height_and_lattice_definitions : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (d m k ceil_t_pow infinite_place_coefficient_data kY : ℕ)
    (r : tree_truncation_data p (κ × Fin d) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι × Fin d => m + 1)) (index_to_variable : ℕ → ι) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (g G : ℕ → ℕ) (a cc s₀ t₀ : ι) (M₀ : ℤ) (Y : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι × Fin d => m + 1)
    (delta_val : ℝ) (h : Fin d → MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (δ : Fin d → ℕ),
    1 ≤ d → a ≠ cc → ¬ (p : ℤ) ∣ M₀ → (∀ x, 0 ≤ τ x) →
    (∀ j, 1 ≤ j → j ≤ d → index_to_variable j = cc ∧ g j = G (j + 1) ∧
      delta_val + max (τ a) (τ cc) * recursive_degree_bound_height_and_lattice_definitions_3 d infinite_place_coefficient_data G (j + 1) ≤ γ j) →
    kY + 4 * (recursive_degree_bound_height_and_lattice_definitions_3 d infinite_place_coefficient_data G (d + 1) + G (d + 1) + infinite_place_coefficient_data + 2) ≤ ceil_t_pow → 2 * ceil_t_pow ≤ k →
    (∀ i, map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (s₀, i) * X (a, i) + X (t₀, i) * X (cc, i) - C (M₀ : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) k r) →
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ infinite_place_coefficient_data) →
    Y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι × Fin d => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 kY →
    Y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι × Fin d => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun x => τ x.1) delta_val →
    Y * map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (∏ i, aeval ![X (a, i), X (cc, i)] (h i)) ∈
      (nullstellensatz_submodule_height_and_lattice_definitions p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d m k r index_to_variable τ γ g 1 ⊔ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) k r) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι × Fin d => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ceil_t_pow →
    ∃ e : Fin d → ℕ, Y * map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (∏ i, X (cc, i) ^ e i) ∈
      nullstellensatz_submodule_height_and_lattice_definitions p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d m k r index_to_variable τ γ g (d + 1)

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
