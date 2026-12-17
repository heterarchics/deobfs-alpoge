module
public import Proofs.nullstellensatz_bound
public import Proofs.effective_nullstellensatz_4
public import Proofs.bounded_height_computation

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework

def effective_nullstellensatz_condition_gaussian_theta_transformations (C₀ p₀ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι) (N k T k₁ : ℕ),
    V.bounded_size_condition N → k ≤ N → T ≤ N → k₁ ≤ N → ∀ a : ℕ, 0 < a →
    ∀ (p : ℕ) [Fact p.Prime], max (p₀ N) (k' N a) < p →
      ∀ (τ : ι → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1) → ∀ (u : ι) (γ : ℝ)
        (P R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2))
        (B : V.dependent → Fin 2 → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)),
        P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k → P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ γ → (∀ i j, B i j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k₁) →
        V.dependent_discriminant_mod_p p ^ T * (P - map_stab p _ _ (X u) * R) = ∑ i, ∑ j, B i j * (V.kernel_eval_hom p i).coeff j →
        ∀ z : ι → ℤ, (∀ i, eval z (V.eqn i) = 0) → ¬ (p : ℤ) ∣ eval z V.Δ →
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) P ≠ 0 →
        ∃ P' ∈ null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 (k' N a) (V.kernel_eval_hom p) τ (fun _ => a * γ + C₀ N)
            (fun _ (_ : Unit) => map_stab p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X u) ^ a) 1,
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) P' ≠ 0

def computable_effective_nullstellensatz_gaussian_theta_transformations_2 : Prop :=
  ∃ (C₀ p₀ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ), Computable C₀ ∧ Computable p₀ ∧ Computable₂ k' ∧
    effective_nullstellensatz_condition_gaussian_theta_transformations C₀ p₀ k'

def diophantine_approximation_condition_gaussian_theta_transformations (J₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι) (N k n : ℕ), V.separating_element_data →
    V.bounded_size_condition N → 0 < k → k ≤ N →
    ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      (J₀ N n : ℝ) ≤ J → (∀ l, negation_vector (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
      (∀ i, eval z (V.eqn i) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z V.Δ ∣ M → negation_vector M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2),
          P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ γ ∧
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p ι S), V.cone_good_point x →
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x P = ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (map_stab p _ _ (X u) * R)) →
      negation_vector (z u) ≤ (γ + 1 / (n + 1 : ℝ)) * J

def computable_diophantine_approximation_gaussian_theta_transformations : Prop := ∃ J₀ : ℕ → ℕ → ℕ, Computable₂ J₀ ∧ diophantine_approximation_condition_gaussian_theta_transformations J₀

def conditional_computable_diophantine : Prop :=
  ∀ B : ℕ → ℕ, Computable B → finite_type_bound_property B → computable_p_adic_elimination → computable_effective_nullstellensatz_gaussian_theta_transformations_2 →
    computable_diophantine_approximation_gaussian_theta_transformations

end bounded_height_framework.gaussian_theta_transformations
