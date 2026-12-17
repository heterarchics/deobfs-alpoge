module
public import Proofs.core_property_smoothness

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework

structure implicit_function_data_gaussian_theta_transformations (ι : Type) [DecidableEq ι] where
  dependent : Finset ι
  eqn : dependent → MvPolynomial ι ℤ
  Δ : MvPolynomial ι ℤ
  det_divides_delta : (Matrix.of fun i j : dependent => pderiv (j : ι) (eqn i)).det ∣ Δ

namespace implicit_function_data_gaussian_theta_transformations

variable {ι : Type} [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι)

def cone_good_point {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (x : tree_truncation_data p ι S) : Prop :=
  (∀ i, aeval x (V.eqn i) = 0) ∧ IsUnit ((aeval x V.Δ).coeff 0)

def kernel_eval_hom (p : ℕ) [Fact p.Prime] : tree_truncation_data p V.dependent (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => 2) :=
  fun i => aeval (teichm_ller_lift p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (V.eqn i)

def dependent_discriminant_mod_p (p : ℕ) [Fact p.Prime] : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => 2 :=
  map_stab p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) V.Δ)

end implicit_function_data_gaussian_theta_transformations

def effective_nullstellensatz_statement_gaussian_theta_transformations : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι), ∃ T C p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ (K : Type) [Field K] [CharP K p] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K, (∀ i, (c i).totalDegree ≤ f.totalDegree + C) ∧
        map (Int.castRingHom K) V.Δ ^ T * f = ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def matrix_factorization_statement_gaussian_theta_transformations_2 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι) (k : ℕ), ∃ T k₁ p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2),
      A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p ι S), V.cone_good_point x →
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k₁) ∧
        V.dependent_discriminant_mod_p p ^ T * A = ∑ i, ∑ j, B i j * (V.kernel_eval_hom p i).coeff j

def nullstellensatz_implies_factorization_gaussian_theta_transformations_3 : Prop := effective_nullstellensatz_statement_gaussian_theta_transformations → matrix_factorization_statement_gaussian_theta_transformations_2

def nonvanishing_transfer_statement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι) (k T k₁ : ℕ),
    ∃ (C₀ : ℝ) (p₀ : ℕ), ∀ a : ℕ, 0 < a → ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], max p₀ k' < p →
      ∀ (τ : ι → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1) → ∀ (u : ι) (γ : ℝ)
        (P R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2))
        (B : V.dependent → Fin 2 → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)),
        P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k → P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ γ → (∀ i j, B i j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k₁) →
        V.dependent_discriminant_mod_p p ^ T * (P - map_stab p _ _ (X u) * R) = ∑ i, ∑ j, B i j * (V.kernel_eval_hom p i).coeff j →
        ∀ z : ι → ℤ, (∀ i, eval z (V.eqn i) = 0) → ¬ (p : ℤ) ∣ eval z V.Δ →
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) P ≠ 0 →
        ∃ P' ∈ null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 k' (V.kernel_eval_hom p) τ (fun _ => a * γ + C₀)
            (fun _ (_ : Unit) => map_stab p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X u) ^ a) 1,
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) P' ≠ 0

def diophantine_approximation_statement_gaussian_theta_transformations : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι) (k : ℕ), 0 < k →
    ∀ η : ℝ, 0 < η → ∃ J₀ : ℝ, ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      J₀ ≤ J → (∀ l, negation_vector (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
      (∀ i, eval z (V.eqn i) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z V.Δ ∣ M → negation_vector M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2),
          P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ γ ∧
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p ι S), V.cone_good_point x →
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x P = ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (map_stab p _ _ (X u) * R)) →
      negation_vector (z u) ≤ (γ + η) * J

def main_implication_chain_gaussian_theta_transformations_5 : Prop :=
  bounded_height_framework.height_bound_implications.Core.core_property_statement → matrix_factorization_statement_gaussian_theta_transformations_2 → nonvanishing_transfer_statement → diophantine_approximation_statement_gaussian_theta_transformations

end bounded_height_framework.gaussian_theta_transformations
