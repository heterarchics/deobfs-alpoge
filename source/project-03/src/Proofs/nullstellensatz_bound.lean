module
public import Proofs.discriminant_linear_polynomial

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def implicit_function_data_gaussian_theta_transformations.bounded_size_condition {ι : Type} [Fintype ι] [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι) (s : ℕ) :
    Prop :=
  Fintype.card ι ≤ s ∧ (∀ i, (V.eqn i).totalDegree ≤ s ∧ ∀ a, |(V.eqn i).coeff a| ≤ s) ∧
    V.Δ.totalDegree ≤ s ∧ ∀ a, |V.Δ.coeff a| ≤ s

def bounded_integer_polynomial_family {ι κ : Type} [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (s : ℕ) :
    Prop :=
  Fintype.card ι ≤ s ∧ Fintype.card κ ≤ s ∧ ∀ j, (ρ j).totalDegree ≤ s ∧ ∀ a, |(ρ j).coeff a| ≤ s

def effective_nullstellensatz_bound_gaussian_theta_transformations (T C p₀ : ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι) (s : ℕ), V.triangular_system →
    V.bounded_size_condition s → ∀ (p : ℕ) [Fact p.Prime], p₀ s < p →
    ∀ (K : Type) [Field K] [CharP K p] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K, (∀ i, (c i).totalDegree ≤ f.totalDegree + C s) ∧
        map (Int.castRingHom K) V.Δ ^ T s * f = ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def computable_nullstellensatz_bound : Prop :=
  ∃ T C p₀ : ℕ → ℕ, Computable T ∧ Computable C ∧ Computable p₀ ∧
    effective_nullstellensatz_bound_gaussian_theta_transformations T C p₀

def computable_system_decomposition (m s' : ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (s : ℕ),
    bounded_integer_polynomial_family ρ s →
    ∃ (V : Fin (m s) → implicit_function_data_gaussian_theta_transformations ι), (∀ t, (V t).triangular_system ∧ (V t).bounded_size_condition (s' s)) ∧
      (∀ t j, (V t).Δ * ρ j ∈ Ideal.span (Set.range (V t).eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : ι → K), (∀ j, aeval x (ρ j) = 0) →
        ∃ t, (∀ i, aeval x ((V t).eqn i) = 0) ∧ aeval x (V t).Δ ≠ 0

def computable_system_decomposition_exists : Prop :=
  ∃ m s' : ℕ → ℕ, Computable m ∧ Computable s' ∧ computable_system_decomposition m s'

def polynomial_decomposition_property_gaussian_theta_transformations (T k₁ p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι) (s k : ℕ), V.triangular_system →
    V.bounded_size_condition s → ∀ (p : ℕ) [Fact p.Prime], p₀ s k < p →
    ∀ A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2), A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p ι S), V.cone_good_point x →
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (k₁ s k)) ∧
        V.dependent_discriminant_mod_p p ^ T s k * A = ∑ i, ∑ j, B i j * (V.kernel_eval_hom p i).coeff j

def exists_computable_decomposition : Prop :=
  ∃ T k₁ p₀ : ℕ → ℕ → ℕ, Computable₂ T ∧ Computable₂ k₁ ∧ Computable₂ p₀ ∧
    polynomial_decomposition_property_gaussian_theta_transformations T k₁ p₀

def decomposition_under_hypothesis : Prop := computable_nullstellensatz_bound → exists_computable_decomposition

end bounded_height_framework.gaussian_theta_transformations
