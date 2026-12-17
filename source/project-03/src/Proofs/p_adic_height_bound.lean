module
public import Proofs.index_type_convenience

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)

def ideal_vanishes_at_linear_recurrence_and_polynomial_bounds {ι S : Type} [CommRing S] (I : Ideal (MvPolynomial ι ℤ)) (x : ι → S) : Prop := ∀ g ∈ I, aeval x g = 0

def logarithmic_height_sum_diophantine_approximation_framework_2 {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ) :
    ℝ := -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))))

def witt_vector_coefficient_evaluation {ι ζ φ : Type} (p : ℕ) [Fact p.Prime] (z : φ → ζ → ι) (β : φ → ι)
    (R : φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ => 2) (x : tree_truncation_data p ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (f : φ) : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p :=
  (x (β f)).coeff 0 ^ p * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun i => x (z f i)) (R f)

def p_adic_independence_condition_linear_recurrence_and_polynomial_bounds {ι ζ φ : Type} (I : Ideal (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι) (k : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : tree_truncation_data p ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), ideal_vanishes_at_linear_recurrence_and_polynomial_bounds I x₀ → (∀ f, (x₀ (β f)).coeff 0 ≠ 0) →
    ∃ R : φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ => 2, (∀ f, R f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k) ∧ (∀ f, witt_vector_coefficient_evaluation p z β R x₀ f ≠ 0) ∧
      ∀ x : tree_truncation_data p ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), ideal_vanishes_at_linear_recurrence_and_polynomial_bounds I x → (∀ f, (x (β f)).coeff 0 ≠ 0) → ∀ f f', witt_vector_coefficient_evaluation p z β R x f = witt_vector_coefficient_evaluation p z β R x f'

def main_height_bound_statement_linear_recurrence_and_polynomial_bounds : Prop :=
  ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (I : Ideal (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι)
    (k : ℕ), p_adic_independence_condition_linear_recurrence_and_polynomial_bounds I z β k → ∀ (d : ℕ), ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ ρ > (0 : ℝ),
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), discr_log_bound_height_bound_monomial_system F ≤ ρ * J → ideal_vanishes_at_linear_recurrence_and_polynomial_bounds I t →
        (∀ l, ht (t l) ≤ C * J) → (∀ f, t (β f) ≠ 0) → (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp (ρ * J)) →
        logarithmic_height_sum_diophantine_approximation_framework_2 (fun f => t (β f)) a b < δ * J

def dependent_variables_condition {ι ι' : Type} (I : Ideal (MvPolynomial (ι ⊕ ι') ℤ)) : Prop :=
  ∀ (K : Type) [Field K] (x : ι ⊕ ι' → K), ideal_vanishes_at_linear_recurrence_and_polynomial_bounds I x →
    ∀ l, x (.inr l) ∈ Subfield.closure (Set.range fun i => x (.inl i))

def p_adic_dependent_variable_condition {ι ι' : Type} (I : Ideal (MvPolynomial (ι ⊕ ι') ℤ)) (u : ι) (k : ℕ) (τ : ι → ℝ) (γ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : tree_truncation_data p (ι ⊕ ι') (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), ideal_vanishes_at_linear_recurrence_and_polynomial_bounds I x₀ →
    ∃ P R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => 2, P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ γ ∧ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x₀ (.inl l)) P ≠ 0 ∧
      ∀ x : tree_truncation_data p (ι ⊕ ι') (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), ideal_vanishes_at_linear_recurrence_and_polynomial_bounds I x →
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) P =
          (x (.inl u)).coeff 0 ^ p * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) R

def dependent_variable_height_bound : Prop :=
  ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (I : Ideal (MvPolynomial (ι ⊕ ι') ℤ)) (u : ι) (k d : ℕ), 0 < k →
    dependent_variables_condition I → ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (J γ : ℝ) (x : ι → 𝓞 F) (t : ι' → F) (τ : ι → ℝ), discr_log_bound_height_bound_monomial_system F ≤ ρ * J →
        ideal_vanishes_at_linear_recurrence_and_polynomial_bounds I (Sum.elim (fun l => (x l : F)) t) → (∀ l, log_house (x l) ≤ τ l * J ∧ τ l ≤ k) → 0 ≤ γ →
        p_adic_dependent_variable_condition I u k τ γ → negation_vector (Algebra.norm ℤ (x u)) < (d * γ + 1 / k) * J

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
