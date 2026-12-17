module
public import Proofs.minkowski_degree_bounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField

def integral_basis_existence_bounded_height_framework : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
    ∃ (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)), integral_basis_structure_bounded_height_framework F d θ f Δ co

def norm_polynomial_representation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
    integral_basis_structure_bounded_height_framework F d θ f Δ co → ∃ Nf : MvPolynomial (Fin d) ℤ, Nf.totalDegree ≤ d ∧
      (∀ a, negation_vector (Nf.coeff a) ≤ quintic_degree_bound_bounded_height_framework d * minkowski_bound_base F) ∧
      ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))

def coefficient_lift_bound_bounded_height_framework : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d k : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
    integral_basis_structure_bounded_height_framework F d θ f Δ co → ∀ (ι κ : Type) (ρ : κ → MvPolynomial ι (𝓞 F)) (B : ℝ),
    (∀ i, (ρ i).totalDegree ≤ k) → (∀ i a, Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ B) →
    ∃ ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ, (∀ q, (ρ' q).totalDegree ≤ k) ∧
      (∀ q a, negation_vector ((ρ' q).coeff a) ≤ B + mixed_degree_bound_bounded_height_framework d k * minkowski_bound_base F) ∧
      ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (double_variable_polynomial_map (Δ : 𝓞 F) (k + 1) (ρ i))

def norm_witt_vector_decomposition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
    integral_basis_structure_bounded_height_framework F d θ f Δ co → ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ Δ →
    ∃ σ : Fin d → (𝓞 F →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
      ∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))

def main_congruence_condition_bounded_height_framework : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (n s k J₀ Q : ℕ)
    (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    integral_basis_structure_bounded_height_framework F d θ f Δ co → Fintype.card ι ≤ k → Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k →
    Nf.totalDegree ≤ d → (∀ a, negation_vector (Nf.coeff a) ≤ quintic_degree_bound_bounded_height_framework d * minkowski_bound_base F) →
    (∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))) →
    (∀ q, (ρ' q).totalDegree ≤ k) →
    (∀ q a, negation_vector ((ρ' q).coeff a) ≤ J / (((Q + 1) * combined_degree_bound_bounded_height_framework k : ℕ) : ℝ) + mixed_degree_bound_bounded_height_framework d k * minkowski_bound_base F) →
    (∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (double_variable_polynomial_map (Δ : 𝓞 F) (k + 1) (ρ i))) →
    witt_vector_submodule_bounds (ι × Fin d) (κ × Fin d) Unit n s (combined_degree_bound_bounded_height_framework k) J₀ Q →
    J₀ ≤ J → (((Q + 1) * combined_degree_bound_bounded_height_framework k : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5) →
    (∀ i, (ρ i).totalDegree ≤ k ∧
      (∀ a, (((Q + 1) * combined_degree_bound_bounded_height_framework k : ℕ) : ℝ) * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧
      eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ negation_vector (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (negation_vector (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → negation_vector M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M * Δ ∧ combined_degree_bound_bounded_height_framework k < p ∧
      teichmuller_vanishing_condition p n s (combined_degree_bound_bounded_height_framework k) ρ' (fun q => τ q.1 + inverse_square_bound_bounded_height_framework k) (fun j => γ j + inverse_square_bound_bounded_height_framework k * k) (sign_renamed_polynomial co Nf z u) g
        (fun q => co (z q.1) q.2)

def witt_vector_conclusion : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (n s k : ℕ)
    (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (p : ℕ) [Fact p.Prime]
    (σ : Fin d → (𝓞 F →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))),
    integral_basis_structure_bounded_height_framework F d θ f Δ co → d ≤ k → 0 < n →
    (∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))) →
    (∀ i, (ρ i).totalDegree ≤ k) →
    (∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (double_variable_polynomial_map (Δ : 𝓞 F) (k + 1) (ρ i))) →
    ¬ (p : ℤ) ∣ Δ → (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) →
    teichmuller_vanishing_condition p n s (combined_degree_bound_bounded_height_framework k) ρ' (fun q => τ q.1 + inverse_square_bound_bounded_height_framework k) (fun j => γ j + inverse_square_bound_bounded_height_framework k * k) (sign_renamed_polynomial co Nf z u) g
        (fun q => co (z q.1) q.2) →
    number_field_teichmuller_vanishing p n s k σ z ρ u g τ γ

end bounded_height_framework
