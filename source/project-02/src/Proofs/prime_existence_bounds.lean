import Proofs.witt_vector_reduction

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module

def prime_existence_for_number_field (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k Q : ℕ) (J : ℝ) : Prop :=
  ∀ (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 4 * m3_bound_coefficient n F ≤ J →
    (∀ l, m3_bound_coefficient n F ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ cone_height (w j) ≤ J / 4 ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (cone_height (w j) / J)) →
    M ≠ 0 → cone_height M ≤ k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ),
      (∀ l, approximation_by_surjective_eval n (y l) ∧ e l * Real.log q ≤ τ l * J ∧ Q * (log_house (y l) - e l * Real.log q) ≤ J) →
      (∀ i, height_bound_algebraic_independence k Q J (ρ i) ∧ aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
      (∀ j < s, y (pl j) = w j) →
      ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* witt_vector_over_Zp p), p ≠ q ∧ IsUnit (σ M) ∧ k < p ∧
        ∀ z : ι → witt_vector_over_Zp p, (∀ l, (q : witt_vector_over_Zp p) ^ e l * z l = σ (y l)) →
          Witt_vector_vanishing_condition p n s k z (fun i => MvPolynomial.map (Int.castRingHom (witt_vector_over_Zp p)) (ρ i)) pl g τ γ

def flat_bound_property (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (s k : ℕ) (J : ℝ), Fintype.card ι ≤ a →
    Fintype.card κ ≤ a → s ≤ a → a ≤ k → B k * (1 + Real.log (finrank ℚ F)) ^ E ≤ J → prime_existence_for_number_field F ι κ n s k (B k) J

end bounded_height_framework.Flat
