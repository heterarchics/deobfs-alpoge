module
public import Proofs.germ_derivations_valuation

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.adelic_transcendence_setup
open bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3 (choice_admissibility)
open Fintype (card)

def germ_full_properties : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ),
  (∀ X' L' f, 1 ≤ X → X ≤ X' → L ≤ L' → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L f → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X' L' f) ∧
  (2 ≤ X → 𝒢.independent_pair_structure X L 𝒢.D ∧ ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (𝒢.T i)) ∧
  (∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i) ∧
  (∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L →
    2 ≤ X → card ι ≤ 2 ^ a → (∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (y l)) → choice_admissibility X (size L) P →
      𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 1) (aeval y P)) ∧
  (∀ f, 𝒢.valuation_compatibility_state_machine_expansion a X L 0 → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L f →
    (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 1) f⁻¹) ∧
  (∀ f (v : Derivation ℚ 𝒢.K 𝒢.K), 𝒢.valuation_compatibility_state_machine_expansion a X L 2 → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L f →
    (∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (v (𝒢.T i))) → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 2) (v f)) ∧
  ∀ L' J, 𝒢.fundamental_strip a X L L' J → ((2 ^ size L' : ℕ) * Real.log X ≤ J) ∧
    ∀ a₁ L₁ L₁', 𝒢.s ≤ a₁ → a₁ ≤ L₁ → 0 < L₁ → (L₁' ≤ L' → 𝒢.fundamental_strip a₁ X L₁ L₁' J) ∧
      (∀ k, L₁ + threshold_power a₁ k ≤ L' → 𝒢.valuation_compatibility_state_machine_expansion a₁ X L₁ k) ∧
      ∀ k, L₁ + threshold_power a₁ k < L' → 𝒢.valuation_compatibility_state_machine_expansion a₁ (X ^ 2 ^ size L₁) L₁ k

def germ_monotonicity_height_bound_roth_theorem : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L X' L' : ℕ) (f : 𝒢.K),
  1 ≤ X → X ≤ X' → L ≤ L' → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L f → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X' L' f

def germ_generators : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L : ℕ), 2 ≤ X →
  𝒢.independent_pair_structure X L 𝒢.D ∧ ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (𝒢.T i)

def germ_derivation_expansion : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F)
  (d : Derivation ℚ 𝒢.K 𝒢.K), d = ∑ i, d (𝒢.T i) • 𝒢.D i

def germ_polynomial_evaluation : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L : ℕ) (ι : Type)
  [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X →
    card ι ≤ 2 ^ a → (∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (y l)) → choice_admissibility X (size L) P →
      𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 1) (aeval y P)

def germ_nonzero_valuation : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L : ℕ) (f : 𝒢.K),
  𝒢.valuation_compatibility_state_machine_expansion a X L 0 → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L f → f ≠ 0 → 𝒢.z.val f ≠ 0

def germ_inverse_closure : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L : ℕ) (f : 𝒢.K), 1 ≤ X →
  𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L f → (f ≠ 0 → 𝒢.z.val f ≠ 0) → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + 1) f⁻¹

def deoption_derivative_bounds : Prop := ∀ (X L s : ℕ) (K : Type) [Field K] [CharZero K] (T : Fin s → K)
  (f : K), AlgebraicIndependent ℚ T → 2 ≤ X → conditions X L T f →
    ∃ Q : MvPolynomial (Option (Fin s)) ℤ, choice_admissibility X (size (L + 1)) Q ∧
      (∀ o, choice_admissibility X (size (L + 1)) (pderiv o Q)) ∧
      aeval (fun o : Option (Fin s) ↦ o.elim f T) Q = 0 ∧
      aeval (fun o : Option (Fin s) ↦ o.elim f T) (pderiv none Q) ≠ 0

def germ_implicit_differentiation : Prop := ∀ (K : Type) [Field K] [CharZero K] (σ : Type) [Fintype σ]
  (y : σ → K) (f : K) (Q : MvPolynomial (Option σ) ℤ) (d : Derivation ℚ K K),
  aeval (fun o : Option σ ↦ o.elim f y) Q = 0 →
    d f * aeval (fun o : Option σ ↦ o.elim f y) (pderiv none Q) =
      -∑ i, d (y i) * aeval (fun o : Option σ ↦ o.elim f y) (pderiv (some i) Q)

def derivation_preserves_vanishing_height_bound_roth_theorem : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L : ℕ) (f : 𝒢.K)
  (v : Derivation ℚ 𝒢.K 𝒢.K), 𝒢.valuation_compatibility_state_machine_expansion a X L 2 → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L f →
    (∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (v (𝒢.T i))) → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 2) (v f)

def size_log_monotonicity : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L L' : ℕ) (J : ℝ),
  𝒢.fundamental_strip a X L L' J → ((2 ^ size L' : ℕ) * Real.log X ≤ J) ∧
    ∀ a₁ L₁ L₁', 𝒢.s ≤ a₁ → a₁ ≤ L₁ → 0 < L₁ → L₁' ≤ L' → 𝒢.fundamental_strip a₁ X L₁ L₁' J

def size_coefficient_bounds : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L L' : ℕ) (J : ℝ),
  𝒢.fundamental_strip a X L L' J → ∀ a₁ L₁ k, 𝒢.s ≤ a₁ → a₁ ≤ L₁ →
    (L₁ + threshold_power a₁ k ≤ L' → 𝒢.valuation_compatibility_state_machine_expansion a₁ X L₁ k) ∧
    (L₁ + threshold_power a₁ k < L' → 𝒢.valuation_compatibility_state_machine_expansion a₁ (X ^ 2 ^ size L₁) L₁ k)

def germ_transcendence_height_implies_polynomial_evaluation : Prop := germ_transcendence_height → germ_polynomial_evaluation
def derivation_vanishing_on_rationals : Prop := derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → germ_derivation_expansion
def linear_form_polynomial_properties : Prop := germ_monotonicity_height_bound_roth_theorem → germ_generators → germ_derivation_expansion →
  germ_polynomial_evaluation → germ_nonzero_valuation → germ_inverse_closure → deoption_derivative_bounds → germ_implicit_differentiation → derivation_preserves_vanishing_height_bound_roth_theorem
def implication_to_height_bound_roth_theorem : Prop := derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → germ_transcendence_height → germ_full_properties

end bounded_height_framework_2.V.height_bound_roth_theorem
