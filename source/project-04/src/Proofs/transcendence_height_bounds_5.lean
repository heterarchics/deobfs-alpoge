import Proofs.transcendence_measure_bounds
import Proofs.cone_valuation_height_bounds
import Proofs.transcendence_height_bounds

noncomputable section

namespace bounded_height_framework.transcendence_height_bounds_2

open MvPolynomial NumberField Module Height V V.algebraic_independence_bounding transcendence_height_bounds main_multivariable_approximation height_bound_conjectures_2.Cone height_bound_conjectures_2.reduction_axioms

variable {M r : ℕ}

def linear_independence_bound_property_transcendence_height_bounds_3 (X : transcendence_data_transcendence_height_bounds_2 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (v : ℕ) : Prop := ∀ L : ℕ,
  ∃ (m i t : ℕ) (f : Fin t → X.K), L * (i + 1) ≤ m ∧ LinearIndependent ℚ f ∧ (∀ a, X.bounded_degree_polynomial_family B m i (f a)) ∧
    m ^ X.n ≤ v * t

def bounded_family_operations (X : transcendence_data_transcendence_height_bounds_2 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (u : ℕ) : Prop := ∃ a : ℕ,
  ∀ (m i t : ℕ) (f : Fin t → X.K), LinearIndependent ℚ f → (∀ a, X.bounded_degree_polynomial_family B m i (f a)) → t ≤ u * (m + i + a) ^ X.n

def intermediate_field_separation_property (X : transcendence_data_transcendence_height_bounds_2 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (c : ℝ) : Prop :=
  ∃ (k : IntermediateField ℚ X.K) (σ : k →+* ℂ), Algebra.IsAlgebraic ℚ k ∧ height_bound_algebraic_independence {y : complex_vector_main_multivariable_approximation (M + 1) | y ≠ 0 ∧
    (∀ (ρ : MvPolynomial (Fin (M + 1)) k) (e : ℕ), ρ.IsHomogeneous e → aeval X.x ρ = 0 → eval₂ σ y ρ = 0) ∧
      ∃ j, aeval y (B j) ≠ 0} c

def integral_element_with_pole_bound {K : Type} [Field K] [CharZero K] {n : ℕ} (τ : Fin n → K) (e : ℕ) (f : K) : Prop :=
  IsIntegral (ring τ) f ∧ ∀ l O, inverse_update_valuation_condition τ l O → f / τ l ^ e ∈ O

def dimension_bound_for_integral_families : Prop := ∀ (n : ℕ) (X : transcendence_cone_data n), ∃ a : ℕ, ∀ (e t : ℕ) (f : Fin t → X.K), LinearIndependent ℚ f →
  (∀ i, integral_element_with_pole_bound X.τ e (f i)) → t ≤ finrank (IntermediateField.adjoin ℚ (Set.range X.τ)) X.K * (e + a) ^ n

def entropy_structure : Prop := ∀ (g M : ℕ) (X : transcendence_data_transcendence_height_bounds_2 M), X.size_bound_class g →
  finrank (IntermediateField.adjoin ℚ (Set.range (X.x ∘ X.T))) X.K ≤ g ^ (M + 1)

def combined_bound_implies_predicate : Prop := ∀ (M r u v : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : transcendence_data_transcendence_height_bounds_2 M), linear_independence_bound_property_transcendence_height_bounds_3 X B v →
  bounded_family_operations X B u → X.reduction_axioms B (2 * (2 * M + 3) ^ ((M + 1) * u * v * 3 ^ X.n + 1)) 0 X.x

def lower_bound_from_nonvanishing : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : transcendence_data_transcendence_height_bounds_2 M),
  1 ≤ g * multiplicity_limsup X B → linear_independence_bound_property_transcendence_height_bounds_3 X B (2 * g * X.n.factorial)

variable (G : ℕ → ℕ)

def bounded_denominator_algebra : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : transcendence_data_transcendence_height_bounds_2 M),
  bounded_degree_polynomial_system g B e ![] → X.size_bound_class g → (∃ j, aeval X.x (B j) ≠ 0) → ∃ c ≠ (0 : X.K), ∀ m i f, X.bounded_degree_polynomial_family B m i f →
    integral_element_with_pole_bound (X.x ∘ X.T) (G g * (m + i)) (c ^ (m + i) * f)

def upper_bound_from_generation : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : transcendence_data_transcendence_height_bounds_2 M),
  bounded_degree_polynomial_system g B e ![] → X.size_bound_class g → (∃ j, aeval X.x (B j) ≠ 0) → bounded_family_operations X B (G g)

def lower_bound_from_separation : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : transcendence_data_transcendence_height_bounds_2 M),
  bounded_degree_polynomial_system g B e ![] → X.size_bound_class g → (∃ j, aeval X.x (B j) ≠ 0) → 0 < X.n → intermediate_field_separation_property X B g → linear_independence_bound_property_transcendence_height_bounds_3 X B (G g)

def height_bound_predicate_transcendence_height_bounds_3 (Q : ∀ {M r : ℕ}, ℕ → transcendence_data_transcendence_height_bounds_2 M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop) : Prop :=
  ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ), bounded_degree_polynomial_system g B e ![] →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    (∀ X : transcendence_data_transcendence_height_bounds_2 M, 0 < X.n → val_in_adjoin X.x y → (∀ ρ, main_estimates_and_descent g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) → Q g X B) →
    logHeight y ≤ G (g + finrank ℚ F) * (1 + fiber_card B e y + Real.log |(discr F : ℝ)|)

def main_implication_a_transcendence_height_bounds_3 : Prop := derivation_logarithmic_matrix.valuation_construction_from_transcendence_basis_derivation_logarithmic_matrix_3 → dimension_bound_for_integral_families
def lift_transfer_property_a : Prop := derivation_logarithmic_matrix.valuation_construction_from_transcendence_basis_derivation_logarithmic_matrix_3 → cone_valuation_subring_property_cone_fundamental_theory_2 → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → cone_integral_closure_property G →
  cone_polynomial_divisibility G → bounded_denominator_algebra G'
def lift_transfer_property_b : Prop := dimension_bound_for_integral_families → entropy_structure → ∀ G G', Lift G G' → bounded_denominator_algebra G → upper_bound_from_generation G'
def lift_transfer_height_bound : Prop := weight_bound_properties → ∀ G G', Lift G G' → (height_bound_predicate_transcendence_height_bounds_3 G fun g X B => intermediate_field_separation_property X B g) → multiplicity_general_height_bound G'

end bounded_height_framework.transcendence_height_bounds_2
