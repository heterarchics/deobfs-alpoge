import Proofs.witt_vector_reduction
import Proofs.minkowski_reduced_basis

open scoped BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField number_field_data Module
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

abbrev index_type_algebraic_number_theory_minkowski (r : ℕ) : Type := Fin 10 ⊕ Fin (r ^ 2 + 1)

def constraint_system_algebraic_number_theory_minkowski {R : Type} [CommRing R] (r K : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) :
    Fin 5 → MvPolynomial (index_type_algebraic_number_theory_minkowski r) R :=
  ![C (s₀ ^ r) * rename ![.inl 0, .inl 1] G - X (.inl 2) ^ r * X (.inl 3),
    C n₀ * rename ![.inl 0, .inl 1] G - (∏ j, X (.inr j) ^ ex r j) * X (.inl 6),
    X (.inl 4) * X (.inl 2) + X (.inl 5) * X (.inl 7) - C s₀,
    X (.inl 7) - X (.inl 0) ^ K * ∏ j, X (.inr j) ^ (ex r j - 1),
    X (.inl 8) * X (.inl 0) + X (.inl 9) * X (.inl 1) - C M]

def shifted_polynomial_algebraic_number_theory_minkowski {R : Type} [CommRing R] (j : ℕ) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C (j : R) * X 1, X 1] G

structure auxiliary_structure_height_bound_framework_4 {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (h N A o : ℝ)
    (z : index_type_algebraic_number_theory_minkowski r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (constraint_system_algebraic_number_theory_minkowski r K G s₀ n₀ M i) = 0
  lead : eval ![0, 1] G ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  from_good : r * log_house s₀ ≤ o ∧ log_house n₀ ≤ o ∧ log_house M ≤ o ∧ ∀ i, log_house (G.coeff i) ≤ o
  range : 0 ≤ A ∧ A ≤ q * h + o
  point : log_house (z (.inl 0)) ≤ h + o ∧ log_house (z (.inl 1)) ≤ h + o ∧ h - o ≤ mean_log_abs_norm (z (.inl 0))
  unit : r * log_house (z (.inl 2)) ≤ q * h - A + o ∧ log_house (z (.inl 3)) ≤ A + o
  modified_energy_functional : K * (h - o) + ((1 - 2 / r) * A - N - o) ≤ mean_log_abs_norm (z (.inl 7))
  all : ∀ l, log_house (z l) ≤ (K + q + 1) * (h + o)

def height_bound_algebraic_number_theory_minkowski_2 (q r : ℕ) (F : Type) [Field F] [NumberField F] (H : ℝ) : ℝ :=
  100 * ((q : ℝ) + r) ^ 5 * (H + (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F))

def main_proposal : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ) (a b : 𝓞 F), 2 ≤ r →
    G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 → eval ![a, b] G ≠ 0 →
    height_bound_algebraic_number_theory_minkowski_2 q r F H ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) →
    ∃ (j : ℕ) (A : ℝ) (z : index_type_algebraic_number_theory_minkowski r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
      auxiliary_structure_height_bound_framework_4 q r K (shifted_polynomial_algebraic_number_theory_minkowski j G) (diophantine_approximation_height_bounds.ht ((a : F) / b)) (valuation_sum_over_height_one_spectrum q G a b) A (height_bound_algebraic_number_theory_minkowski_2 q r F H) z s₀ n₀ M

def phi_property (Φ : (ℕ → ℕ) → ℕ → ℕ → ℕ) : Prop := ∀ B : ℕ → ℕ, nonzero_reduction_uniform_bound B → uniform_diophantine_bound (Φ B)

theorem convergence_of_transformed_sequence {Φ : (ℕ → ℕ) → ℕ → ℕ → ℕ} {B : ℕ → ℕ} (hB : nonzero_reduction_uniform_bound B) (h₁ : phi_property Φ)
    (h₂ : cubic_implies_height_approximation) (h₃ : bound_by_factorial_log_discriminant_algebraic_number_theory_minkowski_2) : uniform_height_approximation (fun n => Φ B 3 (n + 1)) ∧
      computable_height_bound_for_all_degrees fun n => 9 * Φ B 3 (n + 1) * (Φ B 3 (n + 1)).factorial :=
  have h : uniform_height_approximation fun n => Φ B 3 (n + 1) := fun n => h₂ n _ (h₁ B hB 3 (n + 1) le_rfl)
  ⟨h, dominated_by_factorial_bound h₃ h⟩

end bounded_height_framework_2.algebraic_number_theory_minkowski
