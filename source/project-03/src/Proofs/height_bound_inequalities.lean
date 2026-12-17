module
public import Proofs.schmidt_height_bounds
public import Proofs.height_lattice_reduction

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

def linear_forms_log_bound (A : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (m : ℕ) (c β : Fin m → K) (k : ℤ), (∀ l, β l ≠ 0) → c ≠ 0 → ∑ l, c l * β l ^ k = 0 →
      ∃ i j, i ≠ j ∧ c i ≠ 0 ∧ c j ≠ 0 ∧
        |(k : ℝ)| * height_with_unity_prepended ![β i / β j] ≤
          2 * ((m : ℝ) ^ 2 + 2) * ∑ l, (height_with_unity_prepended ![c l] + height_with_unity_prepended ![β l]) +
            sup_A_k_d A m d * (1 + Real.log |(discr K : ℝ)|)

def multiplicative_order_height_bound (supported_by_K_only : ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d → ∀ γ : K, γ ≠ 0 →
    (∀ m : ℕ, 0 < m → γ ^ m ≠ 1) → 1 ≤ (supported_by_K_only d : ℝ) * height_with_unity_prepended ![γ]

def polynomial_evaluation_height_bound_height_and_lattice_definitions : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (P : Polynomial K), P.natDegree ≤ e → ∀ k : ℤ,
    height_with_unity_prepended ![P.eval (k : K)] ≤ height_with_unity_prepended (fun j : Fin (e + 1) => P.coeff j) +
      e * Real.log (|(k : ℝ)| + 1) + Real.log ((e : ℝ) + 1)

def coordinate_height_le_total : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (α : Fin n → K) (l : Fin n), height_with_unity_prepended ![α l] ≤ height_with_unity_prepended α

def log_inequality_elementary_height_and_lattice_definitions_3 : Prop :=
  ∀ u a b : ℝ, 0 ≤ u → 0 ≤ b → u ≤ a + b * Real.log (u + 1) → u ≤ 2 * a + b ^ 2

def explicit_constant_formula_height_and_lattice_definitions (A : ℕ → ℕ → ℕ → ℕ) (supported_by_K_only : ℕ → ℕ) (n e d : ℕ) : ℕ :=
  2 * supported_by_K_only d * (2 * (n ^ 2 + 2) * (n + 1 + n * e) + sup_A_k_d A n d) + (supported_by_K_only d * (2 * (n ^ 2 + 2) * n * e)) ^ 2

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
