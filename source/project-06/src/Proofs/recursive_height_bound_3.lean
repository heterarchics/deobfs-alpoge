module
public import Proofs.germ_derivations_valuation

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem.recursive_height_bound_chain
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (choice_admissibility mv_polynomial_coefficient_sum_abs)
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst partial_derivative_substitution)
open Fintype (card)

def step_three (a A L : ℕ) : ℕ → ℕ
  | 0 => L
  | i + 1 => A * (step_three a A L i + threshold_power a 1) + 2

def auxiliary_exponential_sequence (a A L m n : ℕ) : ℕ → ℕ
  | 0 => m + 1
  | k + 1 => 2 * (auxiliary_exponential_sequence a A L m n k + 2) ^ size (A * (step_three a A L (n - k) + threshold_power a 1))

def boltzmann_factor (a A L m n i : ℕ) : ℕ := auxiliary_exponential_sequence a A L m n (n - i)

def nonvanishing_condition_recursive_height_bound_chain (N m : ℕ) (J : ℝ) {ι : Type} (y : ι → ℚ) : Prop :=
  ∀ H : MvPolynomial ι ℤ, H ≠ 0 → bounded_height_framework.height_bound_algebraic_independence N m J H → aeval y H ≠ 0

def System (X L : ℕ) {σ τ : Type} [Fintype τ] (p : σ → ℚ) (ω : τ → ℚ) (U : Finset τ) : Prop :=
  ∃ ρ : τ → MvPolynomial (σ ⊕ τ) ℤ, (∀ i, choice_admissibility X (size L) (ρ i)) ∧ jacobian_nondegeneracy_algebraic_independence_bounding U (fun i => subst p (ρ i)) ω

def restrict_mv_polynomial : Prop := ∀ (σ υ : Type) (p : σ → ℚ) (H : MvPolynomial (σ ⊕ υ) ℤ), H ≠ 0 → subst p H = 0 →
  ∃ H' : MvPolynomial σ ℤ, H' ≠ 0 ∧ H'.totalDegree ≤ H.totalDegree ∧ (∀ b, ∃ e, H'.coeff b = H.coeff e) ∧
    aeval p H' = 0

def elimination_step_property : Prop := ∀ (σ τ : Type) [Fintype τ] [DecidableEq τ] (p : σ → ℚ) (U : Finset τ)
  (ρ : τ → MvPolynomial (σ ⊕ τ) ℤ) (ω : τ → ℚ) (H : MvPolynomial (σ ⊕ U) ℤ),
  jacobian_nondegeneracy_algebraic_independence_bounding U (fun i => subst p (ρ i)) ω → subst p H ≠ 0 → aeval (Sum.elim p (ω ∘ Subtype.val)) H = 0 →
    ∃ j ∈ U, ∃ H' : MvPolynomial (σ ⊕ τ) ℤ, H'.totalDegree ≤ H.totalDegree ∧
      mv_polynomial_coefficient_sum_abs H' ≤ H.totalDegree ^ H.totalDegree * mv_polynomial_coefficient_sum_abs H ∧
      jacobian_nondegeneracy_algebraic_independence_bounding (U.erase j) (fun i => subst p (Function.update ρ j H' i)) ω

def size_and_coefficient_bounds : Prop := ∀ (ι : Type) [Fintype ι] (a ℓ m X : ℕ) (J : ℝ) (H : MvPolynomial ι ℤ), card ι ≤ a → a ≤ ℓ →
  0 < m → 2 ≤ X → bounded_height_framework.height_bound_algebraic_independence (size ℓ) m J H →
    size ℓ ^ size ℓ * mv_polynomial_coefficient_sum_abs H ≤ max X ⌈Real.exp (J / m)⌉₊ ^ size (ℓ + 2)

def field_lifting_and_implicit_function : Prop := ∀ (s : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ] (a X L ℓ m : ℕ) (J : ℝ) (p : Fin s → ℚ)
  (ω : τ → ℚ) (U : Finset τ), s + card τ ≤ a → a ≤ ℓ → L ≤ ℓ + 2 → 0 < m → 2 ≤ X → System X L p ω U →
  ¬ nonvanishing_condition_recursive_height_bound_chain (size ℓ) m J (Sum.elim p (ω ∘ Subtype.val : U → ℚ)) →
    ¬ nonvanishing_condition_recursive_height_bound_chain (size ℓ) m J p ∨ ∃ j ∈ U, System (max X ⌈Real.exp (J / m)⌉₊) (ℓ + 2) p ω (U.erase j)

def ambient_scheme_bounds : Prop := ∀ a A L i : ℕ, threshold_power a 3 ≤ A → 0 < L →
  L ≤ step_three a A L i ∧ step_three a A L i ≤ step_three a A L (i + 1) ∧ step_three a A L i + threshold_power a 1 ≤ A ^ (2 * i + 1) * L

def recursive_sequence_exponential_bound : Prop := ∀ a A L n : ℕ, threshold_power a 3 ≤ A → 0 < L → n ≤ a →
  A * (step_three a A L n + threshold_power a 1) + n + 1 ≤ A ^ (2 * n + 2) * L

def parameter_sequence_properties : Prop := ∀ (a A L m n X : ℕ) (J : ℝ), threshold_power a 3 ≤ A → 0 < L → 2 ≤ X → n ≤ a →
  ((m + 2) ^ size (A ^ (2 * n + 2) * L) : ℕ) * Real.log X ≤ J → ∀ i ≤ n,
    0 < boltzmann_factor a A L m n i ∧ m ≤ boltzmann_factor a A L m n i ∧
    4 * ((boltzmann_factor a A L m n i + 2) ^ size (A * (step_three a A L i + threshold_power a 1)) : ℕ) * Real.log X ≤ J ∧
    (i < n → boltzmann_factor a A L m n i = 2 * (boltzmann_factor a A L m n (i + 1) + 2) ^ size (A * (step_three a A L (i + 1) + threshold_power a 1)))

def main_inductive_construction : Prop := ∀ (s : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ] (a X L A m : ℕ) (J : ℝ) (p : Fin s → ℚ)
  (ω : τ → ℚ), s + card τ ≤ a → threshold_power a 3 ≤ A → a ≤ L → 0 < L → 2 ≤ X →
  ((m + 2) ^ size (A ^ (2 * card τ + 2) * L) : ℕ) * Real.log X ≤ J →
  nonvanishing_condition_recursive_height_bound_chain (size (A ^ (2 * card τ + 2) * L)) m J p →
    ∃ (U : Finset τ) (X' L' m' : ℕ), X ≤ X' ∧ L ≤ L' ∧ L' + threshold_power a 1 ≤ A ^ (2 * card τ + 1) * L ∧
      System X' L' p ω U ∧ ((m' + 2) ^ size (A * (L' + threshold_power a 1)) : ℕ) * Real.log X' ≤ J ∧
      nonvanishing_condition_recursive_height_bound_chain (size (A * (L' + threshold_power a 1))) m' J (Sum.elim p (ω ∘ Subtype.val : U → ℚ))

def transcendental_integrability : Prop := germ_closure_properties_height_bound_roth_theorem_2 → germ_specialization_extension → main_inductive_construction → rational_point_bound_property

def prop_implies_chain_2 : Prop := partial_derivative_substitution → elimination_step_property
def main_log_height_bound : Prop := restrict_mv_polynomial → elimination_step_property → size_and_coefficient_bounds → field_lifting_and_implicit_function
def prop_implies_chain_4 : Prop := ambient_scheme_bounds → recursive_sequence_exponential_bound → parameter_sequence_properties
def prop_implies_chain_5 : Prop := field_lifting_and_implicit_function → ambient_scheme_bounds → parameter_sequence_properties → main_inductive_construction

end bounded_height_framework.V.height_bound_roth_theorem.recursive_height_bound_chain
