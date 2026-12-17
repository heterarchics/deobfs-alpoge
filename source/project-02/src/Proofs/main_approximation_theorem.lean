import Proofs.main_approximation_statement
import Proofs.height_bound_property

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module NumberField special_subvariety_dynamical_conjectures MvPolynomial
open scoped Classical

section

variable {k : Type} [Field k] {s r : ℕ} (b : Fin s → k) (u : Fin r → Fin s → k)

def field_setup (A : Finset (MvPolynomial (Fin s) ℤ)) (Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ)) : Prop :=
  (∀ a, ∀ p ∈ A, aeval b p = 0 → ∑ i, u a i * braid_vector b p i = 0) ∧
    ∀ n ≤ s, ∀ T : Fin n → Fin s, (∃ p ∈ Z n, aeval (b ∘ T) p = 0) ∨ LinearIndependent k fun t a => u a (T t)

end

def main_statement_main_approximation_theorem : Prop := ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ ∀ (E : Type) [Field E] [NumberField E] (b : Fin s → E),
    finrank ℚ E ≤ d → Function.Injective b → (∀ i, b i ≠ 0) → ∃ (r : ℕ) (u : Fin r → Fin s → E), field_setup b u A Z ∧
      (∀ (φ : E →+* E) i j, φ (b i) = b j → ∀ a, φ (u a i) = u a j) ∧
      (∀ v : InfinitePlace E, height_bound_algebraic_independence v b u (ε * (∑ i, Height.logHeight₁ (b i) + 1))) ∧
      ∀ (w : FinitePlace E) (p : ℕ), p.Prime → w p < 1 → hyperbolic_graph_data w b u p
def main_implies_statement : Prop := derivation_nondegeneracy → main_statement_main_approximation_theorem

def adelic_statement : Prop := ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ universally_over_number_fields fun F _ _ _ => finrank ℚ F ≤ d →
    ∀ b : Fin s → dual_algebraic_closure_Q, injective_nonzero_galois_stable F b → ∃ (r : ℕ) (u : Fin r → Fin s → dual_algebraic_closure_Q), field_setup b u A Z ∧
      galois_compatible_bounded_structure F b u (ε * (ht b + 1))
def adelic_implies_main : Prop := main_hypotheses_bundle_main_approximation_theorem → matrix_split_data → main_statement_main_approximation_theorem → adelic_statement

def finite_set_statement : Prop := ∀ (d s : ℕ) (ε : ℝ), 0 < ε → ∃ P : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ),
  universally_over_number_fields fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → dual_algebraic_closure_Q, injective_nonzero_galois_stable F b →
    ∃ p ∈ P, ∃ (r : ℕ) (u : Fin r → Fin s → dual_algebraic_closure_Q), has_rational_expansion p.2 b u ∧ galois_compatible_bounded_structure F b u (ε * (ht b + 1))
def finite_set_implication : Prop := adelic_statement → vanishing_at_points → represents → finite_set_statement

def final_implication_main_approximation_theorem : Prop := main_hypotheses_bundle_main_approximation_theorem → finite_set_statement → bundled_prop_structure_with_evaluation_and_reduction → Core → galois_scheme_definitions → main_height_bound_scheme_height_bounds

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
