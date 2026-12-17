module
public import Proofs.ranked_field_transcendence

@[expose] public section

noncomputable section

namespace bounded_height_framework.effective_nullstellensatz_projective.good_hypothesis

open diophantine_approximation_height_bounds MvPolynomial Module

def infinite_prime_ideal_separation : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (R : ℕ) (T : Set (Fin (R + 1) → F)), T.Infinite →
    ∃ I : Ideal (MvPolynomial (Fin (R + 1)) ℚ), I.IsPrime ∧ {v ∈ T | ∀ G ∈ I, aeval v G = 0}.Infinite ∧
      ∀ G ∉ I, {v ∈ T | (∀ G' ∈ I, aeval v G' = 0) ∧ aeval v G = 0}.Finite

def prime_ideal_point_existence : Prop :=
  ∀ (R : ℕ) (I : Ideal (MvPolynomial (Fin (R + 1)) ℚ)), I.IsPrime → X 0 - 1 ∈ I → (∀ i, X i ∉ I) →
    ∃ Q : ranked_field_data R, ∀ G : MvPolynomial (Fin (R + 1)) ℚ, aeval Q.x G = 0 ↔ G ∈ I

def point_transfer_property : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (R : ℕ) (T : Set (Fin (R + 1) → F)) (Q : ranked_field_data R),
    (∀ G : MvPolynomial (Fin (R + 1)) ℚ, aeval Q.x G = 0 → ∀ v ∈ T, aeval v G = 0) →
    (∀ G : MvPolynomial (Fin (R + 1)) ℚ, aeval Q.x G ≠ 0 → {v ∈ T | aeval v G = 0}.Finite) →
      Q.hom_dense_approximation T

def infinite_subset_has_vanishing_derivative : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (R : ℕ) (T : Set (Fin (R + 1) → F)), T.Infinite →
    (∀ v ∈ T, v 0 = 1 ∧ ∀ i, v i ≠ 0) → ∃ T' ⊆ T, T'.Infinite ∧ ∃ Q : ranked_field_data R, Q.algebraic_dependence_condition_derivations_transcendence_basis T' ∧ Q.hom_dense_approximation T'

def main_implication_chain_derivations_transcendence_basis : Prop := infinite_prime_ideal_separation → prime_ideal_point_existence → point_transfer_property → infinite_subset_has_vanishing_derivative

def dual_derivations_existence : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], (⊤ : IntermediateField ℚ K).FG →
    ∃ (n : ℕ) (_ : Basis (Fin n) K (Derivation ℚ K K)), n = 0 → Algebra.IsAlgebraic ℚ K

def vanishing_implies_not_algebraic : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (R : ℕ) (T : Set (Fin (R + 1) → F)) (Q : ranked_field_data R), T.Infinite →
    Q.hom_dense_approximation T → ¬ Algebra.IsAlgebraic ℚ Q.K

def nonvanishing_derivative_existence_derivations_transcendence_basis : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (R n k : ℕ) (x : Fin (R + 1) → K) (shift_deriv : Basis (Fin n) K (Derivation ℚ K K))
    (e : Fin k → Fin (R + 1)) (b : Fin k), IntermediateField.adjoin ℚ (Set.range x) = ⊤ → x (e b) = 1 →
    (∀ i, i ∉ Set.range e → IsAlgebraic ℚ (x i)) → ∃ I, cone_connection_matrix x shift_deriv e I ≠ 0

def chain_rule_for_derivations : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (R : ℕ) (x : Fin (R + 1) → K) (d : Derivation ℚ K K)
    (G : MvPolynomial (Fin (R + 1)) ℚ), d (aeval x G) = ∑ i, d (x i) * aeval x (pderiv i G)

def derivation_vanishes_on_algebraic_derivations_transcendence_basis : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (d : Derivation ℚ K K) (a : K), IsAlgebraic ℚ a → d a = 0

def polynomial_lift_with_derivatives : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (θ : F), Algebra.adjoin ℚ {θ} = ⊤ → ∀ (k : ℕ) (G : MvPolynomial (Fin k) F),
    ∃ G' : MvPolynomial (Fin (k + 2)) ℚ, ∀ z : Fin k → F,
      aeval (option_elim_to_sum z θ) G' = eval z G ∧ ∀ l, aeval (option_elim_to_sum z θ) (pderiv (embed_fin_succ_succ l) G') = eval z (pderiv l G)

end bounded_height_framework.effective_nullstellensatz_projective.good_hypothesis
