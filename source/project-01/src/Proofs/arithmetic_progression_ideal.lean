import Mathlib
import Proofs.mordell_lang_valuation_roth

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial E291425

noncomputable section

def arithmetic_progression_set_reduction_valuation_roth (a b : ℕ) : Set ℕ := {n | ∃ j : ℕ, n = a + b * j}

def evaluation_ideal_of_sequence {ι : Type} (p : ℕ → ι → dual_algebraic_closure_Q) (s : Set ℕ) : Ideal (MvPolynomial ι dual_algebraic_closure_Q) :=
  ⨅ n ∈ s, ⨅ c : dual_algebraic_closure_Q, RingHom.ker (eval (c • p n))

def periodicity_condition_on_evaluation_ideal {ι : Type} (p : ℕ → ι → dual_algebraic_closure_Q) (a b : ℕ) : Prop :=
  0 < b ∧ ∀ a' b' : ℕ, 0 < b' → evaluation_ideal_of_sequence p (arithmetic_progression_set_reduction_valuation_roth (a + b * a') (b * b')) = evaluation_ideal_of_sequence p (arithmetic_progression_set_reduction_valuation_roth a b)

def evaluate_polynomial_tuple_at_point {N d : ℕ} (f : rigid_polynomial_system N d) (v : Fin (N + 1) → dual_algebraic_closure_Q) : Fin (N + 1) → dual_algebraic_closure_Q := fun i => eval v (f.F i)

structure correspondence_structure {N : ℕ} (𝔭 : Ideal (MvPolynomial (Fin (N + 1)) dual_algebraic_closure_Q))
    (g : (Fin (N + 1) → dual_algebraic_closure_Q) → Fin (N + 1) → dual_algebraic_closure_Q) where
  S : graded_system dual_algebraic_closure_Q
  pr : (S.ι → dual_algebraic_closure_Q) → Fin (N + 1) → dual_algebraic_closure_Q
  lift : ∀ v : Fin (N + 1) → dual_algebraic_closure_Q, (∀ A ∈ 𝔭, eval v A = 0) → ∃ z, S.is_pull_family z ∧ ∃ c : dual_algebraic_closure_Q, c ≠ 0 ∧ pr z = c • v
  comm : ∀ z, S.is_pull_family z → ∃ c : dual_algebraic_closure_Q, c ≠ 0 ∧ pr (S.primrec_fst_of_tuple z) = c • g (pr z)
  pull : ∀ (m : ℕ) (A : MvPolynomial (Fin (N + 1)) dual_algebraic_closure_Q), A.IsHomogeneous m → A ∉ 𝔭 → ∃ (m' : ℕ) (P : S.R),
    P.IsHomogeneous m' ∧ P ∉ S.I ∧ ∀ z, S.is_pull_family z → eval (pr z) A = 0 → eval z P = 0
  push : ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → P ∉ S.I → ∃ (m' : ℕ) (A : MvPolynomial (Fin (N + 1)) dual_algebraic_closure_Q),
    A.IsHomogeneous m' ∧ A ∉ 𝔭 ∧ ∀ z, S.is_pull_family z → eval z P = 0 → eval (pr z) A = 0

end
end reduction_valuation_roth
