import Proofs.nondegenerate_polynomial_bound
import Proofs.tensor_decomposition_cover

noncomputable section

open MvPolynomial bounded_height_framework_2 bounded_height_framework_2.V.extended_scheme_height_properties bounded_height_framework_2.main_multivariable_approximation

namespace derivation_frame_existence.field_galois_approximation

def homogeneous_valuation_dichotomy : Prop := ∀ (n d N s e : ℕ) (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (x : Fin N → K)
  (g : Fin s → MvPolynomial (Fin N) k) (F : MvPolynomial (Fin n) K), 3 ≤ d → x ≠ 0 → (∀ l, (g l).IsHomogeneous e) →
  F.IsHomogeneous d → nondegenerate_polynomial F →
  (∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → cone_bound_implication_chain.bounded_evaluation_condition_cone_bound_implication_chain g e x O →
    ∃ (F' : MvPolynomial (Fin n) K) (h : GL (Fin n) (AlgebraicClosure K)),
      (∃ F₀ : MvPolynomial (Fin n) O, map O.subtype F₀ = F' ∧ nondegenerate_polynomial F₀) ∧
        map (algebraMap K (AlgebraicClosure K)) F' = subst h.val (map (algebraMap K (AlgebraicClosure K)) F)) →
    (∃ h : GL (Fin n) (AlgebraicClosure K), ∀ α,
      IsAlgebraic k ((subst h.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∨
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      is_proportional_family k p m (fun i => schneider_transcendence_height.shifted_n k m τ (f i)) ∧
        ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → cone_bound_implication_chain.tensor_decomposition_cone_bound_implication_chain g e x O (schneider_transcendence_height.shifted_n k m τ (f i))

end derivation_frame_existence.field_galois_approximation
