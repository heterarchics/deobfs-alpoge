module
public import Proofs.schwarz_lemma_wronskian_bound
import Proofs.wronskian_valuation_extension

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.adjugate_derivation_axiom_system

open bounded_height_framework.V bounded_height_framework.V.main_implication_framework bounded_height_framework.V.height_bound_framework_2

private def adjugate_derivation_combination_adjugate_derivation_axiom_system {M : Type} [Field M] [CharZero M] {s : ℕ} (D : Fin s → Derivation ℚ M M) (τ : Fin s → M)
    (b : Fin s) : Derivation ℚ M M :=
  ∑ a, ((Matrix.of fun a i => D a (τ i) / τ i).adjugate b a / wronskian_determinant_diophantine_approximation_framework_2_2 D τ) • D a

private theorem adjugate_derivation_ratio_identity {M : Type} [Field M] [CharZero M] {s : ℕ} (D : Fin s → Derivation ℚ M M)
    (τ : Fin s → M) (b : Fin s) (f : M) : adjugate_derivation_combination_adjugate_derivation_axiom_system D τ b f / f = derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b f :=
  wronskian_ratio_adjugate D τ b f

private theorem valuation_equivalence_adjugate_derivation {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) {s : ℕ}
    (D : Fin s → Derivation ℚ M M) (τ : Fin s → M) (b : Fin s) (f : M) :
    valuation_integrality_condition_adjugate_derivation_axiom_system O strict (derivation_wronskian_ratio_adjugate_derivation_axiom_system D τ b f) f ↔ valuation_condition_on_derivation O strict (adjugate_derivation_combination_adjugate_derivation_axiom_system D τ b) f := by
  unfold valuation_integrality_condition_adjugate_derivation_axiom_system valuation_condition_on_derivation
  rw [adjugate_derivation_ratio_identity]

theorem recursive_sequence_implication_chain : axiom_a_implication := by
  intro G hG E _ O g s γ _ c D τ b hq hc _ strict hf x hx hxs
  have h := hG E O g γ c hq hc strict (adjugate_derivation_combination_adjugate_derivation_axiom_system D τ b)
    (fun f hf' bilinear_form_sub_left => (valuation_equivalence_adjugate_derivation O strict D τ b f).1 (hf f hf' bilinear_form_sub_left)) x hx hxs
  exact (valuation_equivalence_adjugate_derivation O strict D τ b x).2 h

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.adjugate_derivation_axiom_system
