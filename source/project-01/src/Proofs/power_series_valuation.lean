import Proofs.injective_polynomial_tuple
import Proofs.commuting_derivations_iterated
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace canonical_height_and_annihilator_conjectures.growth_param_conditions
open height_chain_conjectures MvPolynomial Module reduction_valuation_roth
noncomputable section
variable {ν : ℕ} {L : Type} [Field L] (O : ValuationSubring L)

abbrev T_structure (ν : ℕ) (L : Type) : Type := MvPowerSeries (Fin ν) L
def bounded_by_m (K : ℕ) (p : T_structure ν L) (t : O.ValueGroup) : Prop := ∀ α : Fin ν →₀ ℕ, α.degree ≤ K → O.valuation (p.coeff α) ≤ t
def ValuationDivisibilityCondition (P : embedding_data_multivariate_system_framework L ν) (t : O.ValueGroup) : Prop := ∀ α, O.valuation (P.coeff α) ≤ t
def linearized_coefficient_matrix (ξ : Fin (ν + 1) → T_structure ν L) : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L :=
  .of fun a => Fin.cons ((ξ a).coeff 0) fun i => (ξ a).coeff (Finsupp.single i 1)
structure uniformizer_structure (Φ : Fin (ν + 1) → embedding_data_multivariate_system_framework L ν) (K j : ℕ) (e : O.ValueGroup) (ξ : Fin (ν + 1) → T_structure ν L) (β : L) : Prop where
  ne : (linearized_coefficient_matrix ξ).det ≠ 0
  beta_ne_zero_2 : β ≠ 0
  int : ∀ a, bounded_by_m O K (ξ a) 1
  phi : ∀ a, bounded_by_m O K (aeval ξ (Φ a)) (O.valuation β)
  one_le : 1 ≤ e
  log2_color_count : ∀ a, ValuationDivisibilityCondition O (C β⁻¹ * Φ a) e
  high : ∀ (P : embedding_data_multivariate_system_framework L ν) (n : ℕ), ValuationDivisibilityCondition O P (e ^ n) → ∀ α : Fin ν →₀ ℕ, n * j < α.degree → α.degree ≤ K →
    O.valuation ((aeval ξ P).coeff α) ≤ 1
  dual : ∀ (a : Fin (ν + 1)) (α : Fin ν →₀ ℕ), j < α.degree → α.degree ≤ K →
    O.valuation (∑ b, (linearized_coefficient_matrix ξ)⁻¹ a b * (ξ b).coeff α) ≤ 1
section
open Classical
variable {n b : ℕ} (g : Basis (partial_function_with_tag_type ν (8 * n + b)) L (homogeneousSubmodule (Fin (ν + 1)) L (8 * n + b)))
def sc_log_nat_ceil_bound (a : ℕ) (ξ : Fin (ν + 1) → T_structure ν L) (β : L) : L :=
  (Matrix.of fun α γ : partial_function_with_tag_type ν (8 * n + b) => β⁻¹ ^ a * (aeval ξ (g α : embedding_data_multivariate_system_framework L ν)).coeff γ.1).det
end

end
end canonical_height_and_annihilator_conjectures.growth_param_conditions
