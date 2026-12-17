import Proofs.injective_polynomial_tuple
import Proofs.commuting_derivations_iterated
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace canonical_height_and_annihilator_conjectures.growth_param_conditions
open height_chain_conjectures MvPolynomial Module reduction_valuation_roth
noncomputable section
variable {ν : ℕ} {L : Type} [Field L] (O : ValuationSubring L)

abbrev integer_matrix_properties (ν : ℕ) (L : Type) : Type := MvPowerSeries (Fin ν) L
def bounded_by_m (K : ℕ) (p : integer_matrix_properties ν L) (t : O.ValueGroup) : Prop := ∀ α : Fin ν →₀ ℕ, α.degree ≤ K → O.valuation (p.coeff α) ≤ t
def ValuationDivisibilityCondition (P : birational_change L ν) (t : O.ValueGroup) : Prop := ∀ α, O.valuation (P.coeff α) ≤ t
def linearized_coefficient_matrix (ξ : Fin (ν + 1) → integer_matrix_properties ν L) : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L :=
  .of fun a => Fin.cons ((ξ a).coeff 0) fun i => (ξ a).coeff (Finsupp.single i 1)
structure local_data_structure_discriminant_height_main (Φ : Fin (ν + 1) → birational_change L ν) (K j : ℕ) (e : O.ValueGroup) (ξ : Fin (ν + 1) → integer_matrix_properties ν L) (β : L) : Prop where
  ne : (linearized_coefficient_matrix ξ).det ≠ 0
  beta_ne_zero_3 : β ≠ 0
  int : ∀ a, bounded_by_m O K (ξ a) 1
  phi : ∀ a, bounded_by_m O K (aeval ξ (Φ a)) (O.valuation β)
  one_le : 1 ≤ e
  log2_color_count : ∀ a, ValuationDivisibilityCondition O (C β⁻¹ * Φ a) e
  high : ∀ (P : birational_change L ν) (n : ℕ), ValuationDivisibilityCondition O P (e ^ n) → ∀ α : Fin ν →₀ ℕ, n * j < α.degree → α.degree ≤ K →
    O.valuation ((aeval ξ P).coeff α) ≤ 1
  dual : ∀ (a : Fin (ν + 1)) (α : Fin ν →₀ ℕ), j < α.degree → α.degree ≤ K →
    O.valuation (∑ b, (linearized_coefficient_matrix ξ)⁻¹ a b * (ξ b).coeff α) ≤ 1
section
open Classical
variable {n b : ℕ} (g : Basis (bounded_degree_finsupp_subtype_reduction_valuation_roth ν (8 * n + b)) L (homogeneousSubmodule (Fin (ν + 1)) L (8 * n + b)))
def sc_log_nat_ceil_bound (a : ℕ) (ξ : Fin (ν + 1) → integer_matrix_properties ν L) (β : L) : L :=
  (Matrix.of fun α γ : bounded_degree_finsupp_subtype_reduction_valuation_roth ν (8 * n + b) => β⁻¹ ^ a * (aeval ξ (g α : birational_change L ν)).coeff γ.1).det
end

end
end canonical_height_and_annihilator_conjectures.growth_param_conditions
