module
public import Proofs.sieve_parameter_context

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def field_aut_switch (R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (r : ℕ) : L ≃ₐ[ℚ] L := if r + 1 = R then τ₀ else τ₁

structure chain_of_boxes (g : Parameters) (n R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (ϑ : ℝ) where
  S : ℕ → (L ≃ₐ[ℚ] L) → CoefficientData g
  l : ℕ → ℕ
  Lw : ℕ → ℕ
  germ_limit_hom_eq_iff_eventually : ∀ r τ' i, (S r τ').φ i = 1
  f_eval_valuation_le_one : ∀ r τ' i, (S r τ').f i ≤ n
  relation_zero_k : ∀ τ' i, (S 0 τ').f i = 0
  weight_formula_mid_range : ∀ r < R, Real.exp ((Lw r : ℝ) * g.η) ≤ ϑ
  pow_is_valid_configuration : ∀ r < R, ∀ i, (S (r + 1) (field_aut_switch R τ₀ τ₁ r)).f i =
    (S r (field_aut_switch R τ₀ τ₁ r)).f i + if l r ≤ i ∧ i < l r + Lw r then 1 else 0
  frobenius_stability : ∀ r < R, ∀ τ', τ' ≠ field_aut_switch R τ₀ τ₁ r → (S (r + 1) τ').f = (S r τ').f

def chain_of_boxes.mono {g : Parameters} {n R : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ threshold_val : ℝ} (C : chain_of_boxes g n R τ₀ τ₁ ϑ) (h : ϑ ≤ threshold_val) :
    chain_of_boxes g n R τ₀ τ₁ threshold_val :=
  { C with weight_formula_mid_range := fun r hr => (C.weight_formula_mid_range r hr).trans h }

end additive_combinatorics_sieve.Field.field_galois_approximation
