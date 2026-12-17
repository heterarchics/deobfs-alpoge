module
public import Proofs.modified_derivative_jacobian

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices
open Fintype (card)

def derivation_evaluation_formulas : Prop := ∀ (γ σ S : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] (s r : ℕ)
  (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (D : Derivation ℤ S S) (c : γ → S) (t : Fin s → S) (ϑ : S)
  (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)), poly_eval_via_split_hom c t ϑ 𝒮.W = 0 →
  poly_eval_via_split_hom c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 → D (poly_eval_via_split_hom c t ϑ f) = 𝒮.ratio_mod_p c t ϑ (Sum.elim (D ∘ c) (D ∘ t)) f

def monic_divisibility_transfer_schinzel_height_bounds_2 : Prop := ∀ (κ : Type) [Field κ] (s : ℕ) (W f : Polynomial (MvPolynomial (Fin s) κ)), W.Monic →
  (∀ ϑ : AlgebraicClosure (FractionRing (MvPolynomial (Fin s) κ)), Polynomial.aeval ϑ W = 0 →
    Polynomial.aeval ϑ f = 0) →
  ∀ (S : Type) [Field S] [Algebra κ S] (t : Fin s → S) (ϑ : S), W.eval₂ (aeval t).toRingHom ϑ = 0 →
    f.eval₂ (aeval t).toRingHom ϑ = 0

def derivation_log_ratio : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω]
  [IsAlgClosed Ω] (s r : ℕ) (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → Ω) (t : Fin s → Ω) (ϑ : Ω), 𝒮.analytic_extension_into_cone c t ϑ →
  AlgebraicIndependent ℚ (𝒮.mv_polynomial_var_image c t ϑ ∘ .inl) → ∃ (κ : IntermediateField ℚ Ω) (hc : ∀ k, c k ∈ κ)
    (D : Fin (card σ) → Derivation ℚ κ κ), κ.FG ∧ 𝒮.basis_decomposition_data c t ϑ fun b k => (D b ⟨c k, hc k⟩ : Ω)

def derivations_and_bounded_denominators : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω]
  [IsAlgClosed Ω] (s r : ℕ) (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (e : Fin s ↪ σ)
  (c : γ → Ω) (κ : IntermediateField ℚ Ω) (hc : ∀ k, c k ∈ κ) (D : Derivation ℚ κ κ), κ.FG → 𝒮.good_hypotheses ρ c e →
  ∀ (S' : Type) [Field S'] [Algebra Ω S'] (t : Fin s → S') (ϑ : S'), 𝒮.analytic_extension_into_cone (algebraMap Ω S' ∘ c) t ϑ →
    𝒮.pderivative_vanishing_condition ρ (algebraMap Ω S' ∘ c) t ϑ fun k => algebraMap Ω S' (D ⟨c k, hc k⟩)

variable (a : ℕ) (G : ℕ → ℕ)

def option_equiv_substitution : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω]
  [IsAlgClosed Ω] (s r g : ℕ) (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → Ω)
  (κ : IntermediateField ℚ Ω) (hc : ∀ k, c k ∈ κ) (D : Derivation ℚ κ κ), κ.FG → s ≤ card σ → card σ + r ≤ a →
  𝒮.has_nat_size ρ g → ∃ q : (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin (G g) → MvPolynomial (Fin s → σ ⊕ Fin r) Ω,
    (∀ I l k, (q I l k).totalDegree ≤ G g) ∧
    ∀ (S' : Type) [Field S'] [Algebra Ω S'] (t : Fin s → S') (ϑ : S'), let c' := algebraMap Ω S' ∘ c
      𝒮.analytic_extension_into_cone c' t ϑ → ∀ I y, 𝒮.reindexed_matrix_det c' t ϑ I ≠ 0 →
        let v := 𝒮.mv_polynomial_log_derivative c' t ϑ (Sum.elim (fun k => algebraMap Ω S' (D ⟨c k, hc k⟩)) y)
        (∀ j, v (I j) = 0) → ∀ l, v l ^ G g +
          ∑ k, aeval (fun I' => 𝒮.reindexed_matrix_det c' t ϑ I' / 𝒮.reindexed_matrix_det c' t ϑ I) (q I l k) * v l ^ (k : ℕ) = 0

def main_implication_chain_finitely_generated_field : Prop := derivation_logarithmic_matrix.existence_dual_derivations → derivation_evaluation_formulas → derivation_log_ratio
def main_implication_chain_2_schinzel_height_bounds : Prop := derivation_logarithmic_matrix.existence_dual_derivations → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → derivation_evaluation_formulas →
  monic_divisibility_transfer_schinzel_height_bounds_2 → derivations_and_bounded_denominators
def main_implication_chain_3_schinzel_height_bounds : Prop := derivation_logarithmic_matrix.valuation_subring_separation_derivation_logarithmic_matrix → derivation_logarithmic_matrix.existence_dual_derivations → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 →
  derivation_evaluation_formulas → monic_divisibility_transfer_schinzel_height_bounds_2 → ∀ a G G', matrix_reduction_step a G G' → restrict_degree_bounds a G → option_equiv_substitution a G'

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive
