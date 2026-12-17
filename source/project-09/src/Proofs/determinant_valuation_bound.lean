import Proofs.height_bound_statements_2

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development

open MvPolynomial Module Height effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition

open Classical in
def determinant_product_formulas : Prop :=
  ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (τ : Type) [Fintype τ] (Λ : Set τ) (z : τ → F) (q : ℕ)
    (y : Fin q → τ → F) (b : τ), (∀ l, v (z l) ≤ v (z b)) → (∀ l ∈ Λ, z l ≠ 0) → ∀ I : Fin (q + 1) → τ,
    v (effective_nullstellensatz_projective.wronskian_determinant_effective_nullstellensatz_projective z y I) / (∏ t, v (if I t ∈ Λ then z (I t) else z b)) * v (z b) ^ (q + 1) ≤
      ⨆ p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ), v (weighted_minor_determinant Λ z (Fin.cons z y) p.1 p.2)

def absolute_value_product_bounds : Prop :=
  homogeneity_property_main_development → linear_independent_determinant_nonzero → linear_substitution_property → zero_equivalence_property → siegel_lemma_style_bound → determinant_product_formulas →
    homogeneous_submodule_coefficient_map → general_determinant_power_formula → determinant_absolute_value_bound_main_development_3 → product_gauss_norm_bound → gauss_norm_bounds → resultant_gauss_norm_bound → auxiliary_inequality_statement

end bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development
