module
public import Proofs.zmod_tuple_bijections

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.extension_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem entropy_dual_neg {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (X₀ : product_finite_type → lifted_state 𝓔 N) (D : product_finite_type → (is_norm_on_R2 κ m → ZMod N₁))
    (h : uniform_random_variable (fun o => (X₀ o, D o))) :
    ∃ B' : product_finite_type → ultrametric_germ_davenport (κ := κ) Q, uniform_random_variable (fun o => (X₀ o, D o, B' o)) := by
  obtain ⟨E, hE, hind⟩ := exists_independent_rename (ultrametric_germ_davenport (κ := κ) Q) h.1
  have hP : uniform_random_variable (shifted_pair (fun o => (X₀ o, D o)) E) := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨h, hE, hind.symm⟩
  exact ⟨E, indep_equiv_map hP (Equiv.prodAssoc _ _ _)⟩

end spectral_character_approximation.Filter.extension_existence
