import Proofs.congruence_monotonicity
import Proofs.weighted_degree_components

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

omit [Fintype ι] in
theorem weight_monotone_finset {T T' : Finset ι} (h : T ⊆ T') (l : ι) : coefficients_small_mod_p T l ≤ coefficients_small_mod_p T' l := by
  unfold coefficients_small_mod_p
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [Fintype ι] [DecidableEq ι] in
theorem height_monotone_weights {dep : ι → ℕ} {y : triplet_structure p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    comap_submodule_graded_ideal_witt_constructions dep K y ω θ ≤ comap_submodule_graded_ideal_witt_constructions dep K y ω' θ :=
  fun _ hQ => mem_open_superlevel_iff.2 fun a ha => lt_of_lt_of_le (mem_open_superlevel_iff.1 hQ a ha) (valuation_ring_monotone_in_bound h a)

theorem height_congr_mod_pow [CharP K p] {dep : ι → ℕ} {y y' : ι → ℤ} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) :
    comap_submodule_graded_ideal_witt_constructions dep K (int_to_witt_vector p K y) (coefficients_small_mod_p T) θ = comap_submodule_graded_ideal_witt_constructions dep K (int_to_witt_vector p K y') (coefficients_small_mod_p T) θ := by
  refine weighted_ideal_truncation_eq fun l hl => truncate_congr_graded_ideal_witt_constructions ?_
  have hT : l ∈ T := by
    by_contra h'
    exact hl (by simp [coefficients_small_mod_p, h'])
  exact h l hT
end

theorem congruence_monotonicity_bound_holds : congruence_monotonicity_bound := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [height_congr_mod_pow h]
  exact height_monotone_weights (weight_monotone_finset hT)

end bounded_height_framework.hilbert_nullstellensatz_core
