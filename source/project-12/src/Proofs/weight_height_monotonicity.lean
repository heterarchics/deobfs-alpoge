import Proofs.congruence_monotonicity
import Proofs.graded_ideal_witt_constructions

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

omit [Fintype ι] in
theorem weight_monotone_finset {T T' : Finset ι} (h : T ⊆ T') (l : ι) : indicator_function_graded_ideal_witt_constructions T l ≤ indicator_function_graded_ideal_witt_constructions T' l := by
  unfold indicator_function_graded_ideal_witt_constructions
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [Fintype ι] [DecidableEq ι] in
theorem height_monotone_weights {dep : ι → ℕ} {y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    comap_submodule_graded_ideal_witt_constructions dep K y ω θ ≤ comap_submodule_graded_ideal_witt_constructions dep K y ω' θ :=
  fun _ hQ => mem_open_superlevel_iff.2 fun a ha => lt_of_lt_of_le (mem_open_superlevel_iff.1 hQ a ha) (weighted_sum_monotone_in_weights h a)

theorem height_congr_mod_pow [CharP K p] {dep : ι → ℕ} {y y' : ι → ℤ} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) :
    comap_submodule_graded_ideal_witt_constructions dep K (int_to_witt_vector p K y) (indicator_function_graded_ideal_witt_constructions T) θ = comap_submodule_graded_ideal_witt_constructions dep K (int_to_witt_vector p K y') (indicator_function_graded_ideal_witt_constructions T) θ := by
  refine ideal_eq_under_truncation_agreement fun l hl => truncate_teichmuller_congr ?_
  have hT : l ∈ T := by
    by_contra h'
    exact hl (by simp [indicator_function_graded_ideal_witt_constructions, h'])
  exact h l hT
end

theorem congruence_monotonicity_bound_holds : congruence_monotonicity_bound := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [height_congr_mod_pow h]
  exact height_monotone_weights (weight_monotone_finset hT)

end bounded_height_framework.hilbert_nullstellensatz_core
