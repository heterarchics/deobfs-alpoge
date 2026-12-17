import Proofs.dual_annihilator_rank

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.extended_hypotheses_spectral_sl2_analytic_3
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace monotone_in_data

variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem weight_monotone_finset {T T' : Finset ι} (h : T ⊆ T') (l : ι) : indicator_function_graded_ideal_witt_constructions T l ≤ indicator_function_graded_ideal_witt_constructions T' l := by
  unfold indicator_function_graded_ideal_witt_constructions
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [DecidableEq ι] in
theorem height_monotone_weights {dep : ι → ℕ} {y : valuation_ring_structure p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    comap_submodule_graded_ideal_witt_constructions dep K y ω θ ≤ comap_submodule_graded_ideal_witt_constructions dep K y ω' θ :=
  fun _ hQ => mem_open_superlevel_iff.2 fun a ha => lt_of_lt_of_le (mem_open_superlevel_iff.1 hQ a ha) (weighted_sum_monotone_in_weights h a)

theorem coeff_agreement_invariant [Fintype ι] {dep : ι → ℕ} {y y' : valuation_ring_structure p ι K} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) :
    comap_submodule_graded_ideal_witt_constructions dep K y (indicator_function_graded_ideal_witt_constructions T) θ = comap_submodule_graded_ideal_witt_constructions dep K y' (indicator_function_graded_ideal_witt_constructions T) θ := by
  refine ideal_eq_under_truncation_agreement fun l hl => variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun i hi => h l ?_ i hi
  by_contra h'
  exact hl (by simp [indicator_function_graded_ideal_witt_constructions, h'])

end monotone_in_data

open monotone_in_data in
theorem comap_submodule_monotone_in_data : monotone_in_data := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [coeff_agreement_invariant h]
  exact height_monotone_weights (weight_monotone_finset hT)

end bounded_height_framework_2.algebraic_number_theory_minkowski.extended_hypotheses_spectral_sl2_analytic_3
