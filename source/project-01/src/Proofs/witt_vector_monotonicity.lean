import Proofs.witt_vector_ideal_shift

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra perturbed_point)

namespace weighted_bound_monotonicity

private theorem antitone_in_t_weighted_bound_monotonicity_2 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {t t' : ℝ} (h : t' ≤ t) :
    weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K 1 t ≤ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K 1 t' :=
  restrictSupport_mono K fun _ ha => le_trans h ha

private theorem monotone_in_k_weighted_bound_monotonicity_2 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {k k' : ℝ} (h : k ≤ k') :
    weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 k ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 k' :=
  restrictSupport_mono K fun _ ha => le_trans ha h

private theorem monotone_in_t_k (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {ι κ : Type}
    {t t' : ℝ} {k k' : ℕ} (ht : t' ≤ t) (hk : k ≤ k') (r : valuation_ring_structure p κ (local_chart_data_theta_series_lie_algebra K n ι)) :
    perturbed_point p K n t k r ≤ perturbed_point p K n t' k' r :=
  Submodule.map_mono (inf_le_inf (antitone_in_t_weighted_bound_monotonicity_2 ht) (monotone_in_k_weighted_bound_monotonicity_2 (by exact_mod_cast hk)))

end weighted_bound_monotonicity

open weighted_bound_monotonicity in
theorem witt_vector_monotone_threshold_holds : weighted_bound_monotonicity := by
  intro p _ m K σ ν _ _ _ _ ρ θ θ' k k' Q hθ hk ⟨E, hE, hQ⟩
  exact ⟨E, hE.trans hk, mul_le_mul' (monotone_in_t_k p K (m + 1) (by exact_mod_cast hθ) hk _)
    (monotone_in_k_weighted_bound_monotonicity_2 (by exact_mod_cast hk)) hQ⟩

end bounded_height_framework_2.witt_vector_valuation_filtration
