module

public import Proofs.ultrafilter_approximation_limit
public import Proofs.coprime_approximation_distance
import Proofs.localized_congruence_translates
import Proofs.kernel_lipschitz_approximation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

namespace main_structure_measure_minkowski_constructions
variable {R : ultrafilter_growth_data} {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c) {σ : Type} [Fintype σ]

theorem approximation_bound_existence_fiber_weighted_sums_and_approximation {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) (o : σ → Fin R.n)
    {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.weight_function_sieve_bilinear_intersection_axioms (z α))
    {ε : ℝ} (hε : 0 < ε) : ∃ τ : W.tocone_framework.geometric_data, τ.bound ≤ ε ∧
      ∀ x, fin_sum_inclusion x (W.K Z (indicator_offset_lift o t)) - ε * p_adic_norm_formula x ≤ τ.power_param x := by
  set N := p_adic_norm_formula (W.K Z (indicator_offset_lift o t))
  have hN : 0 ≤ N := dist_nonneg
  obtain ⟨v, boolean_component_weight, h_weight_cond_3, h_exists_poly⟩ := shifted_lattice_and_kernel_approximation.small_positive_scalar_existence N (5 * (N + ε / 2)) (half_pos hε)
  obtain ⟨τ, hm, depth_dist_bound, hg⟩ := shifted_lattice_and_kernel_approximation.tower_cover_bound W h o ht (by positivity : 0 < ε / 4) boolean_component_weight
  have alg_hom_result := shifted_lattice_and_kernel_approximation.power_interpolation_inequality (Nat.cast_nonneg τ.m) boolean_component_weight hm
  refine ⟨τ, ?_, fun x => (hg x).trans' ?_⟩
  · rw [cone_framework.geometric_data.bound, depth_dist_bound]
    nlinarith [mul_le_mul_of_nonneg_right alg_hom_result (by positivity : 0 ≤ 5 * (N + ε / 2))]
  · nlinarith [mul_le_mul_of_nonneg_right h_weight_cond_3 (dist_nonneg : 0 ≤ p_adic_norm_formula x)]

theorem kernel_distance_inequality {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, 0 < t α ∧ t α ≤ R.weight_function_sieve_bilinear_intersection_axioms (z α))
    (x : W.X) : fin_sum_inclusion x (W.K Z (indicator_offset_lift o t)) ≤ W.D x := by
  have hx : 0 ≤ p_adic_norm_formula x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, hb, hg⟩ := W.approximation_bound_existence_fiber_weighted_sums_and_approximation h o ht (ε := δ / (2 * (p_adic_norm_formula x + 1))) (by positivity)
  have := W.defect_bound_inequality τ x
  have : δ / (2 * (p_adic_norm_formula x + 1)) * p_adic_norm_formula x ≤ δ / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  nlinarith [hg x, mul_le_mul_of_nonneg_right hb hx]

end main_structure_measure_minkowski_constructions
end entropy_decomposition_determinant.measure_minkowski_constructions
