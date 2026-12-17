module

public import Proofs.piecewise_approximant
public import Proofs.discrepancy_weighted_sums
import Proofs.local_congruence_measure
import Proofs.kernel_lipschitz_approximation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

namespace main_structure_measure_minkowski_constructions
variable {R : ultrafilter_growth_data} {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c) {σ : Type} [Fintype σ]

theorem exists_approximation_bound_fiber_weighted_sums_and_approximation {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.weight_function_sieve_bilinear_intersection_axioms (z α))
    {ε : ℝ} (hε : 0 < ε) : ∃ τ : W.tocone_framework.geometric_data, τ.bound ≤ ε ∧
      ∀ x, inner_product_form x (W.K Z (lifted_indicator o t)) - ε * norm_from_origin x ≤ τ.modified_energy_functional x := by
  set M := norm_from_origin (W.K Z (lifted_indicator o t))
  have hM : 0 ≤ M := dist_nonneg
  obtain ⟨v, frame_derivative_formula, hv₁, hv₂⟩ := shifted_lattice_and_kernel_approximation.exists_small_positive_v_measure_minkowski_constructions M (5 * (M + 2 * (ε / 4))) (half_pos hε)
  obtain ⟨τ, count, depth_dist_bound, modified_energy_functional⟩ := shifted_lattice_and_kernel_approximation.dual_element_existence W h o ht (e := ε / 4) (by positivity) frame_derivative_formula
  refine ⟨τ, ?_, fun x => le_trans ?_ (modified_energy_functional x)⟩
  · calc τ.bound = 5 * (M + 2 * (ε / 4)) * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) := by
          rw [cone_framework.geometric_data.bound, depth_dist_bound]
          ring
      _ ≤ 5 * (M + 2 * (ε / 4)) * v ^ (1 / 4 : ℝ) := by
          gcongr 5 * _ * ?_
          exact shifted_lattice_and_kernel_approximation.power_inequality_m_v τ.m.cast_nonneg frame_derivative_formula count
      _ ≤ ε := by linarith
  · gcongr
    linarith

theorem height_le_distance_bound {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.weight_function_sieve_bilinear_intersection_axioms (z α))
    (x : W.X) : inner_product_form x (W.K Z (lifted_indicator o t)) ≤ W.D x := by
  have hx : 0 ≤ norm_from_origin x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, bound, modified_energy_functional⟩ := W.exists_approximation_bound_fiber_weighted_sums_and_approximation h o ht (ε := δ / (2 * norm_from_origin x + 1)) (by positivity)
  have small : δ / (2 * norm_from_origin x + 1) * (2 * norm_from_origin x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.defect_bound_inequality τ x, modified_energy_functional x, mul_le_mul_of_nonneg_right bound hx]

end main_structure_measure_minkowski_constructions
end entropy_decomposition_determinant.measure_minkowski_constructions
