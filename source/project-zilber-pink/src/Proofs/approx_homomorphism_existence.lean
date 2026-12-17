module

public import Proofs.tower_sum_decomposition
import Proofs.ultrapower_approximate_hom

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations Matrix
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

theorem separated_section_structure.approximation_existence_with_homomorphism (hM : M.lift_sum_formula = 1) {L : OnePoint K → filtration_structure_filtration_weight_decomposition M} (hL : separated_section_structure p L)
    {ε : ℝ} (hε : 0 < ε) : ∃ (M' : finite_strict_complete_distance.{0} K) (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := M') (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A) (L' : OnePoint K → filtration_structure_filtration_weight_decomposition M'),
      separated_section_structure p L' ∧ vanishing_on_special_points p L' ∧ (∀ s, dist (L' (proportional_entries_from p s)) (finite_strict_complete_distance.lift_filter_from_submodule φ hφ (L (proportional_entries_from p s))) ≤ ε) ∧
      ∀ y, triple_collinearity L y → triple_collinearity L' (finite_strict_complete_distance.lift_filter_from_submodule φ hφ y) := by
  obtain ⟨i₀, hi⟩ := exists_pow_lt_of_lt_one hε
    (inv_lt_one_of_one_lt₀ ((Nat.one_lt_cast (α := ℝ)).2 (Fact.out : p.Prime).one_lt))
  have w := one_point_lattice_measure_convolution.radius_sequence_positive (p := p) i₀
  have h0 : one_point_lattice_measure_convolution.scale_factor p i₀ 0 < ε := by simpa [one_point_lattice_measure_convolution.scale_factor, inv_pow] using hi
  obtain ⟨M', φ, hφ, L', h⟩ := one_point_lattice_measure_convolution.limit_exists_in_imC (𝒰 := hyperfilter ℕ) (ρ := ⟨ε, hε.le⟩)
    (fun n => (one_point_lattice_measure_convolution.lipschitz_structure_exists hM hL i₀ n).some) (fun n => show _ ≤ ε by linarith [w n])
    (fun n => ⟨_, mul_pos two_pos (w n), Eventually.filter_mono hyperfilter_le_cofinite <|
      Nat.cofinite_eq_atTop ▸ (eventually_ge_atTop n).mono fun _ =>
        one_point_lattice_measure_convolution.measure_bound_for_iterative_convolution_product (w · |>.le) (one_point_lattice_measure_convolution.radius_sequence_halving i₀)⟩) hM
  exact ⟨M', φ, hφ, L', h.1, h.2.1, fun _ => h.2.2.1 _, h.2.2.2⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds
