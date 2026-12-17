module

public import Proofs.weighted_sum_tendsto
import Proofs.ultraproduct_structure_preservation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations Matrix
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem separated_frobenius_compatible.approximation_extension_with_distance_bound (hM : M.top_val = 1) {L : OnePoint K → weight_support_and_adic_conditions M} (hL : separated_frobenius_compatible p L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M' : finite_strict_complete_distance.{0} K) (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2)
      (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := M') (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A) (L' : OnePoint K → weight_support_and_adic_conditions M'),
      separated_frobenius_compatible p L' ∧ vanishing_on_special_points p L' ∧ (∀ s, dist (L' (onepoint_embedding_zmodp_to_k p s)) (finite_strict_complete_distance.cone_maps_to_cone φ hφ (L (onepoint_embedding_zmodp_to_k p s))) ≤ ε) ∧
      ∀ y, triple_collinearity L y → triple_collinearity L' (finite_strict_complete_distance.cone_maps_to_cone φ hφ y) := by
  have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨i₀, hi⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ one_lt)
  have small : ∀ n, one_point_lattice_measure_convolution.scale_factor p i₀ 0 - one_point_lattice_measure_convolution.scale_factor p i₀ n ≤ (⟨ε, hε.le⟩ : ℝ≥0) := fun n => by
    have : one_point_lattice_measure_convolution.scale_factor p i₀ 0 < ε := by simpa [one_point_lattice_measure_convolution.scale_factor] using hi
    exact (sub_le_self _ (one_point_lattice_measure_convolution.scale_factor_pos i₀ n).le).trans this.le
  obtain ⟨M', φ, hφ, L', indicator_invfun_surjective, vanishes_on_reals, of_target, eval_with_bound⟩ := one_point_lattice_measure_convolution.cone_covering_from_tower (𝒰 := hyperfilter ℕ)
    (fun n => (one_point_lattice_measure_convolution.measure_structure_exists hM hL i₀ n).some) small (fun n => ⟨_, mul_pos two_pos (one_point_lattice_measure_convolution.scale_factor_pos i₀ n),
      Nat.hyperfilter_le_atTop <| (eventually_ge_atTop n).mono fun _ =>
        one_point_lattice_measure_convolution.iterative_convolution_monotone_bound (fun j => (one_point_lattice_measure_convolution.scale_factor_pos i₀ j).le) (one_point_lattice_measure_convolution.scale_factor_halving i₀)⟩) hM
  exact ⟨M', φ, hφ, L', indicator_invfun_surjective, vanishes_on_reals, fun s => of_target _, eval_with_bound⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds
