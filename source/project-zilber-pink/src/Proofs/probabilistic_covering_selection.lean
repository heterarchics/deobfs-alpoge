module

public import Proofs.approx_homomorphism_existence
public import Proofs.step_function_translation_bound
public import Proofs.complementary_subtower_exists
public import Proofs.tower_sum_decomposition
import Proofs.teichmuller_approximation_2
import Proofs.fibre_parallel_approximation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations Matrix
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

theorem separated_section_structure.exists_extension_of_S {L : OnePoint K → filtration_structure_filtration_weight_decomposition M} (hL : separated_section_structure p L) (ha : vanishing_on_special_points p L)
    (j : ℕ) : ∃ S : sl2f_structure M, (∀ y, triple_collinearity L y → ∀ a, S.filter_structure_shift_lift_convexity (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.sl2f_apply_one_point (proportional_entries_from p s)) (L (proportional_entries_from p s)) ≤ 3 / 2 * √M.lift_sum_formula / p ^ j :=
  fibre_parallel_approximation.exists_extension_of_S p hL ha j

private theorem one_point_covering_selection {L : OnePoint K → filtration_structure_filtration_weight_decomposition M} (hL : separated_section_structure p L) (ha : vanishing_on_special_points p L) :
    fibre_parallel_approximation.exact_fibre_parallel_condition p L {y | triple_collinearity L y} := by
  refine fibre_parallel_approximation.exact_fibre_parallel_condition.approx_implies_limit fun ε hε => ?_
  have lim : Tendsto (fun j : ℕ => (3 / 2 * √M.lift_sum_formula / p ^ j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))
  obtain ⟨j, hj⟩ := (lim.eventually (eventually_le_nhds hε)).exists
  obtain ⟨S, u_range_countable, Z_satisfies_relation⟩ := separated_section_structure.exists_extension_of_S p hL ha j
  have sl2f_apply_one_point : fibre_parallel_approximation.exact_fibre_parallel_condition p S.sl2f_apply_one_point {y | triple_collinearity L y} := ⟨fun C y hy ω w hw s =>
    S.P_equals_G_nonzero_q p C y (fun v boolean_component_weight => u_range_countable _ (hy v boolean_component_weight)) ω w hw s, fun y hy _ _ ne =>
    have h := (proportional_entries_from p).injective.ne ne
    (S.distinct_images_are_related h).witness_equivalence_under_condition.1 fun a => S.relation_holds_relative_to_subspace (u_range_countable y hy a) h⟩
  exact (sl2f_apply_one_point.p_laplacian_invariant_under_inverse_power_scaling j).approx fun s => (Z_satisfies_relation s).trans hj

theorem weighted_sum_decomposition_probabilistic_independence_bounds_3 (hM : M.lift_sum_formula = 1) {L : OnePoint K → filtration_structure_filtration_weight_decomposition M} (hL : separated_section_structure p L)
    (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → filtration_structure_filtration_weight_decomposition M) (hy : ∀ v ∈ C, triple_collinearity L (y (proportional_entries_from p v)))
    (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (proportional_entries_from p v) = ω v)
    (s : OnePoint (ZMod p)) :
    limit_of_frobenius_twists p (C.map (proportional_entries_from p)) (fun v => w v • L v ⊞₂ y v) (proportional_entries_from p s) =
      limiting_density C ω • L (proportional_entries_from p (stabilization_map_probabilistic_independence_bounds_3 C ω s)) ⊞₂ limit_of_frobenius_twists p (C.map (proportional_entries_from p)) y (proportional_entries_from p s) := by
  refine (fibre_parallel_approximation.exact_fibre_parallel_condition.approx_implies_limit (Y := {y | triple_collinearity L y}) fun ε hε => ?_).fibre C y hy ω w hw s
  obtain ⟨M', φ, hφ, L', hL', ha', Z_satisfies_relation, phi_from_scaled⟩ := separated_section_structure.approximation_existence_with_homomorphism p hM hL hε
  refine fibre_parallel_approximation.approximation_sequence.voltage_transfer_preserves_p_laplacian_condition (φ := φ) (hφ := hφ) <|
    ((one_point_covering_selection p hL' ha').mono ?_).approx Z_satisfies_relation
  rintro _ ⟨y, hy, rfl⟩; exact phi_from_scaled y hy

end entropy_decomposition_determinant.probabilistic_independence_bounds
