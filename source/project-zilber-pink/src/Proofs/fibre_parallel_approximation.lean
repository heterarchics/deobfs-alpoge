module
public import Proofs.separated_section

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.fibre_parallel_approximation
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

structure exact_fibre_parallel_condition (L : OnePoint K → filtration_structure_filtration_weight_decomposition M) (Y : Set (filtration_structure_filtration_weight_decomposition M)) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → filtration_structure_filtration_weight_decomposition M), (∀ v ∈ C, y (proportional_entries_from p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (proportional_entries_from p v) = ω v) → ∀ s,
      limit_of_frobenius_twists p (C.map (proportional_entries_from p)) (fun v => w v • L v ⊞₂ y v) (proportional_entries_from p s) =
        limiting_density C ω • L (proportional_entries_from p (stabilization_map_probabilistic_independence_bounds_3 C ω s)) ⊞₂ limit_of_frobenius_twists p (C.map (proportional_entries_from p)) y (proportional_entries_from p s)
  par : ∀ y ∈ Y, ∀ s s', s ≠ s' → valid_params_probabilistic_independence_bounds (L (proportional_entries_from p s)) (L (proportional_entries_from p s')) y

structure approximation_sequence (L : OnePoint K → filtration_structure_filtration_weight_decomposition M) (Y : Set (filtration_structure_filtration_weight_decomposition M)) (ε : ℝ) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → filtration_structure_filtration_weight_decomposition M), (∀ v ∈ C, y (proportional_entries_from p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (proportional_entries_from p v) = ω v) → ∀ s,
      dist (limit_of_frobenius_twists p (C.map (proportional_entries_from p)) (fun v => w v • L v ⊞₂ y v) (proportional_entries_from p s))
        (limiting_density C ω • L (proportional_entries_from p (stabilization_map_probabilistic_independence_bounds_3 C ω s)) ⊞₂ limit_of_frobenius_twists p (C.map (proportional_entries_from p)) y (proportional_entries_from p s)) ≤
        (∑ v ∈ C, (ω v : ℝ) + limiting_density C ω) * ε
  par : ∀ y ∈ Y, ∀ s s', s ≠ s' → |fin_sum_inclusion y (L (proportional_entries_from p s)) + fin_sum_inclusion y (L (proportional_entries_from p s'))| ≤ 2 * p_adic_norm_formula y * ε

variable {p}

private theorem nonpos_from_epsilon_bound {x c : ℝ} (h : ∀ ε > 0, x ≤ c * ε) : x ≤ 0 :=
  ge_of_tendsto (((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun ε hε => h ε hε)

theorem exact_fibre_parallel_condition.approx_implies_limit {L : OnePoint K → filtration_structure_filtration_weight_decomposition M} {Y : Set (filtration_structure_filtration_weight_decomposition M)} (h : ∀ ε > 0, approximation_sequence p L Y ε) : exact_fibre_parallel_condition p L Y :=
  ⟨fun C y hy ω w hw s => dist_le_zero.1 (nonpos_from_epsilon_bound fun ε hε => (h ε hε).fibre C y hy ω w hw s),
    fun y hy s s' hs => abs_nonpos_iff.1 (nonpos_from_epsilon_bound fun ε hε => (h ε hε).par y hy s s' hs)⟩

theorem exact_fibre_parallel_condition.approx {L L' : OnePoint K → filtration_structure_filtration_weight_decomposition M} {Y : Set (filtration_structure_filtration_weight_decomposition M)} {ε : ℝ} (h : exact_fibre_parallel_condition p L' Y)
    (Z_satisfies_relation : ∀ s, dist (L' (proportional_entries_from p s)) (L (proportional_entries_from p s)) ≤ ε) : approximation_sequence p L Y ε := by
  have step (a : ℝ≥0) z t : dist (a • L' (proportional_entries_from p t) ⊞₂ z) (a • L (proportional_entries_from p t) ⊞₂ z) ≤ a * ε := by
    refine (normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra _ z _ z).trans ?_
    rw [dist_self, add_zero, normed_smul_metric_space.dist_smul_nnreal]
    gcongr
    exact Z_satisfies_relation t
  refine ⟨fun C y hy ω w hw s => ?_, fun y hy s s' hs => ?_⟩
  · rw [add_mul]
    refine (dist_triangle_left _ _ (limit_of_frobenius_twists p (C.map (proportional_entries_from p)) (fun v => w v • L' v ⊞₂ y v) (proportional_entries_from p s))).trans
      (add_le_add ((sum_dist_le_sum_dist p _ _ _ _).trans ?_) ?_)
    · rw [Finset.sum_map, Finset.sum_mul]
      gcongr with v boolean_component_weight
      simpa [hw v boolean_component_weight] using step _ _ v
    · rw [h.fibre C y hy ω w hw s]
      exact step _ _ _
  · have a t : |fin_sum_inclusion y (L' (proportional_entries_from p t)) - fin_sum_inclusion y (L (proportional_entries_from p t))| ≤ p_adic_norm_formula y * ε :=
      (cross_inner_product_approx _ _ _).trans (mul_le_mul_of_nonneg_left (Z_satisfies_relation t) (norm_nonneg_normed_cone_structure_3 y))
    have e : _ + _ = (0 : ℝ) := h.par y hy s s' hs
    rw [abs_le]
    constructor <;> linarith [abs_le.1 (a s), abs_le.1 (a s')]

theorem approximation_sequence.voltage_transfer_preserves_p_laplacian_condition {M' : finite_strict_complete_distance.{0} K} {φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4}
    {hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := M') (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A} {L : OnePoint K → filtration_structure_filtration_weight_decomposition M} {Y : Set (filtration_structure_filtration_weight_decomposition M)}
    {ε : ℝ} (h : approximation_sequence p (fun v => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (L v)) (finite_strict_complete_distance.lift_filter_from_submodule φ hφ '' Y) ε) : approximation_sequence p L Y ε := by
  have iso := finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation φ hφ
  have hn y : p_adic_norm_formula (finite_strict_complete_distance.lift_filter_from_submodule φ hφ y) = p_adic_norm_formula y := by
    simpa [p_adic_norm_formula, finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation] using iso.dist_eq y 0
  refine ⟨fun C y hy ω w hw s => ?_, fun y hy s s' hs => ?_⟩
  · simpa only [← finite_strict_complete_distance.map_preserves_smul, ← finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation, commorphism_preserves_weighted_sum, iso.dist_eq] using
      h.fibre C (fun v => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (y v)) (fun v boolean_component_weight => ⟨_, hy v boolean_component_weight, rfl⟩) ω w hw s
  · simpa only [finite_strict_complete_distance.map_preserves_distance_matroid_filtration_valuation, hn] using h.par _ ⟨y, hy, rfl⟩ s s' hs

theorem exact_fibre_parallel_condition.mono {L : OnePoint K → filtration_structure_filtration_weight_decomposition M} {Y Y' : Set (filtration_structure_filtration_weight_decomposition M)} (h : exact_fibre_parallel_condition p L Y) (le : Y' ⊆ Y) : exact_fibre_parallel_condition p L Y' :=
  ⟨fun C y hy => h.fibre C y fun v boolean_component_weight => le (hy v boolean_component_weight), fun y hy => h.par y (le hy)⟩

omit [Algebra (ZMod p) K] [CharP K p] [IsAlgClosed K] in
theorem weighted_sum_scaling_by_power_of_p (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) (j : ℕ) :
    limiting_density C (fun v => p ^ j * ω v) = p ^ j * limiting_density C ω ∧
      (0 < limiting_density C ω → stabilization_map_probabilistic_independence_bounds_3 C (fun v => p ^ j * ω v) = stabilization_map_probabilistic_independence_bounds_3 C ω) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := (Fact.out : p.Prime).pos
    simp only [pow_succ', mul_assoc]
    obtain ⟨m₁, m₂⟩ := density_scaling (p := p) C fun v => (p : ℝ≥0) ^ j * ω v
    refine ⟨by rw [m₁, ih.1], fun pos => ?_⟩
    rw [m₂ (ih.1 ▸ by positivity), ih.2 pos]

theorem exact_fibre_parallel_condition.p_laplacian_invariant_under_inverse_power_scaling {L : OnePoint K → filtration_structure_filtration_weight_decomposition M} {Y : Set (filtration_structure_filtration_weight_decomposition M)} (h : exact_fibre_parallel_condition p L Y) (j : ℕ) :
    exact_fibre_parallel_condition p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • L v) Y := by
  set c : ℝ≥0 := ((p : ℝ≥0) ^ j)⁻¹
  have hp : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  refine ⟨fun C y hy ω w hw s => ?_, fun y hy s s' hs => (h.par y hy s s' hs).relation_smul_left c⟩
  obtain ⟨d, f⟩ := weighted_sum_scaling_by_power_of_p (p := p) C (fun v => c * ω v) j
  rw [show (fun v => (p : ℝ≥0) ^ j * (c * ω v)) = ω from funext fun v => mul_inv_cancel_left₀ hp _] at d f
  simp only [smul_smul]
  rw [h.fibre C y hy (fun v => c * ω v) (fun v => w v * c) (fun v boolean_component_weight => by rw [hw v boolean_component_weight, mul_comm]) s]
  rcases eq_zero_or_pos (limiting_density C fun v => c * ω v) with z | pos
  · simp [z, d]
  · rw [d, f pos, mul_right_comm, mul_inv_cancel₀ hp, one_mul]
end entropy_decomposition_determinant.probabilistic_independence_bounds.fibre_parallel_approximation
