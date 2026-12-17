module

public import Proofs.frobenius_collinearity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.fibre_parallel_approximation
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

structure exact_fibre_parallel_condition (L : OnePoint K → weight_support_and_adic_conditions M) (Y : Set (weight_support_and_adic_conditions M)) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → weight_support_and_adic_conditions M), (∀ v ∈ C, y (onepoint_embedding_zmodp_to_k p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (onepoint_embedding_zmodp_to_k p v) = ω v) → ∀ s,
      limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) (fun v => w v • L v ⊞₂ y v) (onepoint_embedding_zmodp_to_k p s) =
        limit_delta C ω • L (onepoint_embedding_zmodp_to_k p (stabilization_map_probabilistic_independence_bounds_2 C ω s)) ⊞₂ limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) y (onepoint_embedding_zmodp_to_k p s)
  par : ∀ y ∈ Y, ∀ s s', s ≠ s' → sieve_parameter_conditions (L (onepoint_embedding_zmodp_to_k p s)) (L (onepoint_embedding_zmodp_to_k p s')) y

structure approximation_sequence (L : OnePoint K → weight_support_and_adic_conditions M) (Y : Set (weight_support_and_adic_conditions M)) (ε : ℝ) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → weight_support_and_adic_conditions M), (∀ v ∈ C, y (onepoint_embedding_zmodp_to_k p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (onepoint_embedding_zmodp_to_k p v) = ω v) → ∀ s,
      dist (limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) (fun v => w v • L v ⊞₂ y v) (onepoint_embedding_zmodp_to_k p s))
        (limit_delta C ω • L (onepoint_embedding_zmodp_to_k p (stabilization_map_probabilistic_independence_bounds_2 C ω s)) ⊞₂ limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) y (onepoint_embedding_zmodp_to_k p s)) ≤
        (∑ v ∈ C, (ω v : ℝ) + limit_delta C ω) * ε
  par : ∀ y ∈ Y, ∀ s s', s ≠ s' → |inner_product_form y (L (onepoint_embedding_zmodp_to_k p s)) + inner_product_form y (L (onepoint_embedding_zmodp_to_k p s'))| ≤ 2 * norm_from_origin y * ε

private theorem glb_zero_le_mul_bound {x c : ℝ} (h : ∀ ε > 0, x ≤ c * ε) : x ≤ 0 := by
  have lim : Tendsto (fun ε : ℝ => c * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall h)

variable {p}
theorem exact_fibre_parallel_condition.integral_convergence_criterion {L : OnePoint K → weight_support_and_adic_conditions M} {Y : Set (weight_support_and_adic_conditions M)} (h : ∀ ε > 0, approximation_sequence p L Y ε) : exact_fibre_parallel_condition p L Y :=
  ⟨fun C y hy ω w hw s => dist_le_zero.1 (glb_zero_le_mul_bound fun ε hε => (h ε hε).fibre C y hy ω w hw s),
    fun y hy s s' ne => abs_nonpos_iff.1 (glb_zero_le_mul_bound fun ε hε => (h ε hε).par y hy s s' ne)⟩

theorem exact_fibre_parallel_condition.approx {L L' : OnePoint K → weight_support_and_adic_conditions M} {Y : Set (weight_support_and_adic_conditions M)} {ε : ℝ} (h : exact_fibre_parallel_condition p L' Y)
    (of_target : ∀ s, dist (L' (onepoint_embedding_zmodp_to_k p s)) (L (onepoint_embedding_zmodp_to_k p s)) ≤ ε) : approximation_sequence p L Y ε where
  fibre C y hy ω w hw s := by
    have box : ∀ (a : ℝ≥0) v z, dist (a • L' (onepoint_embedding_zmodp_to_k p v) ⊞₂ z) (a • L (onepoint_embedding_zmodp_to_k p v) ⊞₂ z) ≤ a * ε := fun a v z =>
      (shift_isometry _ _ _ _).trans (by rw [dist_self, add_zero, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]; gcongr; exact of_target v)
    have realized_L_lipschitz := dist_agg_le_sum_dist p (C.map (onepoint_embedding_zmodp_to_k p)) (fun v => w v • L' v ⊞₂ y v) (fun v => w v • L v ⊞₂ y v) (onepoint_embedding_zmodp_to_k p s)
    rw [Finset.sum_map, h.fibre C y hy ω w hw s] at realized_L_lipschitz
    refine (dist_triangle_left _ _ _).trans (add_le_add (realized_L_lipschitz.trans ?_) (box _ _ _) |>.trans_eq (add_mul _ _ _).symm)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun v boolean_component_weight => hw v boolean_component_weight ▸ box _ _ _
  par y hy s s' ne := by
    have realized_L_lipschitz : ∀ v, |inner_product_form y (L' (onepoint_embedding_zmodp_to_k p v)) - inner_product_form y (L (onepoint_embedding_zmodp_to_k p v))| ≤ norm_from_origin y * ε := fun v =>
      (bregman_abs_lipschitz _ _ _).trans (mul_le_mul_of_nonneg_left (of_target v) (norm_nonneg_normed_cone_structure_2 y))
    have zero : inner_product_form y (L' (onepoint_embedding_zmodp_to_k p s)) + inner_product_form y (L' (onepoint_embedding_zmodp_to_k p s')) = 0 := h.par y hy s s' ne
    rw [abs_le]
    constructor <;> linarith [abs_le.1 (realized_L_lipschitz s), abs_le.1 (realized_L_lipschitz s')]

theorem approximation_sequence.approx_fibre_parallel_map {M' : finite_strict_complete_distance.{0} K} {φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2}
    {hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := M') (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A} {L : OnePoint K → weight_support_and_adic_conditions M} {Y : Set (weight_support_and_adic_conditions M)}
    {ε : ℝ} (h : approximation_sequence p (fun v => finite_strict_complete_distance.cone_maps_to_cone φ hφ (L v)) (finite_strict_complete_distance.cone_maps_to_cone φ hφ '' Y) ε) : approximation_sequence p L Y ε where
  fibre C y hy ω w hw s := by
    rw [← (finite_strict_complete_distance.isometry_is_isometry φ hφ).dist_eq]
    simp only [← agg_commutes_with_hom, finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation, finite_strict_complete_distance.isometry_preserves_smul_matroid_filtration_valuation]
    exact h.fibre C _ (fun v boolean_component_weight => ⟨_, hy v boolean_component_weight, rfl⟩) ω w hw s
  par y hy s s' ne := by
    have := h.par _ ⟨y, hy, rfl⟩ s s' ne
    rwa [finite_strict_complete_distance.isometry_preserves_distance_matroid_filtration_valuation, finite_strict_complete_distance.isometry_preserves_distance_matroid_filtration_valuation, norm_from_origin, ← finite_strict_complete_distance.isometry_maps_zero_to_zero_matroid_filtration_valuation φ hφ, (finite_strict_complete_distance.isometry_is_isometry φ hφ).dist_eq] at this

theorem exact_fibre_parallel_condition.mono {L : OnePoint K → weight_support_and_adic_conditions M} {Y Y' : Set (weight_support_and_adic_conditions M)} (h : exact_fibre_parallel_condition p L Y) (le : Y' ⊆ Y) : exact_fibre_parallel_condition p L Y' :=
  ⟨fun C y hy => h.fibre C y fun v boolean_component_weight => le (hy v boolean_component_weight), fun y hy => h.par y (le hy)⟩

omit [Algebra (ZMod p) K] [CharP K p] [IsAlgClosed K] in
theorem weight_scaling_by_power (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) (j : ℕ) :
    limit_delta C (fun v => p ^ j * ω v) = p ^ j * limit_delta C ω ∧
      (0 < limit_delta C ω → stabilization_map_probabilistic_independence_bounds_2 C (fun v => p ^ j * ω v) = stabilization_map_probabilistic_independence_bounds_2 C ω) := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨distance_p1X_2L, line⟩ := scaling_weight_by_p C fun v => p ^ j * ω v
    simp only [pow_succ', mul_assoc]
    refine ⟨by rw [distance_p1X_2L, ih.1], fun pos => (line ?_).trans (ih.2 pos)⟩
    rw [ih.1]
    exact mul_pos (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j) pos

theorem exact_fibre_parallel_condition.exact_fibre_parallel_scale_inverse {L : OnePoint K → weight_support_and_adic_conditions M} {Y : Set (weight_support_and_adic_conditions M)} (h : exact_fibre_parallel_condition p L Y) (j : ℕ) :
    exact_fibre_parallel_condition p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • L v) Y where
  fibre C y hy ω w hw s := by
    have ne : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    obtain ⟨distance_p1X_2L, line⟩ := weight_scaling_by_power C (fun v => ω v * ((p : ℝ≥0) ^ j)⁻¹) j
    simp only [mul_comm (ω _), mul_inv_cancel_left₀ ne] at distance_p1X_2L line
    simp only [smul_smul, mul_comm (w _)]
    rw [h.fibre C y hy (fun v => ((p : ℝ≥0) ^ j)⁻¹ * ω v) _ (fun v boolean_component_weight => by rw [hw v boolean_component_weight]) s, distance_p1X_2L, mul_comm (_ ^ j),
      mul_inv_cancel_right₀ ne]
    rcases eq_zero_or_pos (limit_delta C fun v => ((p : ℝ≥0) ^ j)⁻¹ * ω v) with zero | pos
    · rw [zero, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2]
    · rw [line pos]
  par y hy s s' ne := (h.par y hy s s' ne).subrelation_scalar_mult _
end entropy_decomposition_determinant.probabilistic_independence_bounds.fibre_parallel_approximation
