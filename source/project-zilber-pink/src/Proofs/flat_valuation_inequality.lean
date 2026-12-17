module

public import Proofs.coloring_weight_symmetry
import Proofs.linear_increment_bounds
import Proofs.convex_valuation_bounds
import Proofs.logarithmic_gap_product_lift

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.group_action_coloring_valuation
variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]

private theorem continuous_flat_val_composition (F : Flat) {Y : Type} [Fintype Y] (S : (Option V → Y) → ℚ) (y : V → grid_pair) :
    Continuous fun q => F.val (approx_of_leq_R S (option_elim_p_y q y)) :=
  continuousOn_univ.1 ((convex_on_valuation F S y).continuousOn isOpen_univ)

private theorem line_map_point_in_segment (o b : grid_pair) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) :
    AffineMap.lineMap o b s ∈ segment ℝ o (AffineMap.lineMap o b t) := by
  rw [segment_eq_image_lineMap]
  refine ⟨s / t, ⟨by positivity, (div_le_one ht).2 hst⟩, ?_⟩
  rw [AffineMap.lineMap_lineMap_right]
  congr 1
  field_simp

theorem flat_val_log_card_inequality_group_action_coloring_valuation_2 (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [Nonempty I] [MulAction G I]
    [MulAction.IsPretransitive G I] {T : (V → X) → ℚ} (h0 : T ≠ 0) {u : V} {c : X → I} (hG : row_op_closed_property G T u c)
    (y : V → grid_pair) (b : grid_pair) :
    F.val (approx_of_leq_R T y) + (F.g (option_elim_p_y b y) - F.g y) * Real.log (Fintype.card I) ≤
      F.val (approx_of_leq_R (conditional_rational_weight_group_action_coloring_valuation T u c) (option_elim_p_y b y)) := by
  let pt : ℝ → grid_pair := AffineMap.lineMap (y u) b
  have existence_special_eigenvector : Continuous pt := AffineMap.lineMap_continuous
  have total := of_step_refinement (𝔲 := fun t => F.val (approx_of_leq_R (conditional_rational_weight_group_action_coloring_valuation T u c) (option_elim_p_y (pt t) y)))
    (h := fun t => F.g (option_elim_p_y (pt t) y) * Real.log (Fintype.card I)) ((continuous_flat_val_composition F _ y).comp existence_special_eigenvector)
    ((((continuous_flat_val_composition F _ y).comp existence_special_eigenvector).div_const _).mul_const _) fun η r hη hr h1 => by
      rw [← sub_mul]
      refine approximate_function F hG h0 (line_map_point_in_segment _ _ (by linarith) (by linarith) (by linarith))
        (line_map_point_in_segment _ _ (by linarith) (by linarith) (by linarith)) ?_
      simp only [pt, AffineMap.lineMap_apply_module]
      module
  have start : F.g (option_elim_p_y (y u) y) = F.g y := F.entropy_range_equal <| by
    ext q
    simpa [Option.exists] using fun h => ⟨u, h⟩
  have half_sum_def := val_monotone_substitution T u c F.tovaluation_class_entropy_decomposition_determinant_3 y
  simp only [pt, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, start] at total
  rw [sub_mul]
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.group_action_coloring_valuation
