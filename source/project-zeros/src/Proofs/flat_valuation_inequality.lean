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

private theorem flat_val_continuous_composition (F : Flat) {Y : Type} [Fintype Y] (S : (Option V → Y) → ℚ)
    (y : V → euclidean_plane) :
    Continuous fun q => F.val (mk_problem_instance S (option_elim_p_y q y)) :=
  continuousOn_univ.1 ((convex_on_valuation F S y).continuousOn isOpen_univ)

private theorem lineMap_in_segment (o b : euclidean_plane) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : 0 < t) :
    AffineMap.lineMap o b s ∈ segment ℝ o (AffineMap.lineMap o b t) := by
  rw [segment_eq_image_lineMap]
  exact ⟨s / t, ⟨div_nonneg hs ht.le, div_le_one_of_le₀ hst ht.le⟩, by
    rw [AffineMap.lineMap_lineMap_right, div_mul_cancel₀ _ ht.ne']⟩

theorem flat_val_log_card_inequality_group_action_coloring_valuation_3 (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
    [MulAction G I] [MulAction.IsPretransitive G I] {T : (V → X) → ℚ} (h0 : T ≠ 0) {u : V}
    {c : X → I} (hG : row_op_closed_property G T u c) (y : V → euclidean_plane) (b : euclidean_plane) :
    F.val (mk_problem_instance T y) + (F.g (option_elim_p_y b y) - F.g y) * Real.log (Fintype.card I) ≤
      F.val (mk_problem_instance (conditional_rational_weight_group_action_coloring_valuation T u c) (option_elim_p_y b y)) := by
  have key := of_step_refinement
    (𝔲 := fun r => F.val (mk_problem_instance (conditional_rational_weight_group_action_coloring_valuation T u c) (option_elim_p_y (AffineMap.lineMap (y u) b r) y)))
    (h := fun r => F.g (option_elim_p_y (AffineMap.lineMap (y u) b r) y) * Real.log (Fintype.card I))
    ((flat_val_continuous_composition F _ y).comp AffineMap.lineMap_continuous)
    ((((flat_val_continuous_composition F _ y).div_const _).comp AffineMap.lineMap_continuous).mul
      continuous_const) fun η r hη hr hr1 => by
      have := nat_cast_shift F hG h0
        (lineMap_in_segment (y u) b (sub_nonneg.2 hr) (by linarith) (hη.trans_le hr))
        (lineMap_in_segment (y u) b (by linarith) (le_add_of_nonneg_right hη.le)
          (by linarith))
        (by simp [AffineMap.lineMap_apply_module]; module)
      linarith
  have hr : Set.range (option_elim_p_y (y u) y) = Set.range y := by
    ext; constructor
    · rintro ⟨_ | v, rfl⟩ <;> exact ⟨_, rfl⟩
    · exact fun ⟨v, h⟩ => ⟨some v, h⟩
  simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, F.entropy_range_equal hr] at key
  linarith [val_monotone_substitution T u c F.tovaluation_class_entropy_decomposition_determinant_3 y]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.group_action_coloring_valuation
