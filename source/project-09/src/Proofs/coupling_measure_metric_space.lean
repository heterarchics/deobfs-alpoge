module

public import Proofs.shift_admissible_entropy
import Proofs.coupling_measure_entropy

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace shift_admissible_point
variable {L : Type*} [Lattice L] [shifted_valued_lattice L]
theorem self_pairing_zero (F : shift_admissible_point L) : symmetric_distance_coupling_measure_entropy F F = 0 := le_antisymm (by
  simpa using norm_bound_from_approx le_rfl (distance_zero_at_origin F le_rfl) (distance_zero_at_origin F le_rfl))
  (distance_nonneg_coupling_measure_entropy F F)
theorem pairing_antisymmetric_coupling_measure_entropy (F G : shift_admissible_point L) : symmetric_distance_coupling_measure_entropy F G = symmetric_distance_coupling_measure_entropy G F := by simp only [symmetric_distance_coupling_measure_entropy, add_comm]
private theorem pairing_nonpositive_implies_equal {F G : shift_admissible_point L} (h : symmetric_distance_coupling_measure_entropy F G ≤ 0) : F = G :=
  shift_admissible_point.ext (valued_lattice.eq_of_rel_sum_zero (le_antisymm
    ((distance_bound_by_norm F G).trans (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h)) (valued_lattice.symmetric_rel_nonneg _ _)))
theorem dist_triangle_inequality_coupling_measure_entropy_2 (F G H : shift_admissible_point L) : symmetric_distance_coupling_measure_entropy F H ≤ symmetric_distance_coupling_measure_entropy F G + symmetric_distance_coupling_measure_entropy G H := by
  rcases le_or_gt (symmetric_distance_coupling_measure_entropy F G) 0 with h₁ | h₁
  · rw [pairing_nonpositive_implies_equal h₁, self_pairing_zero, zero_add]
  rcases le_or_gt (symmetric_distance_coupling_measure_entropy G H) 0 with h₂ | h₂
  · rw [pairing_nonpositive_implies_equal h₂, self_pairing_zero, add_zero]
  exact triangle_inequality_coupling_measure_entropy_3 F G H h₁ h₂
theorem dist_eq_zero_implies_eq_coupling_measure_entropy_2 {F G : shift_admissible_point L} (h : symmetric_distance_coupling_measure_entropy F G = 0) : F = G := pairing_nonpositive_implies_equal h.le
instance : MetricSpace (shift_admissible_point L) where
  dist := symmetric_distance_coupling_measure_entropy
  dist_self := self_pairing_zero
  dist_comm := pairing_antisymmetric_coupling_measure_entropy
  dist_triangle := dist_triangle_inequality_coupling_measure_entropy_2
  eq_of_dist_eq_zero := dist_eq_zero_implies_eq_coupling_measure_entropy_2
theorem dist_integral_formula (F G : shift_admissible_point L) : dist F G = √(2 * ∫ r in Set.Ioi (0:ℝ), (cross_rel F G r + cross_rel G F r)) := rfl
theorem exists_measure_from_step (F G : shift_admissible_point L) : ∃ μ : Measure ℝ, μ Set.univ = ENNReal.ofReal (shifted_valued_lattice.rank L) ∧
    (∀ r, cross_rel F G r = ∫ a, max (a - r) 0 ∂μ) ∧ (∀ r, cross_rel G F r = ∫ a, max (-a - r) 0 ∂μ) ∧
    dist F G ^ 2 = ∫ a, a ^ 2 ∂μ :=
  (exists_coupling_measure_coupling_measure_entropy F G).imp fun _ h => ⟨h.mass, h.dist_eq_drop, h.reverse_call_valuation_formula, h.norm_sq_eq_integral_sq⟩
theorem integrable_on_positive_reals_of_pair_function (F G : shift_admissible_point L) : IntegrableOn (cross_rel F G) (Set.Ioi 0) := distance_integrable_on_positive_ray F G
theorem pt_bound_by_dist (F G : shift_admissible_point L) : valued_lattice.join_meet_val_diff F.pt G.pt ≤ √(shifted_valued_lattice.rank L) * dist F G := distance_bound_by_norm F G
theorem continuous_coupling_measure_entropy : Continuous (atom_2 : shift_admissible_point L → ℝ) :=
  (LipschitzWith.of_dist_le' (K := √(shifted_valued_lattice.rank L)) fun F G =>
    (valued_lattice.abs_val_diff_le_dist_modular_lattice_metric_2 F.pt G.pt).trans (pt_bound_by_dist F G)).continuous
theorem dist_shift_invariant_coupling_measure_entropy_2 (s : ℝ) (F G : shift_admissible_point L) : dist (F.shift s) (G.shift s) = dist F G := by
  simp only [dist_integral_formula, cross_rel, shift_pt_simp, shifted_valued_lattice.shift_commute _ s, shifted_valued_lattice.rel_shift_invariant_shift_action_properties]
theorem dist_shift_formula (s : ℝ) (F G : shift_admissible_point L) :
    dist (F.shift s) G ^ 2 = dist F G ^ 2 + 2 * s * (F.atom_2 - G.atom_2) + s ^ 2 * shifted_valued_lattice.rank L :=
  norm_sq_shift_formula s F G
theorem dist_squared_integral_decomposition (F H : shift_admissible_point L) : dist F H ^ 2 / 2 =
    (∫ β in Set.Ioi (0:ℝ), (val H.pt - val (H.pt ⊓ shifted_valued_lattice.shift β F.pt))) +
    ∫ β in Set.Iic (0:ℝ), (val (shifted_valued_lattice.shift β F.pt) - val (H.pt ⊓ shifted_valued_lattice.shift β F.pt)) := by
  have low : ∀ β, val (shifted_valued_lattice.shift β F.pt) - val (H.pt ⊓ shifted_valued_lattice.shift β F.pt) = cross_rel F H (-β) := fun β => by
    rw [cross_rel, ← shifted_valued_lattice.rel_shift_invariant_shift_action_properties β, ← shifted_valued_lattice.shift_add, add_neg_cancel, shifted_valued_lattice.shift_zero_is_id, valued_lattice.rel, inf_comm]
  simp only [low]
  rw [integral_comp_neg_Iic 0 (cross_rel F H), neg_zero, show dist F H ^ 2 = _ from norm_sq_eq_integral_sq F H,
    integral_add (integrable_on_positive_reals_of_pair_function F H) (integrable_on_positive_reals_of_pair_function H F), mul_div_cancel_left₀ _ two_ne_zero, add_comm]
  rfl
theorem dist_bound_by_shift_gap {F G : shift_admissible_point L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : F.pt ≤ shifted_valued_lattice.shift δ G.pt)
    (h₂ : G.pt ≤ shifted_valued_lattice.shift δ F.pt) : dist F G ≤ δ * √(shifted_valued_lattice.rank L) :=
  norm_bound_from_approx hδ (valued_lattice.rel_eq_zero_of_le_modular_lattice_metric h₁) (valued_lattice.rel_eq_zero_of_le_modular_lattice_metric h₂)
variable {L' : Type*} [Lattice L'] [shifted_valued_lattice L']
theorem induced_map_is_isometry_coupling_measure_entropy_2 (f : L → L') (hi boolean_component_weight hs hb) : Isometry (map_chain f hi boolean_component_weight hs hb) :=
  Isometry.of_dist_eq fun F G => by simp only [dist_integral_formula, cross_rel, map_chain, ← hs, valued_lattice.rel, ← hi, boolean_component_weight]
end shift_admissible_point

end entropy_decomposition_determinant
