module

public import Proofs.shift_admissible_lattice
import Proofs.coupling_measure_lattice

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace filtration_data_field_galois_approximation
variable {L : Type*} [Lattice L] [shifted_valued_lattice L]

theorem dist_self_zero_coupling_measure_entropy (F : filtration_data_field_galois_approximation L) : symmetric_distance_coupling_measure_entropy F F = 0 := by
  have h := distance_bound_from_one_sided le_rfl (distance_zero_at_origin F le_rfl)
    (distance_zero_at_origin F le_rfl)
  simp only [zero_mul] at h
  exact le_antisymm h (distance_nonneg_coupling_measure_entropy F F)

theorem dist_comm_coupling_measure_entropy (F G : filtration_data_field_galois_approximation L) : symmetric_distance_coupling_measure_entropy F G = symmetric_distance_coupling_measure_entropy G F := by
  simp only [symmetric_distance_coupling_measure_entropy, add_comm (cross_rel F G _)]

theorem dist_eq_zero_implies_eq_coupling_measure_entropy_3 {F G : filtration_data_field_galois_approximation L} (h : symmetric_distance_coupling_measure_entropy F G = 0) : F = G := by
  have h' := point_distance_bounded_by_sqrt_rank_times_distance F G
  rw [h, mul_zero] at h'
  exact filtration_data_field_galois_approximation.ext (valued_lattice.edist_eq_zero_implies_eq (le_antisymm h' (valued_lattice.dist_nonneg_modular_lattice_metric _ _)))

theorem dist_triangle_inequality_coupling_measure_entropy_3 (F G H : filtration_data_field_galois_approximation L) : symmetric_distance_coupling_measure_entropy F H ≤ symmetric_distance_coupling_measure_entropy F G + symmetric_distance_coupling_measure_entropy G H := by
  rcases (distance_nonneg_coupling_measure_entropy F G).eq_or_lt with h₁ | h₁
  · obtain rfl := dist_eq_zero_implies_eq_coupling_measure_entropy_3 h₁.symm
    simp [dist_self_zero_coupling_measure_entropy]
  rcases (distance_nonneg_coupling_measure_entropy G H).eq_or_lt with h₂ | h₂
  · obtain rfl := dist_eq_zero_implies_eq_coupling_measure_entropy_3 h₂.symm
    simp [dist_self_zero_coupling_measure_entropy]
  exact triangle_inequality_coupling_measure_entropy_4 F G H h₁ h₂

instance : MetricSpace (filtration_data_field_galois_approximation L) where
  dist := symmetric_distance_coupling_measure_entropy
  dist_self := dist_self_zero_coupling_measure_entropy
  dist_comm := dist_comm_coupling_measure_entropy
  dist_triangle := dist_triangle_inequality_coupling_measure_entropy_3
  eq_of_dist_eq_zero := dist_eq_zero_implies_eq_coupling_measure_entropy_3

theorem dist_eq_integral_sqrt (F G : filtration_data_field_galois_approximation L) :
    dist F G = √(2 * ∫ r in Set.Ioi (0:ℝ), (cross_rel F G r + cross_rel G F r)) := rfl

theorem exists_product_measure_from_steps (F G : filtration_data_field_galois_approximation L) :
    ∃ μ : Measure ℝ, μ Set.univ = ENNReal.ofReal (shifted_valued_lattice.rank L) ∧
    (∀ r, cross_rel F G r = ∫ a, max (a - r) 0 ∂μ) ∧ (∀ r, cross_rel G F r = ∫ a, max (-a - r) 0 ∂μ) ∧
    dist F G ^ 2 = ∫ a, a ^ 2 ∂μ := by
  obtain ⟨μ, h⟩ := exists_finite_measure_for_lattice_pair F G
  exact ⟨μ, h.mass, h.eq_drop, h.one_sided_distance_as_integral, h.squared_distance_as_integral⟩

theorem integrable_on (F G : filtration_data_field_galois_approximation L) : IntegrableOn (cross_rel F G) (Set.Ioi 0) :=
  distance_integrable_on_positive_reals F G

theorem map_contracting (F G : filtration_data_field_galois_approximation L) : valued_lattice.D1_lt_d F.pt G.pt ≤ √(shifted_valued_lattice.rank L) * dist F G :=
  point_distance_bounded_by_sqrt_rank_times_distance F G

theorem mean_map_continuous : Continuous (lub_value : filtration_data_field_galois_approximation L → ℝ) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal √(shifted_valued_lattice.rank L)) fun F G => by
    rw [Real.dist_eq, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact (valued_lattice.abs_val_diff_le_dist_modular_lattice_metric_3 _ _).trans (map_contracting F G)).continuous

private theorem shift_invariant_coupling_measure_entropy (s r : ℝ) (F G : filtration_data_field_galois_approximation L) :
    cross_rel (F.shift s) (G.shift s) r = cross_rel F G r := by
  simp only [cross_rel, shift_pt_simp, shifted_valued_lattice.shift_commute r s, shifted_valued_lattice.shift_preserves_relation_shift_action_properties]

theorem dist_shift_invariant_coupling_measure_entropy_3 (s : ℝ) (F G : filtration_data_field_galois_approximation L) : dist (F.shift s) (G.shift s) = dist F G := by
  show symmetric_distance_coupling_measure_entropy _ _ = symmetric_distance_coupling_measure_entropy _ _
  simp only [symmetric_distance_coupling_measure_entropy, shift_invariant_coupling_measure_entropy]

theorem dist_shift_quadratic_expansion (s : ℝ) (F G : filtration_data_field_galois_approximation L) :
    dist (F.shift s) G ^ 2 = dist F G ^ 2 + 2 * s * (F.lub_value - G.lub_value) + s ^ 2 * shifted_valued_lattice.rank L :=
  shifted_squared_distance_expansion s F G

theorem dist_half_integral_decomposition (F H : filtration_data_field_galois_approximation L) : dist F H ^ 2 / 2 =
    (∫ β in Set.Ioi (0:ℝ), (val H.pt - val (H.pt ⊓ shifted_valued_lattice.shift β F.pt))) +
    ∫ β in Set.Iic (0:ℝ), (val (shifted_valued_lattice.shift β F.pt) - val (H.pt ⊓ shifted_valued_lattice.shift β F.pt)) := by
  have e : ∀ r, cross_rel F H r =
      val (shifted_valued_lattice.shift (-r) F.pt) - val (H.pt ⊓ shifted_valued_lattice.shift (-r) F.pt) := fun r => by
    rw [cross_rel, ← shifted_valued_lattice.shift_preserves_relation_shift_action_properties (-r), shifted_valued_lattice.shift_neg_shift_cancel, valued_lattice.rel, inf_comm]
  rw [show dist F H = symmetric_distance_coupling_measure_entropy F H from rfl, squared_distance_as_integral,
    integral_add (distance_integrable_on_positive_reals F H) (distance_integrable_on_positive_reals H F)]
  simp only [e]
  rw [integral_comp_neg_Ioi (f := fun β => val (shifted_valued_lattice.shift β F.pt) -
    val (H.pt ⊓ shifted_valued_lattice.shift β F.pt)), neg_zero]
  simp only [cross_rel, valued_lattice.rel]
  ring

theorem dist_bound_from_mutual_shift {F G : filtration_data_field_galois_approximation L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : F.pt ≤ shifted_valued_lattice.shift δ G.pt)
    (h₂ : G.pt ≤ shifted_valued_lattice.shift δ F.pt) : dist F G ≤ δ * √(shifted_valued_lattice.rank L) :=
  distance_bound_from_one_sided hδ (valued_lattice.rel_zero_of_le h₁) (valued_lattice.rel_zero_of_le h₂)

variable {L' : Type*} [Lattice L'] [shifted_valued_lattice L']

theorem induced_map_is_isometry_coupling_measure_entropy_3 (f : L → L') (hi boolean_component_weight hs hb) : Isometry (filter_map_def f hi boolean_component_weight hs hb) :=
  Isometry.of_dist_eq fun F G => by
    have e : ∀ (A B : filtration_data_field_galois_approximation L) r,
        cross_rel (filter_map_def f hi boolean_component_weight hs hb A) (filter_map_def f hi boolean_component_weight hs hb B) r = cross_rel A B r := fun A B r => by
      simp only [cross_rel, filter_map_def, valued_lattice.rel, ← hs, ← hi, boolean_component_weight]
    show symmetric_distance_coupling_measure_entropy _ _ = symmetric_distance_coupling_measure_entropy _ _
    simp only [symmetric_distance_coupling_measure_entropy, e]
end filtration_data_field_galois_approximation

end entropy_decomposition_determinant
