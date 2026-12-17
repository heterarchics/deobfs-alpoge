module

public import Proofs.shift_admissible_lattice
import Proofs.antitone_integrable_tendsto
import Proofs.midpoint_convexity

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace entropy_decomposition_determinant
namespace filtration_data_field_galois_approximation
open valued_lattice shifted_valued_lattice
variable {L : Type*} [Lattice L] [shifted_valued_lattice L] (F G H : filtration_data_field_galois_approximation L)

theorem nonneg_coupling_measure_entropy_2 (r : ℝ) : 0 ≤ cross_rel F G r := rel_nonneg_modular_lattice_metric_3 _ _

theorem antitone_of_coupling_measure_entropy : Antitone (cross_rel F G) := fun _ _ h => rel_antitone_right_submodule_relation_properties _ (filtration_data_field_galois_approximation.filter_point_shift_monotone G h)

theorem triangle_inequality_distance_coupling_measure_entropy (r r' : ℝ) : cross_rel F H (r + r') ≤ cross_rel F G r + cross_rel G H r' := by
  have h := rel_triangle_ineq F.pt (shifted_valued_lattice.shift r G.pt) (shifted_valued_lattice.shift r (shifted_valued_lattice.shift r' H.pt))
  rw [shift_preserves_relation_shift_action_properties] at h
  simpa only [cross_rel, shifted_valued_lattice.shift_add] using h

theorem negation_distance_formula (r : ℝ) : cross_rel F G (-r) = cross_rel G F r + (F.lub_value - G.lub_value) + r * rank L := by
  have h := shift_preserves_relation_shift_action_properties r F.pt (shifted_valued_lattice.shift (-r) G.pt)
  rw [shifted_valued_lattice.shift_commute, shifted_valued_lattice.shift_neg_shift_cancel] at h
  unfold cross_rel lub_value
  linarith [val_diff_eq_rel_sub (shifted_valued_lattice.shift r F.pt) G.pt, shifted_valued_lattice.val_filter_pad_mult r F.pt]

theorem distance_zero_at_origin {r : ℝ} (hr : 0 ≤ r) : cross_rel F F r = 0 := rel_zero_of_le (F.chain r hr)

theorem distance_lipschitz_bound_coupling_measure_entropy_3 {r r' : ℝ} (h : r ≤ r') : cross_rel F G r - cross_rel F G r' ≤ (r' - r) * rank L := by
  have h1 := rel_triangle_ineq F.pt (shifted_valued_lattice.shift r' G.pt) (shifted_valued_lattice.shift r G.pt)
  have h2 := val_diff_eq_rel_sub (shifted_valued_lattice.shift r' G.pt) (shifted_valued_lattice.shift r G.pt)
  rw [rel_zero_of_le (filtration_data_field_galois_approximation.filter_point_shift_monotone G h), shifted_valued_lattice.val_filter_pad_mult, shifted_valued_lattice.val_filter_pad_mult] at h2
  unfold cross_rel
  linarith

theorem distance_continuous_coupling_measure_entropy_3 : Continuous (cross_rel F G) := by
  refine (LipschitzWith.of_le_add_mul' (rank L) fun x y => ?_).continuous
  rcases le_total x y with hxy | hxy
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy)]
    linarith [distance_lipschitz_bound_coupling_measure_entropy_3 F G hxy]
  · nlinarith [antitone_of_coupling_measure_entropy F G hxy, shifted_valued_lattice.tau_r_product_nonneg (L := L), dist_nonneg (x := x) (y := y)]

private theorem inf_val_submodularity {a a' b b' : L} (ha : a ≤ a') (hb : b ≤ b') :
    val (a ⊓ b') + val (a' ⊓ b) ≤ val (a' ⊓ b') + val (a ⊓ b) := by
  have := valued_lattice.val_add_modular (a ⊓ b') (a' ⊓ b)
  have := val_monotone_orthogonal_pair_lattice_steps_3 (sup_le (inf_le_inf_right b' ha) (inf_le_inf_left a' hb))
  have := val_monotone_orthogonal_pair_lattice_steps_3 (inf_le_inf (inf_le_left : a ⊓ b' ≤ a) (inf_le_right : a' ⊓ b ≤ b))
  linarith

theorem shifted_inf_submodularity {β β' γ γ' : ℝ} (hβ : β ≤ β') (hγ : γ ≤ γ') :
    val (shifted_valued_lattice.shift β F.pt ⊓ shifted_valued_lattice.shift γ' G.pt)
      + val (shifted_valued_lattice.shift β' F.pt ⊓ shifted_valued_lattice.shift γ G.pt) ≤
    val (shifted_valued_lattice.shift β' F.pt ⊓ shifted_valued_lattice.shift γ' G.pt)
      + val (shifted_valued_lattice.shift β F.pt ⊓ shifted_valued_lattice.shift γ G.pt) :=
  inf_val_submodularity (filtration_data_field_galois_approximation.filter_point_shift_monotone F hβ) (filtration_data_field_galois_approximation.filter_point_shift_monotone G hγ)

theorem shifted_inf_val_formula_coupling_measure_entropy_3 (β γ : ℝ) : val (shifted_valued_lattice.shift β F.pt ⊓ shifted_valued_lattice.shift γ G.pt) =
    F.lub_value + β * rank L - cross_rel F G (γ - β) := by
  have e : shifted_valued_lattice.shift β F.pt ⊓ shifted_valued_lattice.shift γ G.pt =
      shifted_valued_lattice.shift β (F.pt ⊓ shifted_valued_lattice.shift (γ - β) G.pt) := by
    rw [OrderIso.map_inf, ← shifted_valued_lattice.shift_add, show β + (γ - β) = γ by ring]
  rw [e, shifted_valued_lattice.val_filter_pad_mult]
  unfold cross_rel valued_lattice.rel lub_value
  ring

theorem convex_on : ConvexOn ℝ univ (cross_rel F G) := by
  refine midpoint_convexity_implies_convex_on (distance_continuous_coupling_measure_entropy_3 F G) fun z h hh => ?_
  have e1 := shifted_inf_val_formula_coupling_measure_entropy_3 F G 0 (z + h)
  have e2 := shifted_inf_val_formula_coupling_measure_entropy_3 F G h z
  have eval_rename_sum_inr_eq_aeval_map := shifted_inf_val_formula_coupling_measure_entropy_3 F G h (z + h)
  have bounded_rational_projection_from_linear_map := shifted_inf_val_formula_coupling_measure_entropy_3 F G 0 z
  have t := shifted_inf_submodularity F G hh (le_add_of_nonneg_right hh : z ≤ z + h)
  simp only [sub_zero, add_sub_cancel_right] at e1 eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map
  linarith

theorem integrable_on_rescale {φ : ℝ → ℝ} (h : IntegrableOn φ (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => φ (t * r)) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff φ 0 ht).mpr (by rwa [mul_zero])

theorem distance_integrable_on_positive_reals : IntegrableOn (cross_rel F G) (Ioi 0) := by
  refine ((integrable_on_rescale F.vanishing_eventually one_half_pos).add
    (integrable_on_rescale G.h_nonzero_vanishing one_half_pos)).mono'
      (distance_continuous_coupling_measure_entropy_3 F G).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  rw [Real.norm_of_nonneg (nonneg_coupling_measure_entropy_2 F G r)]
  have h := triangle_inequality_distance_coupling_measure_entropy F o G (1 / 2 * r) (1 / 2 * r)
  rw [← add_mul, add_halves, one_mul] at h
  exact h

theorem distance_tendsto_zero_at_infinity : Tendsto (cross_rel F G) atTop (𝓝 0) :=
  antitone_integrable_tendsto_zero_entropy_decomposition_determinant_3 (antitone_of_coupling_measure_entropy F G) (nonneg_coupling_measure_entropy_2 F G) (distance_integrable_on_positive_reals F G)

theorem distance_asymptotic_limit :
    Tendsto (fun r => cross_rel F G r + r * rank L) atBot (𝓝 (F.lub_value - G.lub_value)) := by
  have h := ((distance_tendsto_zero_at_infinity G F).comp tendsto_neg_atBot_atTop).add_const (F.lub_value - G.lub_value)
  rw [zero_add] at h
  refine h.congr fun r => ?_
  have := negation_distance_formula F G (-r)
  simp only [neg_neg, Function.comp_apply] at this ⊢
  linarith

theorem distance_nonneg_coupling_measure_entropy : 0 ≤ symmetric_distance_coupling_measure_entropy F G := Real.sqrt_nonneg _

theorem squared_distance_as_integral : symmetric_distance_coupling_measure_entropy F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (cross_rel F G r + cross_rel G F r) :=
  Real.sq_sqrt (mul_nonneg two_pos.le (setIntegral_nonneg measurableSet_Ioi fun r _ =>
    add_nonneg (nonneg_coupling_measure_entropy_2 F G r) (nonneg_coupling_measure_entropy_2 G F r)))

theorem triangle_inequality_squared {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (sum : t + t' = 1) :
    symmetric_distance_coupling_measure_entropy F H ^ 2 ≤ symmetric_distance_coupling_measure_entropy F G ^ 2 / t + symmetric_distance_coupling_measure_entropy G H ^ 2 / t' := by
  have iA := integrable_on_rescale ((distance_integrable_on_positive_reals F G).add (distance_integrable_on_positive_reals G F)) ht
  have identity_in_set :=
    integrable_on_rescale ((distance_integrable_on_positive_reals G H).add (distance_integrable_on_positive_reals H G)) ht'
  have combined_param := integral_comp_mul_left_Ioi (fun r => cross_rel F G r + cross_rel G F r) 0 ht
  have tower_height_base := integral_comp_mul_left_Ioi (fun r => cross_rel G H r + cross_rel H G r) 0 ht'
  simp only [mul_zero, smul_eq_mul, Pi.add_apply] at combined_param tower_height_base iA identity_in_set
  have key : ∫ r in Ioi (0:ℝ), (cross_rel F H r + cross_rel H F r) ≤
      ∫ r in Ioi (0:ℝ), ((cross_rel F G (t * r) + cross_rel G F (t * r))
        + (cross_rel G H (t' * r) + cross_rel H G (t' * r))) := by
    refine setIntegral_mono ((distance_integrable_on_positive_reals F H).add (distance_integrable_on_positive_reals H F))
      (iA.add identity_in_set) fun r => ?_
    have h1 := triangle_inequality_distance_coupling_measure_entropy F G H (t * r) (t' * r)
    have h2 := triangle_inequality_distance_coupling_measure_entropy H G F (t' * r) (t * r)
    rw [← add_mul, sum, one_mul] at h1
    rw [← add_mul, add_comm t', sum, one_mul] at h2
    linarith
  rw [integral_add iA identity_in_set, combined_param, tower_height_base] at key
  simp only [squared_distance_as_integral, div_eq_mul_inv]
  linarith

theorem triangle_inequality_coupling_measure_entropy_4 (h₁ : 0 < symmetric_distance_coupling_measure_entropy F G) (h₂ : 0 < symmetric_distance_coupling_measure_entropy G H) :
    symmetric_distance_coupling_measure_entropy F H ≤ symmetric_distance_coupling_measure_entropy F G + symmetric_distance_coupling_measure_entropy G H := by
  have hab := add_pos h₁ h₂
  have h := triangle_inequality_squared F G H (div_pos h₁ hab) (div_pos h₂ hab)
    (by rw [← add_div, div_self hab.ne'])
  field_simp at h
  nlinarith [distance_nonneg_coupling_measure_entropy F H]

end filtration_data_field_galois_approximation
end entropy_decomposition_determinant
