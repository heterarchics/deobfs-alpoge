module

public import Proofs.shift_admissible_entropy
import Proofs.antitone_integrability_2
import Proofs.midpoint_convexity

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace entropy_decomposition_determinant
namespace shift_admissible_point
open valued_lattice shifted_valued_lattice
variable {L : Type*} [Lattice L] [shifted_valued_lattice L] (F G H : shift_admissible_point L)

theorem nonneg_coupling_measure_entropy_2 (r : ℝ) : 0 ≤ cross_rel F G r := rel_nonneg_modular_lattice_metric_2 _ _

theorem antitone_coupling_measure_entropy_2 : Antitone (cross_rel F G) := fun _ _ h => rel_antimono_right _ (G.shift_point_monotone h)

theorem triangle_inequality_coupling_measure_entropy_2 (r r' : ℝ) : cross_rel F H (r + r') ≤ cross_rel F G r + cross_rel G H r' := by
  have := rel_triangle_inequality_modular_lattice_metric_3 F.pt (shifted_valued_lattice.shift r G.pt) (shifted_valued_lattice.shift (r + r') H.pt)
  rwa [shift_add, rel_shift_invariant_shift_action_properties, ← shift_add] at this

theorem negation_formula (r : ℝ) : cross_rel F G (-r) = cross_rel G F r + (F.atom_2 - G.atom_2) + r * rank L := by
  have h := val_diff_eq_rel_diff F.pt (shifted_valued_lattice.shift (-r) G.pt)
  have back : shifted_valued_lattice.shift r (shifted_valued_lattice.shift (-r) G.pt) = G.pt := by rw [shift_commute, shift_neg_inverse]
  rw [val_filter_pad_mult, ← rel_shift_invariant_shift_action_properties r (shifted_valued_lattice.shift (-r) G.pt), back] at h
  simp only [cross_rel, atom_2]
  linarith

theorem distance_zero_at_origin {r : ℝ} (hr : 0 ≤ r) : cross_rel F F r = 0 := rel_eq_zero_of_le_modular_lattice_metric (F.chain r hr)

theorem distance_lipschitz_bound_coupling_measure_entropy_2 {r r' : ℝ} (h : r ≤ r') : cross_rel F G r - cross_rel F G r' ≤ (r' - r) * rank L := by
  have h₁ := triangle_inequality_coupling_measure_entropy_2 F G G r' (-(r' - r))
  rw [negation_formula, distance_zero_at_origin G (sub_nonneg.2 h), show r' + -(r' - r) = r by ring] at h₁
  linarith

theorem distance_continuous_coupling_measure_entropy_2 : Continuous (cross_rel F G) := by
  refine (LipschitzWith.of_le_add_mul' (rank L) fun r r' => ?_).continuous
  have pos : 0 ≤ rank L * dist r r' := mul_nonneg tau_r_product_nonneg dist_nonneg
  rcases le_total r r' with h | h
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]
    linarith [distance_lipschitz_bound_coupling_measure_entropy_2 F G h]
  · linarith [antitone_coupling_measure_entropy_2 F G h]

theorem shifted_inf_val_submodularity {β β' γ γ' : ℝ} (hβ : β ≤ β') (hγ : γ ≤ γ') :
    val (shifted_valued_lattice.shift β F.pt ⊓ shifted_valued_lattice.shift γ' G.pt) + val (shifted_valued_lattice.shift β' F.pt ⊓ shifted_valued_lattice.shift γ G.pt) ≤
    val (shifted_valued_lattice.shift β' F.pt ⊓ shifted_valued_lattice.shift γ' G.pt) + val (shifted_valued_lattice.shift β F.pt ⊓ shifted_valued_lattice.shift γ G.pt) := by
  have hF := F.shift_point_monotone hβ
  have hG := G.shift_point_monotone hγ
  rw [← val_add_lattice, inf_inf_inf_comm, inf_eq_left.2 hF, inf_eq_right.2 hG]
  exact add_le_add_left (val_monotone_modular_lattice_metric_2 (sup_le (inf_le_inf_right _ hF) (inf_le_inf_left _ hG))) _

theorem shifted_inf_val_formula_coupling_measure_entropy_2 (β γ : ℝ) : val (shifted_valued_lattice.shift β F.pt ⊓ shifted_valued_lattice.shift γ G.pt) =
    F.atom_2 + β * rank L - cross_rel F G (γ - β) := by
  rw [cross_rel, ← rel_shift_invariant_shift_action_properties β, ← shift_add, add_sub_cancel, rel, val_filter_pad_mult, atom_2, sub_sub_cancel]

theorem distance_convex : ConvexOn ℝ univ (cross_rel F G) := by
  refine midpoint_convex_implies_convex (distance_continuous_coupling_measure_entropy_2 F G) fun r h pos => ?_
  have := shifted_inf_val_submodularity F G pos (le_add_of_nonneg_right pos : r ≤ r + h)
  simp only [shifted_inf_val_formula_coupling_measure_entropy_2, sub_zero, add_sub_cancel_right] at this
  linarith

theorem integrable_on_scaled_positive_ray {φ : ℝ → ℝ} (h : IntegrableOn φ (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => φ (t * r)) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff φ 0 ht).2 (by rwa [mul_zero])

theorem distance_integrable_on_positive_ray : IntegrableOn (cross_rel F G) (Ioi 0) := by
  have sup_icIci_family : (0:ℝ) < 1 / 2 := one_half_pos
  refine ((integrable_on_scaled_positive_ray F.vanishing_eventually sup_icIci_family).add (integrable_on_scaled_positive_ray G.h_nonzero_vanishing sup_icIci_family)).mono_nonneg
    (distance_continuous_coupling_measure_entropy_2 F G).aestronglyMeasurable (.of_forall (nonneg_coupling_measure_entropy_2 F G)) (.of_forall fun r => ?_)
  have := triangle_inequality_coupling_measure_entropy_2 F o G (1 / 2 * r) (1 / 2 * r)
  rwa [← add_mul, add_halves, one_mul] at this

theorem distance_tendsto_zero_at_infinity : Tendsto (cross_rel F G) atTop (𝓝 0) :=
  antitone_integrable_tendsto_zero_entropy_decomposition_determinant_2 (antitone_coupling_measure_entropy_2 F G) (nonneg_coupling_measure_entropy_2 F G) (distance_integrable_on_positive_ray F G)

theorem distance_plus_linear_tendsto_at_neg_infinity : Tendsto (fun r => cross_rel F G r + r * rank L) atBot (𝓝 (F.atom_2 - G.atom_2)) := by
  have := ((distance_tendsto_zero_at_infinity G F).comp tendsto_neg_atBot_atTop).add_const (F.atom_2 - G.atom_2)
  rw [zero_add] at this
  refine this.congr fun r => ?_
  have h := negation_formula F G (-r)
  rw [neg_neg] at h
  simp only [Function.comp, h]
  ring

theorem distance_nonneg_coupling_measure_entropy : 0 ≤ symmetric_distance_coupling_measure_entropy F G := Real.sqrt_nonneg _

theorem norm_sq_eq_integral_sq : symmetric_distance_coupling_measure_entropy F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (cross_rel F G r + cross_rel G F r) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg (nonneg_coupling_measure_entropy_2 F G r) (nonneg_coupling_measure_entropy_2 G F r)))

theorem triangle_inequality_weighted {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (sum : t + t' = 1) :
    symmetric_distance_coupling_measure_entropy F H ^ 2 ≤ symmetric_distance_coupling_measure_entropy F G ^ 2 / t + symmetric_distance_coupling_measure_entropy G H ^ 2 / t' := by
  have int : ∀ F G : shift_admissible_point L, IntegrableOn (fun r => cross_rel F G r + cross_rel G F r) (Ioi 0) := fun F G =>
    (distance_integrable_on_positive_ray F G).add (distance_integrable_on_positive_ray G F)
  have scale : ∀ (F G : shift_admissible_point L) {t : ℝ}, 0 < t →
      symmetric_distance_coupling_measure_entropy F G ^ 2 / t = 2 * ∫ r in Ioi 0, (cross_rel F G (t * r) + cross_rel G F (t * r)) := fun F G t ht => by
    rw [integral_comp_mul_left_Ioi (fun r => cross_rel F G r + cross_rel G F r) 0 ht, mul_zero, norm_sq_eq_integral_sq, smul_eq_mul]
    ring
  have i₁ := integrable_on_scaled_positive_ray (int F G) ht
  have i₂ := integrable_on_scaled_positive_ray (int G H) ht'
  rw [scale F G ht, scale G H ht', norm_sq_eq_integral_sq, ← mul_add, ← integral_add i₁ i₂]
  refine mul_le_mul_of_nonneg_left (integral_mono (int F H) (i₁.add i₂) fun r => ?_) zero_le_two
  have h₁ := triangle_inequality_coupling_measure_entropy_2 F G H (t * r) (t' * r)
  have h₂ := triangle_inequality_coupling_measure_entropy_2 H G F (t' * r) (t * r)
  rw [← add_mul, sum, one_mul] at h₁
  rw [← add_mul, add_comm t', sum, one_mul] at h₂
  dsimp only
  linarith

theorem triangle_inequality_coupling_measure_entropy_3 (h₁ : 0 < symmetric_distance_coupling_measure_entropy F G) (h₂ : 0 < symmetric_distance_coupling_measure_entropy G H) : symmetric_distance_coupling_measure_entropy F H ≤ symmetric_distance_coupling_measure_entropy F G + symmetric_distance_coupling_measure_entropy G H := by
  have pos := add_pos h₁ h₂
  have := triangle_inequality_weighted F G H (div_pos h₁ pos) (div_pos h₂ pos) (by rw [← add_div, div_self pos.ne'])
  refine le_of_sq_le_sq (this.trans_eq ?_) pos.le
  field_simp

end shift_admissible_point
end entropy_decomposition_determinant
