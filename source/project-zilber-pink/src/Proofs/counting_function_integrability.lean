module
public import Proofs.cone_ray_limit
import Proofs.gaussian_expectation_scaling
import Proofs.lattice_integral_bounds
import Proofs.lattice_integral_bounds_2
import Proofs.potential_chain_lub
import Proofs.matrix_subobject_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open lattice_integral_bounds ring_like_structure_on_relation

theorem lattice_integral_bounds.integrability_of_shifted_cdf_minus_indicator (d β : ℝ) :
    Integrable fun b => gaussian_tail_probability_entropy_decomposition_determinant d (b - β) - if b < 0 then (1 : ℝ) else 0 := by
  have hI : ∀ a c : ℝ, Integrable ((Set.Ico a c).indicator fun _ => (1 : ℝ)) := fun a c =>
    (((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).integrableOn_Icc (μ := volume) (a := a) (b := c)).mono_set
      Set.Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  refine (((minus_indicator_integrable d).comp_sub_right β).add ((hI 0 β).sub (hI β 0))).congr
    (Eventually.of_forall fun b => ?_)
  rcases lt_or_ge b 0 with h0 | h0 <;> rcases lt_or_ge b β with hb | hb <;>
    simp [sub_neg, h0, hb, not_le_of_gt, not_lt_of_ge]
  all_goals ring

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {Q : path_x N → Prop} {f : functional_on_states_type N}

namespace valuation_data_entropy_decomposition_determinant_2
variable (R : valuation_data_entropy_decomposition_determinant_2 Q f) (hQ : closed_property Q) (hf : entropy_admissibility Q f) (hp : additive_on_segments Q f)
  {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : zeta_measure_structure N ρ κ} (hs : s.is_basis_x Q)
include hQ hf hp hs

theorem membership_in_T_C_rho (b : ℝ) : R.scaled_y0_plus_theta s b ∈ R.T.C ρ :=
  matrix_sub_mem_closed s.v fun i => (R.limit_norm_characterization hQ hf hp (hs.1 i) _).1.1

theorem counting_function_upper_bound_tangent_valuation_rate_functionals (b : ℝ) : R.scaled_y0_plus_theta s b ≤ R.T.o.pow ρ :=
  norm_bound_by_pow fun i => (R.limit_norm_characterization hQ hf hp (hs.1 i) _).1

theorem counting_function_antitone : Antitone (R.scaled_y0_plus_theta s) := fun _ _ h =>
  symmetric_excess_distance.monotone_matrix_sub s.v fun i => R.limit_antitone_in_beta hQ hf hp (hs.1 i) (sub_le_sub_right h _)

theorem counting_function_scaling {ξ : ℝ} (hξ : 0 < ξ) (b : ℝ) : R.scaled_y0_plus_theta (s.scaling ξ) b = R.scaled_y0_plus_theta s (b / ξ) := by
  refine congrArg (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image s.v) (funext fun i => ?_)
  rw [← R.limit_scale_invariance hQ hf hp (hs.1 i) hξ, mul_sub, mul_div_cancel₀ _ hξ.ne']; rfl

theorem integrability_of_sandwiched_function {g : ℝ → ℝ} (anti : Antitone g) {φ : ℝ} (hφ : 0 < φ)
    (low : ∀ b, R.T.cross_rel (R.scaled_y0_plus_theta s b) φ / φ ≤ g b) (high : ∀ b, g b ≤ R.T.rank_in_subset (R.T.theta_image_set (R.scaled_y0_plus_theta s b))) :
    Integrable fun b => g b - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
  choose c hc using hs.2
  set st : ℝ → ℝ := fun b => if b < 0 then 1 else 0
  set t : κ → ℝ → ℝ := fun i b => gaussian_tail_probability_entropy_decomposition_determinant (s.x i).norm (b - s.β i)
  have h_rank_in_subset : ∀ i b, R.T.rank_in_subset (R.zero_t (s.x i) (b - s.β i)) = t i b := fun i b =>
    (R.limit_norm_characterization hQ hf hp (hs.1 i) _).2
  have pure : ∀ b i, R.T.is_admissible_sub (R.zero_t (s.x i) (b - s.β i)) := fun b i => (R.limit_norm_characterization hQ hf hp (hs.1 i) _).1
  have lo : ∀ b, ∑ j, t (c j) b ≤ g b := fun b => by
    simpa only [h_rank_in_subset] using (orthogonal_decomposition_bound (pure b) hc hφ).trans (low b)
  have hi : ∀ b, g b ≤ ∑ i, t i b := fun b => by
    simpa only [h_rank_in_subset] using (high b).trans (norm_subadditivity_lattice_integral_bounds (pure b))
  have card : ∀ b, g b ≤ Fintype.card ρ := fun b => (high b).trans <| by
    simpa only [symmetric_excess_distance.normalized_measure_of_full_pow] using symmetric_excess_distance.monotone_normalized_measure (R.membership_in_T_C_rho hQ hf hp hs b) pow_in_class le_rfl
      (R.counting_function_upper_bound_tangent_valuation_rate_functionals hQ hf hp hs b)
  have bound : Integrable fun b => ∑ j, |t (c j) b - st b| + ∑ i, |t i b - st b| :=
    (integrable_finsetSum _ fun j _ => (integrability_of_shifted_cdf_minus_indicator _ _).abs).add
      (integrable_finsetSum _ fun i _ => (integrability_of_shifted_cdf_minus_indicator _ _).abs)
  refine bound.mono' ((anti.measurable.sub (antitone_step_function_lattice_integral_bounds_3 (Nat.cast_nonneg _)).measurable).aestronglyMeasurable)
    (Eventually.of_forall fun b => ?_)
  have h₁ := Finset.abs_sum_le_sum_abs (fun j => t (c j) b - st b) Finset.univ
  have h₂ := Finset.abs_sum_le_sum_abs (fun i => t i b - st b) Finset.univ
  have h₃ : 0 ≤ ∑ i, |t i b - st b| := Finset.sum_nonneg fun i _ => abs_nonneg _
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₁ h₂
  rw [Real.norm_eq_abs, abs_le]
  by_cases hb : b < 0 <;> simp only [st, hb, ↓reduceIte, mul_one, mul_zero, sub_zero] at h₁ h₂ ⊢ <;>
    constructor <;> linarith [lo b, hi b, card b, abs_le.1 h₁, abs_le.1 h₂]

theorem upper_bound_composition_antitone : Antitone fun b => R.T.theta_image_set (R.scaled_y0_plus_theta s b) := fun _ _ h =>
  orbit_monotone_irreducible_component_dimension_3 (R.membership_in_T_C_rho hQ hf hp hs _) (R.membership_in_T_C_rho hQ hf hp hs _) (R.counting_function_upper_bound_tangent_valuation_rate_functionals hQ hf hp hs _) (R.counting_function_antitone hQ hf hp hs h)

theorem upper_bound_integrable :
    Integrable fun b => R.T.rank_in_subset (R.T.theta_image_set (R.scaled_y0_plus_theta s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrability_of_sandwiched_function hQ hf hp hs (fun _ _ h => symmetric_excess_distance.monotone_normalized_measure (R.membership_in_T_C_rho hQ hf hp hs _)
    (R.membership_in_T_C_rho hQ hf hp hs _) (R.counting_function_upper_bound_tangent_valuation_rate_functionals hQ hf hp hs _) (R.counting_function_antitone hQ hf hp hs h)) one_pos
    (fun b => ratio_bound_by_lattice_integral_bounds (R.membership_in_T_C_rho hQ hf hp hs b) (R.counting_function_upper_bound_tangent_valuation_rate_functionals hQ hf hp hs b) one_pos) fun _ => le_rfl

theorem lower_bound_integrable {φ : ℝ} (hφ : 0 < φ) :
    Integrable fun b => R.T.cross_rel (R.scaled_y0_plus_theta s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrability_of_sandwiched_function hQ hf hp hs (fun _ _ h => div_le_div_of_nonneg_right
    (symmetric_excess_distance.monotone_in_subset (R.counting_function_upper_bound_tangent_valuation_rate_functionals hQ hf hp hs _) (R.counting_function_antitone hQ hf hp hs h) φ) hφ.le) hφ (fun _ => le_rfl)
    fun b => ratio_bound_by_lattice_integral_bounds (R.membership_in_T_C_rho hQ hf hp hs b) (R.counting_function_upper_bound_tangent_valuation_rate_functionals hQ hf hp hs b) hφ

private theorem pointwise_sum_bound (b : ℝ) :
    R.T.nat_poly_bound_growth_bound_predicates (-b) (R.scaled_y0_plus_theta s b) ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image s.v fun i => R.T.nat_poly_bound_growth_bound_predicates (-s.β i) (R.U (s.x i)) := by
  have mem : ∀ i, R.zero_t (s.x i) (b - s.β i) ∈ R.T.C Unit := fun i => (R.limit_norm_characterization hQ hf hp (hs.1 i) _).1.1
  rw [valuation_data_entropy_decomposition_determinant_2.scaled_y0_plus_theta, translate_matrix_sub _ _ mem]
  refine symmetric_excess_distance.monotone_matrix_sub s.v fun i => ?_
  rw [show -b = -s.β i + -(b - s.β i) by ring, add_apply_2 _ _ (mem i),
    strict_mono_iff _ (R.T.power_in_span _ _ (mem i)) (R.mem _ (hs.1 i))]
  exact (R.range_subset_upper_bound hQ hf hp (hs.1 i)).2.1 _ ⟨b - s.β i, rfl⟩

private theorem sum_in_lattice : matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image s.v (fun i => R.T.nat_poly_bound_growth_bound_predicates (-s.β i) (R.U (s.x i))) ∈ R.T.L ρ := by
  have hC := matrix_sub_mem_closed s.v fun i => R.T.power_in_span (-s.β i) _ (R.mem _ (hs.1 i))
  exact uniform_lower_bound_implies_level hC fun φ => tree_integral_bound (shift_maps_into_level_set φ hC) (R.membership_in_T_C_rho hQ hf hp hs)
    (R.counting_function_upper_bound_tangent_valuation_rate_functionals hQ hf hp hs) (R.counting_function_antitone hQ hf hp hs)
    (fun b => (R.pointwise_sum_bound hQ hf hp hs b).trans (shift_zero_le_id φ _)) one_pos (R.lower_bound_integrable hQ hf hp hs one_pos)

theorem lower_integral_bound {φ : ℝ} (hφ : 0 < φ) :
    (∫ b, (R.T.cross_rel (R.scaled_y0_plus_theta s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) - Fintype.card ρ * φ ≤ f s :=
  R.value s hs ▸ tree_integral_bound (R.sum_in_lattice hQ hf hp hs) (R.membership_in_T_C_rho hQ hf hp hs) (R.counting_function_upper_bound_tangent_valuation_rate_functionals hQ hf hp hs)
    (R.counting_function_antitone hQ hf hp hs) (R.pointwise_sum_bound hQ hf hp hs) hφ (R.lower_bound_integrable hQ hf hp hs hφ)

theorem upper_integral_bound_tangent_valuation_rate_functionals :
    f s ≤ ∫ b, (R.T.rank_in_subset (R.T.theta_image_set (R.scaled_y0_plus_theta s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have hS := fun b => extreme_closure_properties (R.membership_in_T_C_rho hQ hf hp hs b) (R.counting_function_upper_bound_tangent_valuation_rate_functionals hQ hf hp hs b)
  obtain ⟨n, scaled_bound_lower, hn, atom_2⟩ := ring_like_structure_on_relation.exists_minimal_integral (fun b => (hS b).1) (R.upper_bound_composition_antitone hQ hf hp hs)
    (R.upper_bound_integrable hQ hf hp hs)
  have cost_bound_scaled : n ∈ R.T.C ρ := hn.1
  have up : ∀ {X : R.T.Sub ρ}, X ∈ R.T.C ρ → ∀ t, R.T.nat_poly_bound_growth_bound_predicates (-t) X ≤ n ↔ X ≤ R.T.nat_poly_bound_growth_bound_predicates t n := fun hX t => by
    rw [← strict_mono_iff (-t) hX (R.T.power_in_span t n cost_bound_scaled), ← add_apply_2 _ _ cost_bound_scaled, neg_add_cancel, shift_zero_eq_id_shift_lift_convexity cost_bound_scaled]
  rw [← R.value s hs, ← atom_2]
  refine scaled_increment_density.potential_monotone_on_chain scaled_bound_lower (R.sum_in_lattice hQ hf hp hs) (Finset.sup_le fun i _ => ?_)
  have ball_bounded_prop : ∀ b, R.zero_t (s.x i) b ∈ R.T.C Unit := fun b => (R.limit_norm_characterization hQ hf hp (hs.1 i) b).1.1
  have scaled_in_set : ∀ {V}, V ∈ R.T.C Unit → matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun j => s.v j i) V ∈ R.T.C ρ := fun h => R.T.map_preserves _ _ h
  rw [← scaling_commutes_with_vmap _ _ (R.mem _ (hs.1 i))]
  refine (up (scaled_in_set (R.mem _ (hs.1 i))) _).2 (weighted_sum_upper_bound_lattice_integral_bounds ball_bounded_prop (R.range_subset_upper_bound hQ hf hp (hs.1 i)) _
    (R.T.power_in_span _ n cost_bound_scaled) fun b => (up (R.T.power_in_span _ _ (scaled_in_set (ball_bounded_prop b))) _).1 ?_)
  rw [← add_apply_2 _ _ (scaled_in_set (ball_bounded_prop b)), show -s.β i + -b = -(b + s.β i) by ring]
  refine le_trans ((strict_mono_iff _ (scaled_in_set (ball_bounded_prop b)) (hS _).1.1).2 (le_trans ?_ (hS _).2.1)) (hn.2.1 _ ⟨b + s.β i, rfl⟩)
  have := symmetric_excess_distance.column_bound_single s.v (fun k => R.zero_t (s.x k) (b + s.β i - s.β k)) i
  simp only [add_sub_cancel_right] at this
  exact this
end valuation_data_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
