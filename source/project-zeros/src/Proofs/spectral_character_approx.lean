module

public import Proofs.stabilizer_subadditivity_bound
import Proofs.submodule_measure_validity
import Proofs.quotient_seminorm_projection
import Proofs.bilinear_form_lipschitz_bounds
import Proofs.projection_orth_decomp
import Proofs.group_action_independence
import Proofs.normed_cone_structure

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dense_embedding_data.rational_point_approximation_spectral_character_approximation {h : masking_structure L} {c : ext_group_action_structure h.toExt} (S : ∀ p : place_type_measure_minkowski_constructions L, dense_embedding_data h c p) {y : h.W.M.F} {R B δ : ℝ}
    (hy : h.IsRat y R B) (hδ : 0 < δ) :
    ∃ y' : h.W.M.F, h.finite_step_range_condition y' ∧ step_function_is_staircase y' δ (R + 2 * δ) ∧ h.rat_integral_def y' ≤ h.rat_integral_def y ∧ dist y' y ≤ 2 * δ ∧
      |y'.step_mean| ≤ 2 * δ ∧ norm_from_origin (proj_onto_set y') ≤ norm_from_origin (proj_onto_set y) + 2 * δ ∧
      ∀ ν : finite_support_family S, ν.height_correction y' ≤ ν.height_correction y +
        4 * δ * (average_gap S ν.supp + ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * dist (ν.n p) filtration_data_field_galois_approximation.o) := by
  have hy' : h.IsRat y R (h.rat_integral_def y) := ⟨hy.fin, hy.mean, hy.range, le_rfl⟩
  obtain ⟨w, h_aeval_eq_map, h_bound_result_5, linear_map_diff, h_wd_eq, h_wm_formula⟩ := additive_combinatorics_sieve.Field.submodule_measure_validity.quantize_step hy' hδ le_rfl
  have hm := additive_combinatorics_sieve.Field.submodule_measure_validity.sub_unit_trivial h.toExt
  have hy0 : y.step_mean = 0 := hy.mean
  have hyc : y.is_rat_of = y := additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve hy0
  have hdc : dist w.is_rat_of y ≤ 2 * δ := by
    have e := step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm w y
    rw [hyc] at e
    linarith
  refine ⟨w, h_aeval_eq_map, ⟨h_bound_result_5.1, h_bound_result_5.2.1, h_bound_result_5.2.2⟩, linear_map_diff, h_wd_eq, h_wm_formula, ?_, ?_⟩
  · have e := weighted_triple_approximation.norm_of_projection_le_self w y
    linarith
  · intro ν
    have key : ∀ p ∈ ν.supp, (S p).off y + (S p).b y (ν.n p) ≤
        (S p).off w + (S p).b w (ν.n p) + 4 * δ * ((S p).len + dist (ν.n p) filtration_data_field_galois_approximation.o) := by
      intro p _
      have ho := (S p).offset_lipschitz_on_vanishing_subspace w.is_rat_of y (step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm w) hy0
      rw [← (S p).offset_factors_through_projection w] at ho
      have hb := additive_combinatorics_sieve.b_lipschitz_in_y_additive_combinatorics_sieve (S p).pair_equiv_fin_mul (step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm w) hy0 (ν.lub_value p)
      have hbc : (S p).b w.is_rat_of (ν.n p) = (S p).b w (ν.n p) := by
        have e := (S p).pair_equiv_fin_mul.b_scales_linearly 1 (-w.step_mean) w (ν.n p)
        rw [one_smul, NNReal.coe_one, one_mul] at e
        exact e
      change |(S p).b w.is_rat_of (ν.n p) - (S p).b y (ν.n p)| ≤ dist w.is_rat_of y * dist (ν.n p) filtration_data_field_galois_approximation.o at hb
      rw [hbc] at hb
      have hlen := (S p).approximation_bound_nonneg
      have moller_character_formula : 0 ≤ dist (ν.n p) filtration_data_field_galois_approximation.o := dist_nonneg
      have e1 : dist w.is_rat_of y * (S p).len ≤ 2 * δ * (S p).len := mul_le_mul_of_nonneg_right hdc hlen
      have e2 : dist w.is_rat_of y * dist (ν.n p) filtration_data_field_galois_approximation.o ≤ 2 * δ * dist (ν.n p) filtration_data_field_galois_approximation.o :=
        mul_le_mul_of_nonneg_right hdc moller_character_formula
      have a1 := (abs_le.1 ho).1
      have a2 := (abs_le.1 hb).1
      have a3 : 0 ≤ δ * (S p).len := mul_nonneg hδ.le hlen
      have a_le_t_minus_invR_times_J_with_Q : 0 ≤ δ * dist (ν.n p) filtration_data_field_galois_approximation.o := mul_nonneg hδ.le moller_character_formula
      nlinarith
    have hwt : ∀ p : place_type_measure_minkowski_constructions L, 0 ≤ h.normalized_log_norm_field_ext_galois_submodule p := fun p =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
    have hs : ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * ((S p).off y + (S p).b y (ν.n p)) ≤
        ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * ((S p).off w + (S p).b w (ν.n p) +
          4 * δ * ((S p).len + dist (ν.n p) filtration_data_field_galois_approximation.o)) :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (key p hp) (hwt p)
    have hsplit : ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * ((S p).off w + (S p).b w (ν.n p) +
          4 * δ * ((S p).len + dist (ν.n p) filtration_data_field_galois_approximation.o)) =
        ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * ((S p).off w + (S p).b w (ν.n p)) +
          (4 * δ * ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * (S p).len +
            4 * δ * ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * dist (ν.n p) filtration_data_field_galois_approximation.o) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    simp only [finite_support_family.height_correction, average_gap]
    nlinarith [hs, hsplit, linear_map_diff]

theorem masking_structure.subadditivity_spectral_character_approximation (h : masking_structure L) (y z : h.W.M.F) : norm_from_origin (proj_onto_set (y ⊞₂ z)) ≤ norm_from_origin (proj_onto_set y) + norm_from_origin (proj_onto_set z) := by
  obtain ⟨ih_result, -, hdy⟩ := h.orthogonal_decomposition_properties_field_ext_galois_submodule y
  obtain ⟨theta_nonvanishing, -, det_nonzero⟩ := h.orthogonal_decomposition_properties_field_ext_galois_submodule z
  have hN : is_nonpositive_on_special_set (h.frobenius_power_apply y ⊞₂ h.frobenius_power_apply z) := h.norm_add_nonneg_smul.2.1 _ _ ih_result theta_nonvanishing
  have hp0 : proj_onto_set (h.frobenius_power_apply y ⊞₂ h.frobenius_power_apply z) = 0 := (probabilistic_independence_bounds.zero_iff_projection_zero _).1 hN
  calc norm_from_origin (proj_onto_set (y ⊞₂ z)) ≤ norm_from_origin (proj_onto_set (h.frobenius_power_apply y ⊞₂ h.frobenius_power_apply z)) + dist (y ⊞₂ z) (h.frobenius_power_apply y ⊞₂ h.frobenius_power_apply z) :=
        weighted_triple_approximation.norm_of_projection_le_self _ _
    _ = dist (y ⊞₂ z) (h.frobenius_power_apply y ⊞₂ h.frobenius_power_apply z) := by rw [hp0]; simp [norm_from_origin]
    _ ≤ dist y (h.frobenius_power_apply y) + dist z (h.frobenius_power_apply z) := op_lipschitz _ _ _ _
    _ = norm_from_origin (proj_onto_set y) + norm_from_origin (proj_onto_set z) := by rw [dist_comm y, hdy, dist_comm z, det_nonzero]

end spectral_character_approximation
