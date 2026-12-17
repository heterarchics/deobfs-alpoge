module

public import Proofs.lattice_bilinear_reduction
public import Proofs.bounded_admissible_set
public import Proofs.reduction_map_monotonicity
public import Proofs.periodic_sequence_growth
public import Proofs.sqrt_height_distance_bounds
public import Proofs.path_integral_convergence
public import Proofs.riemann_sum_norm_bounds
public import Proofs.step_function_lattice_metric
public import Proofs.projection_orth_decomp
public import Proofs.lattice_eval_orthogonal
public import Proofs.clamp_quantization_l1

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension.potential_path_bilinear_bound

open MeasureTheory Set
open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {p : place_type_measure_minkowski_constructions L}

theorem potential_difference_integral {cp : ext_group_action_structure h.toExt} (S : dense_embedding_data h cp p) {x z : h.W.M.F} (hxz : x.step_mean = z.step_mean)
    {v : h.W.M.F} {R : ℝ} (boolean_component_weight : step_function_structure_entropy_decomposition_determinant.bounded_support_step v R) (hfin : (range v.step).Finite) :
    inner_product_form (S.residual_map x) (S.residual_map v) - inner_product_form (S.residual_map z) (S.residual_map v) =
      ∫ a, (inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (S.res.red (v.step a))) (S.residual_map x) - inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (S.res.red (v.step a))) (S.residual_map z)) := by
  have h_deriv_on_ratfunc : (S.residual_map x).step_mean = x.step_mean := (S.res.restriction_preserves_invariants x).1
  have h_convolution_2 : (S.residual_map z).step_mean = z.step_mean := (S.res.restriction_preserves_invariants z).1
  have hanti : Antitone (S.residual_map v).step := (S.residual_map v).anti
  have hfr : (range (S.residual_map v).step).Finite := by
    have : range (S.residual_map v).step = S.res.red '' range v.step := by
      ext T; simp [S.res.red_step_commutes]
    rw [this]; exact hfin.image _
  have low : ∀ a ≤ -R, (S.residual_map v).step a = ⊤ := fun a ha => by
    rw [reduction_data_field_valuation_galois.red_step_commutes, boolean_component_weight.low a ha]; exact S.res.red_preserves_top_additive_combinatorics_sieve
  have high : ∀ a ≥ R + 1, (S.residual_map v).step a = ⊥ := fun a ha => by
    rw [reduction_data_field_valuation_galois.red_step_commutes, boolean_component_weight.high a (by linarith)]; exact reduction_data_field_valuation_galois.red_of_bot_is_bot S.res
  have i_two_ge_one := integrable_step_minus_boundary_correction hanti hfr low high (fun T => inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule T) (S.residual_map x))
    (by simp only [step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero, zero_cone_shift_subtraction_properties])
  have alpha_plus_three_le_two_pow_i_two := integrable_step_minus_boundary_correction hanti hfr low high (fun T => inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule T) (S.residual_map z))
    (by simp only [step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero, zero_cone_shift_subtraction_properties])
  rw [inner_symm_normed_cone_structure (S.residual_map x), inner_symm_normed_cone_structure (S.residual_map z), step_function_structure_entropy_decomposition_determinant.eval_as_sup_over_principal_ideals (S.residual_map v) (S.residual_map x),
    step_function_structure_entropy_decomposition_determinant.eval_as_sup_over_principal_ideals (S.residual_map v) (S.residual_map z), step_function_structure_entropy_decomposition_determinant.eq_integral i_two_ge_one, step_function_structure_entropy_decomposition_determinant.eq_integral alpha_plus_three_le_two_pow_i_two,
    ← integral_sub i_two_ge_one alpha_plus_three_le_two_pow_i_two]
  congr 1
  funext a
  simp only [reduction_data_field_valuation_galois.red_step_commutes, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm, h_deriv_on_ratfunc, h_convolution_2, hxz]
  split_ifs <;> ring

theorem potential_path_bound {cp : ext_group_action_structure h.toExt} (S : dense_embedding_data h cp p) {x z w : h.W.M.F} {R c : ℝ} (hR : 0 ≤ R)
    (hw : step_function_structure_entropy_decomposition_determinant.bounded_support_step w R) (hxz : x.step_mean = z.step_mean) (hc : 0 ≤ c)
    (step : ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨
      S.b x (S.base_point (step_function_structure_entropy_decomposition_determinant.of_submodule (w.step a))) ≤ S.b z (S.base_point (step_function_structure_entropy_decomposition_determinant.of_submodule (w.step a))) + c) :
    inner_product_form (S.residual_map x) (S.residual_map w) ≤ inner_product_form (S.residual_map z) (S.residual_map w) + 2 * R * c := by
  have h_abs_m_eq : top_val (S.R.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact S.res.top_val_eq_one_2
  have hmM : top_val (h.W.M.Sub Unit) = 1 := S.pair_equiv_fin_mul.sub_unit_trivial
  have h_deriv_on_ratfunc : (S.residual_map x).step_mean = x.step_mean := (S.res.restriction_preserves_invariants x).1
  have h_convolution_2 : (S.residual_map z).step_mean = z.step_mean := (S.res.restriction_preserves_invariants z).1
  have hχ : ∀ a, inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (S.res.red (w.step a))) (S.residual_map x) -
      inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (S.res.red (w.step a))) (S.residual_map z) ≤ c := by
    intro a
    rcases step a with ht | hb | s
    · rw [ht, S.res.red_preserves_top_additive_combinatorics_sieve, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm, h_deriv_on_ratfunc, h_convolution_2, hxz, sub_self]; exact hc
    · rw [hb, reduction_data_field_valuation_galois.red_of_bot_is_bot, step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero, zero_cone_shift_subtraction_properties, zero_cone_shift_subtraction_properties, sub_self]; exact hc
    have e1 := dense_embedding_data.bilinear_form_reduction_general S.res x (w.step a)
    have e2 := dense_embedding_data.bilinear_form_reduction_general S.res z (w.step a)
    change S.block_diagonal_matrix_house_bound_infrastructure.pair_equiv_fin_mul.b x (S.block_diagonal_matrix_house_bound_infrastructure.pair_equiv_fin_mul.base_point (step_function_structure_entropy_decomposition_determinant.of_submodule (w.step a))) ≤
      S.block_diagonal_matrix_house_bound_infrastructure.pair_equiv_fin_mul.b z (S.block_diagonal_matrix_house_bound_infrastructure.pair_equiv_fin_mul.base_point (step_function_structure_entropy_decomposition_determinant.of_submodule (w.step a))) + c at s
    rw [e1, e2, step_function_structure_entropy_decomposition_determinant.proj_mul_sub h_abs_m_eq, step_function_structure_entropy_decomposition_determinant.proj_mul_sub h_abs_m_eq] at s
    change inner_product_form (S.residual_map x) _ - (S.residual_map x).step_mean * _ ≤ inner_product_form (S.residual_map z) _ - (S.residual_map z).step_mean * _ + c at s
    rw [h_deriv_on_ratfunc, h_convolution_2, hxz, inner_symm_normed_cone_structure (S.residual_map x), inner_symm_normed_cone_structure (S.residual_map z)] at s
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := norm_from_origin x + norm_from_origin z + 2 * c + 1 with hK
  have hK0 : 0 < K := by have := norm_nonneg_normed_cone_structure_3 x; have := norm_nonneg_normed_cone_structure_3 z; positivity
  set δ : ℝ := ε / K with h_det_eq_6
  have hδ : 0 < δ := div_pos hε hK0
  set v : h.W.M.F := w.quantize_step δ 0 hδ with v_def_2
  have boolean_component_weight : step_function_structure_entropy_decomposition_determinant.bounded_support_step v (R + δ) := hw.quantize_step hδ
  have hfin : (range v.step).Finite := hw.step_approx_finite_range hδ
  have reduce_polynomial_identity_to_S : ∀ a, ∃ b, v.step a = w.step b := fun a => ⟨_, rfl⟩
  have I := potential_difference_integral S hxz boolean_component_weight hfin
  have J := step_function_structure_entropy_decomposition_determinant.bounded_support_step.integral_bound_by_relation boolean_component_weight (by positivity) hfin
    (fun T => inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (S.res.red T)) (S.residual_map x) - inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (S.res.red T)) (S.residual_map z))
    (by simp only [reduction_data_field_valuation_galois.red_of_bot_is_bot, step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero, zero_cone_shift_subtraction_properties, sub_self])
    (by simp only [S.res.red_preserves_top_additive_combinatorics_sieve, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm, h_deriv_on_ratfunc, h_convolution_2, hxz, sub_self])
    (c := c) (fun a => by obtain ⟨b, hb⟩ := reduce_polynomial_identity_to_S a; rw [hb]; exact hχ b)
  have hd : dist (S.residual_map w) (S.residual_map v) ≤ δ := by
    refine (S.res.dist_nonexpanding_under w v).trans ?_
    have := step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities.approx_point_within_delta hδ (θ := 0) w
    rwa [hmM, Real.sqrt_one, mul_one] at this
  have l1 := additive_combinatorics_sieve.inner_lipschitz_in_second_arg (S.residual_map w) (S.residual_map v) (S.residual_map x)
  have choice_q_H_pi_bound := additive_combinatorics_sieve.inner_lipschitz_in_second_arg (S.residual_map v) (S.residual_map w) (S.residual_map z)
  rw [dist_comm] at choice_q_H_pi_bound
  rw [(S.res.restriction_preserves_invariants x).2] at l1
  rw [(S.res.restriction_preserves_invariants z).2] at choice_q_H_pi_bound
  rw [inner_symm_normed_cone_structure (S.residual_map x) (S.residual_map w), inner_symm_normed_cone_structure (S.residual_map z) (S.residual_map w)]
  rw [inner_symm_normed_cone_structure (S.residual_map x) (S.residual_map v), inner_symm_normed_cone_structure (S.residual_map z) (S.residual_map v)] at I
  have hx0 := norm_nonneg_normed_cone_structure_3 x
  have norm_nonneg_z := norm_nonneg_normed_cone_structure_3 z
  have m1 : dist (S.residual_map w) (S.residual_map v) * norm_from_origin x ≤ δ * norm_from_origin x := mul_le_mul_of_nonneg_right hd hx0
  have double_poly_map : dist (S.residual_map w) (S.residual_map v) * norm_from_origin z ≤ δ * norm_from_origin z := mul_le_mul_of_nonneg_right hd norm_nonneg_z
  have h_delta_lower_bound : δ * K = ε := by rw [h_det_eq_6]; field_simp
  have : δ * norm_from_origin x + δ * norm_from_origin z + 2 * δ * c ≤ ε := by
    rw [← h_delta_lower_bound, hK]; nlinarith
  nlinarith [I, J]

end spectral_character_approximation.matroid_extension.potential_path_bilinear_bound
