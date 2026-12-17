import Proofs.dual_extension_height

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.dual_extension_main_theorem
open NumberField Height MvPolynomial Module elimination_height_bounds

namespace number_field_inequalities

theorem log_discriminant_nonneg_field_lift_inequalities (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem multivariate_polynomial_quantity_nonneg {ι τ F : Type} [Fintype ι] [Field F] [NumberField F] (ρ : ι → MvPolynomial τ F) :
    0 ≤ log_height_of_polynomial_family ρ :=
  logHeight_nonneg _

theorem fin_one_equiv_complement_characterization {τ : Type} {P : τ → Prop} (s : Fin 1 ≃ {t : τ // ¬ P t}) (t : τ) :
    P t ↔ t ≠ (s 0).1 := by
  constructor
  · intro h he
    exact (s 0).2 (he ▸ h)
  · intro h
    by_contra hP
    apply h
    have he := s.apply_symm_apply ⟨t, hP⟩
    rw [Subsingleton.elim (s.symm ⟨t, hP⟩) 0] at he
    exact (congrArg Subtype.val he).symm

theorem real_inequality_bound_number_field_inequalities {k U q a b hc hz P L bN bL cN supported_by_K_only : ℝ} (hc0 : 0 ≤ hc) (norm_nonneg_z : 0 ≤ hz) (hL : 0 ≤ L)
    (hk : k ≤ U) (imaginary_part_inequality : a ≤ 1) (hab : a ≤ b) (hB : bN ≤ bL) (hC : cN ≤ supported_by_K_only) :
    k * hc + (q + 1) * hz + a * (hc + hz) + P + bN * L + cN ≤
      (q + 1 + b) * hz + (U + 1) * hc + P + bL * L + supported_by_K_only := by
  have h1 : k * hc ≤ U * hc := mul_le_mul_of_nonneg_right hk hc0
  have h2 : a * hc ≤ hc := mul_le_of_le_one_left hc0 imaginary_part_inequality
  have h3 : a * hz ≤ b * hz := mul_le_mul_of_nonneg_right hab norm_nonneg_z
  have h4 : bN * L ≤ bL * L := mul_le_mul_of_nonneg_right hB hL
  linarith

end number_field_inequalities

open number_field_inequalities in
theorem main_theorem_hypotheses_bundle_proved : number_field_inequalities := by
  intro hDE h_ideal_restrict_eq h_log_height_3 adjoin_le_sup poly_eval_hypothesis hUS h_bound_48 b_lt_h formally_smooth_4 h_finite_dim_field bounded_lie_approx h_le_submodule zero_and_unit_vectors 𝒟 e B C h_extra_10 n ι τ F _ _ _ _ Λ ρ z total_coeff_degree h_second_component_3 hι hτ hhom hΛ house_zero_eq_zero_house_function_and_theta_polynomials
  classical
  obtain ⟨h_card_eq, h_j_bound_5⟩ := hUS n ι τ F ρ hι hτ hhom
  obtain ⟨j, S, h_sum_def, hmax⟩ := bounded_lie_approx _ F Sum.isLeft (Sum.elim (coeff_extraction_map_dual_extension_main_theorem ρ) z) e (shifted_poly_bound_height_bound_growth_functions n)
  obtain ⟨v, boolean_component_weight⟩ := hDE _ F _ _ _ S
  have term_ctkoem : j ≤ shifted_poly_bound_height_bound_growth_functions n := h_sum_def ▸ S.D.card_le_univ.trans h_card_eq
  have h_param_10 : shifted_poly_bound_height_bound_growth_functions n ≤ iterate_grow e (shifted_poly_bound_height_bound_growth_functions n) j := h_finite_dim_field.1 _ _ _
  have h_aeval_lift_poly : ∀ i, aeval (Sum.elim (coeff_extraction_map_dual_extension_main_theorem ρ) z) (lift_poly_to_extended_vars ρ i) = 0 := fun i =>
    (h_bound_48 ι τ F ρ z 0 i).1.trans (house_zero_eq_zero_house_function_and_theta_polynomials i)
  obtain ⟨htan, h_tangent_bound⟩ := h_le_submodule _ F Sum.isLeft _ e (shifted_poly_bound_height_bound_growth_functions n) j S v ι (lift_poly_to_extended_vars ρ) boolean_component_weight h_sum_def hmax h_j_bound_5 h_aeval_lift_poly
  have height_one_integral_cond := (h_log_height_3 zero_and_unit_vectors 𝒟 e B C h_extra_10 _ F Sum.isLeft (Sum.elim (coeff_extraction_map_dual_extension_main_theorem ρ) z) _ S v (Sum.inr '' Λ) boolean_component_weight
    (h_second_component_3.imp_right fun h => by rw [h, Set.image_empty]) (h_card_eq.trans h_param_10) total_coeff_degree
    (by rintro _ ⟨t, ht, rfl⟩; exact hΛ t ht)).resolve_left h_tangent_bound
  by_cases hz : z = 0
  · left
    rw [hz, logHeight_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (multivariate_polynomial_quantity_nonneg ρ) (Nat.cast_nonneg _))
  obtain ⟨q, s, hs0, hind, h_deformation⟩ := adjoin_le_sup h_ideal_restrict_eq _ τ F (coeff_extraction_map_dual_extension_main_theorem ρ) z _ S v Λ boolean_component_weight hz
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · left
    have hiso := poly_eval_hypothesis _ τ F (coeff_extraction_map_dual_extension_main_theorem ρ) z _ S (s 0) (h_card_eq.trans h_param_10) hs0 (fun t => fin_one_equiv_complement_characterization s t)
    refine hiso.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (multivariate_polynomial_quantity_nonneg ρ) (Nat.cast_nonneg _)))
    exact_mod_cast h_finite_dim_field.2.2.1 _ _ (h_finite_dim_field.2.1 e _ j _ term_ctkoem)
  · right
    refine ⟨q, fun k => v (.inr (s k.succ)) ∘ .inr, hq, ?_, hind, ?_⟩
    · intro k i
      have h_generic : Sum.inr (s k.succ).1 ∉ S.D := (s k.succ).2
      have h_dual_result_2 := (h_ideal_restrict_eq _ F Sum.isLeft _ _ S v boolean_component_weight).1 _ h_generic rfl
      have h := (h_bound_48 ι τ F ρ z (v (.inr (s k.succ))) i).2 (fun k' => h_dual_result_2 _ rfl)
      rw [htan _ h_generic rfl i] at h
      exact h.symm
    · have bilinear_form_sub_left := formally_smooth_4 _ τ F (coeff_extraction_map_dual_extension_main_theorem ρ) z S.D q s
      obtain ⟨h1, h2, h3⟩ := b_lt_h _ τ F (coeff_extraction_map_dual_extension_main_theorem ρ) z Λ
      rw [Fintype.sum_bool, h1, h2, h3] at height_one_integral_cond
      refine h_deformation.trans (height_one_integral_cond.trans ?_)
      have hκ : (Fintype.card (Σ i, (ρ i).support) : ℝ) ≤ shifted_poly_bound_height_bound_growth_functions n := by
        rw [Fintype.card_sum] at h_card_eq
        exact_mod_cast (Nat.le_add_right _ _).trans h_card_eq
      have hnN : (n : ℝ) ≤ iterate_grow e (shifted_poly_bound_height_bound_growth_functions n) j := by
        exact_mod_cast (Nat.le_add_right n 3).trans ((h_finite_dim_field.2.2.2.2 n).trans h_param_10)
      have hab : (1 / (iterate_grow e (shifted_poly_bound_height_bound_growth_functions n) j + 1) : ℝ) ≤ 1 / (n + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have imaginary_part_inequality : (1 / (iterate_grow e (shifted_poly_bound_height_bound_growth_functions n) j + 1) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg (iterate_grow e (shifted_poly_bound_height_bound_growth_functions n) j) : (0 : ℝ) ≤ _)]
      have hB : (B (iterate_grow e (shifted_poly_bound_height_bound_growth_functions n) j) (finrank ℚ F) : ℝ) ≤ lift e B n (finrank ℚ F) := by
        exact_mod_cast h_finite_dim_field.2.2.2.1 e B n _ j term_ctkoem
      have hC : (C (iterate_grow e (shifted_poly_bound_height_bound_growth_functions n) j) (finrank ℚ F) : ℝ) ≤ lift e C n (finrank ℚ F) := by
        exact_mod_cast h_finite_dim_field.2.2.2.1 e C n _ j term_ctkoem
      have key := real_inequality_bound_number_field_inequalities (q := q) (P := defect_sum_over_finite_places (fun _ => ()) Λ z) (logHeight_nonneg (coeff_extraction_map_dual_extension_main_theorem ρ))
        (logHeight_nonneg z) (log_discriminant_nonneg_field_lift_inequalities F) hκ imaginary_part_inequality hab hB hC
      have hc : logHeight (coeff_extraction_map_dual_extension_main_theorem ρ) = log_height_of_polynomial_family ρ := rfl
      rw [hc] at key bilinear_form_sub_left ⊢
      linarith

end bounded_height_framework.decomposition_data_divisor_weight_renamings.dual_extension_main_theorem
