import Proofs.bounded_height_approximation
import Proofs.polynomial_coefficient_abs_sum
import Proofs.directional_derivative_pderiv

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open scheme_height_bounds scheme_height_bounds.main_approximation_theorem Module NumberField special_subvariety_dynamical_conjectures MvPolynomial Height main_implies_statement
open scoped Classical

theorem main_result_116 : derivative_approx_to_injective_approx_implication := by
  rintro ⟨c₀, matrix_product_identity_implication, hD⟩
  have h_chain_tails_2 : admissible_growth fun p : ℕ × ℕ × ℕ × positive_real => Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms p.2.1) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    fun_prop
  have hc1 : ∀ d s : ℕ, (1 : ℝ) ≤ (Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms s) + 1) * (2 * d + 4) := fun d s =>
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  have cartan_element_bracket_action : admissible_growth fun p : ℕ × ℕ × ℕ × positive_real => mk_positive_real (p.2.2.2.val / ((Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms p.2.1) + 1) * (2 * p.1 + 4))) :=
    admissible_growth.bounded_ratio_of_bounded_functions (by fun_prop) ((h_chain_tails_2.nat_coe_real.real_add (.const 1)).real_mul (by fun_prop)) fun p => hc1 p.1 p.2.1
  refine ⟨fun p => c₀ (Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms p.2.1), max p.1 p.2.1, p.2.2.1 + 6,
    mk_positive_real (p.2.2.2.val / ((Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms p.2.1) + 1) * (2 * p.1 + 4)))),
    matrix_product_identity_implication.comp (h_chain_tails_2.prod_mk_2 (admissible_growth.prod_mk_2 (by fun_prop) (admissible_growth.prod_mk_2 (by fun_prop) cartan_element_bracket_action))), fun d s A ε hε a₀ hA => ?_⟩
  have hc : (0 : ℝ) < (Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms s) + 1) * (2 * d + 4) := by positivity
  obtain ⟨Z, morphism_evaluation_at_points, hZc, H⟩ := hD (extended_index_type_sieve_bilinear_intersection_axioms s) (A.image (rename .inl) ∪
    Finset.univ.image (fun π : Fin s × Fin s => X (.inr (.inl π)) - (X (.inl π.1) - X (.inl π.2))) ∪
    Finset.univ.image fun τ : Fin s × Fin s × Fin s =>
      X (.inr (.inr τ)) * X (.inr (.inl (τ.1, τ.2.2))) - X (.inr (.inl (τ.1, τ.2.1)))) (max d s) _ (div_pos hε hc)
      (a₀ + 6) (fun p hp => by
        simp only [Finset.mem_union, Finset.mem_image] at hp
        rcases hp with (⟨q, hq, rfl⟩ | ⟨π, -, rfl⟩) | ⟨τ, -, rfl⟩
        · exact (mv_poly_coeff_nat_abs_sum.height_rename_le_mv_poly_coeff_nat_abs_sum _ q).trans ((hA q hq).trans (Nat.le_add_right _ _))
        · refine (mv_poly_coeff_nat_abs_sum.height_sub_le _ _).trans ((Nat.add_le_add_left (mv_poly_coeff_nat_abs_sum.height_sub_le _ _) _).trans ?_)
          rw [mv_poly_coeff_nat_abs_sum.height_X_eq_two, mv_poly_coeff_nat_abs_sum.height_X_eq_two, mv_poly_coeff_nat_abs_sum.height_X_eq_two]
          omega
        · refine (mv_poly_coeff_nat_abs_sum.height_sub_le _ _).trans ((Nat.add_le_add_right (mv_poly_coeff_nat_abs_sum.height_X_mul_X_le_three _ _) _).trans ?_)
          rw [mv_poly_coeff_nat_abs_sum.height_X_eq_two]
          omega)
  refine ⟨Z, morphism_evaluation_at_points, hZc, fun E _ _ b hd hb corollary_Q => ?_⟩
  have bilinear_form_action_on_basis := pair_difference_nonzero b hb
  obtain ⟨r, U, h1, h2, h3, h4, h5⟩ := H E (scaled_y0 b) (hd.trans (le_max_left _ _)) (by
    rintro (i | π | τ)
    exacts [corollary_Q i, bilinear_form_action_on_basis π, div_ne_zero (bilinear_form_action_on_basis _) (bilinear_form_action_on_basis _)])
  have e1 : ∀ a (π : Fin s × Fin s), π.1 ≠ π.2 →
      conditional_on_K_parameters b (fun i => U a (.inl i)) π = U a (.inr (.inl π)) / scaled_y0 b (.inr (.inl π)) := fun a π hπ => by
    have := h1 a _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ π))))
      (by simp [scaled_y0, pair_difference_element, hπ])
    change ratio_pair _ _ _ = 0 at this
    rw [directional_derivative_subtractive_directional_derivative_and_nonarchimedean_bounds, directional_derivative_subtractive_directional_derivative_and_nonarchimedean_bounds, directional_derivative_of_variable_directional_derivative_and_nonarchimedean_bounds, directional_derivative_of_variable_directional_derivative_and_nonarchimedean_bounds, directional_derivative_of_variable_directional_derivative_and_nonarchimedean_bounds, sub_eq_zero] at this
    simp [conditional_on_K_parameters, this, scaled_y0, pair_difference_element, hπ]
  have e0 : ∀ a (π : Fin s × Fin s), π.1 = π.2 → conditional_on_K_parameters b (fun i => U a (.inl i)) π = 0 := fun a π hπ => by
    simp [conditional_on_K_parameters, hπ]
  have e2 : ∀ a i j l, j ≠ i → l ≠ i → conditional_on_K_parameters b (fun i => U a (.inl i)) (i, j) - conditional_on_K_parameters b (fun i => U a (.inl i)) (i, l) =
      U a (.inr (.inr (i, j, l))) / scaled_y0 b (.inr (.inr (i, j, l))) := fun a i j l hj hl => by
    have := h1 a _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j, l))))
      (by simp [scaled_y0, bilinear_form_action_on_basis])
    change ratio_pair _ _ _ = 0 at this
    rw [directional_derivative_subtractive_directional_derivative_and_nonarchimedean_bounds, valuation_mul_valuation_and_integral_decomposition, directional_derivative_of_variable_directional_derivative_and_nonarchimedean_bounds, directional_derivative_of_variable_directional_derivative_and_nonarchimedean_bounds, directional_derivative_of_variable_directional_derivative_and_nonarchimedean_bounds, sub_eq_zero, aeval_X, aeval_X] at this
    rw [e1 a (i, j) hj.symm, e1 a (i, l) hl.symm, ← this]
    have := bilinear_form_action_on_basis (i, j)
    have := bilinear_form_action_on_basis (i, l)
    simp only [scaled_y0, Sum.elim_inr, Sum.elim_inl]
    field_simp
    ring
  refine ⟨r, fun a i => U a (.inl i), ⟨fun a p hp h => ?_, fun n hn T => ?_⟩, fun φ i j h a => h3 φ (.inl i) (.inl j) h a,
    fun v a => ?_, fun w p hp hw => ?_⟩
  · have := h1 a _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)))
      (by rw [aeval_rename]; exact h)
    change ratio_pair _ _ _ = 0 at this
    rwa [directional_derivative_rename] at this
  · exact h2 n (hn.trans (le_max_right _ _)) (.inl ∘ T)
  · have h0 : 0 ≤ ∑ i, logHeight₁ (b i) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
    have reduction_coordinate_height_dichotomy : ∀ l, v (U a l / scaled_y0 b l) ≤ Real.exp (ε * (∑ i, logHeight₁ (b i) + 1)) := fun l => by
      refine (h4 v a l).trans (Real.exp_le_exp.2 ?_)
      have := Finset.sum_le_card_nsmul Finset.univ _ _ fun l _ => log_height_bound_extended_family b d hd l
      rw [nsmul_eq_mul, Finset.card_univ] at this
      rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_assoc]
      refine mul_le_mul_of_nonneg_left (this.trans ?_) hε.le
      have : (0 : ℝ) ≤ (2 * d + 4) * (∑ i, logHeight₁ (b i) + 1) := by positivity
      nlinarith
    refine ⟨fun i => reduction_coordinate_height_dichotomy (.inl i), fun π => ?_⟩
    by_cases hπ : π.1 = π.2
    · rw [e0 a π hπ, map_zero]; positivity
    · rw [e1 a π hπ]; exact reduction_coordinate_height_dichotomy _
  · obtain ⟨ρ, hρ, reduction_coordinate_height_dichotomy⟩ := h5 ⟨p, hp⟩
    clear H h1 h2 h3 h4 h5
    choose c hc1 norm_inv_two_complex_le_one hc3 using reduction_coordinate_height_dichotomy w hw
    have frame_derivative_formula : IsNonarchimedean w.1 := w.add_le
    have h7 : ∀ a, w.1 (p * ρ a) ≤ 1 := fun a => nonarchimedean_p_mul_rho_bound w.1 frame_derivative_formula p hp hw (ρ a) (hρ a)
    have z_sub_x_ne_zero := fun a l => entropy_subadditive w.1 frame_derivative_formula hw (h7 a) (hc3 l a)
    have h_sub_ne_zero : ∀ a i, w.1 (p * U a (.inl i)) = w.1 (p * (U a (.inl i) / scaled_y0 b (.inl i))) * w.1 (b i) := fun a i => by
      rw [← map_mul, mul_assoc]
      exact congrArg (fun y => w.1 (p * y)) (div_mul_cancel₀ _ (corollary_Q i)).symm
    refine ⟨⟨fun a => ρ a, fun π => if π.1 = π.2 then 0 else c (.inr (.inl π)), h7, fun π => ?_, fun a π => ?_⟩,
      fun a i => ?_, fun a i hi => ?_, fun a i j l hj hl h => ?_⟩
    · dsimp only
      split_ifs
      exacts [by simp, hc1 _]
    · dsimp only
      split_ifs with hπ
      · rw [e0 a π hπ]; simp
      · rw [e1 a π hπ]; exact hc3 _ a
    · exact (h_sub_ne_zero a i).trans_le (mul_le_of_le_one_left (w.1.nonneg _) ((z_sub_x_ne_zero a _).1 (hc1 _)))
    · refine (h_sub_ne_zero a i).trans_lt ?_
      rw [show w.1 (b i) = 1 from hi, mul_one]
      exact (z_sub_x_ne_zero a _).2 (norm_inv_two_complex_le_one (.inl i) hi)
    · rw [e2 a i j l hj hl]
      refine (z_sub_x_ne_zero a _).2 (norm_inv_two_complex_le_one _ ?_)
      have := bilinear_form_action_on_basis (i, l)
      simp only [pair_difference_element, hl.symm, if_false] at this
      simp only [scaled_y0, Sum.elim_inr, pair_difference_element, hj.symm, hl.symm, if_false, map_div₀, h]
      exact div_self (w.pos_iff.2 this).ne'

end bounded_height_framework.algebraic_independence_bounding
