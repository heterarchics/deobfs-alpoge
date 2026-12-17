module
public import Proofs.diophantine_bound_params
public import Proofs.bounded_height_computation

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem log_of_mvpoly_expression_nonneg (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ Real.log (continuity_law_structure Φ) := by
  rcases Finset.eq_empty_or_nonempty Φ.support with h | ⟨m, hm⟩
  · simp [continuity_law_structure, h]
  · apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ |(Φ.coeff m : ℝ)| := by
      have h0 : Φ.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h0
    unfold continuity_law_structure
    exact h1.trans (Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun i _ => abs_nonneg _) hm)

theorem integer_expression_nonneg (a b : ℕ) (x y : ℤ) : 0 ≤ weighted_max_norm a b x y :=
  le_max_of_le_left (Real.rpow_nonneg (abs_nonneg _) _)

theorem condition_monotone_in_beta {a b δ : ℕ} {β β' C0 C1 : ℝ} {Φ : MvPolynomial (Fin 2) ℤ} (hβ : β' ≤ β) (valuation_compat_3 : 1 ≤ C0)
    (spectrum_map_comp : 0 ≤ C1) (h : height_bounded_by a b δ β' C0 C1 Φ) : height_bounded_by a b δ β C0 C1 Φ := by
  intro x y hm hX
  have hL := log_of_mvpoly_expression_nonneg Φ
  have nonvanishing_log_representation : 1 ≤ Real.log (weighted_max_norm a b x y) := le_trans (by nlinarith [mul_nonneg spectrum_map_comp hL]) hX
  have hpos : 0 < weighted_max_norm a b x y := by
    rcases (integer_expression_nonneg a b x y).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at nonvanishing_log_representation; linarith
  have hX1 : 1 ≤ weighted_max_norm a b x y := by
    by_contra hc
    push_neg at hc
    have := Real.log_neg hpos hc
    linarith
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (h x y hm hX)

theorem main_conjecture_single_constant_implication (h : main_conjecture_diophantine_approximation_bounds_3_3) : main_conjecture_single_constant := by
  intro a b δ β hβ hβ' Φ hΦ
  obtain ⟨C0, C1, hC⟩ := h a b δ β hβ hβ'
  refine ⟨C0 + C1 * Real.log (continuity_law_structure Φ), fun x y hxy hX => hC Φ hΦ x y hxy ?_⟩
  simpa using hX

theorem existence_of_smoothness_parameters {tower_height : ℕ → ℕ} (hM : existence_of_smoothness_bounded_height_framework_3) (hC : cover_property_bounded_height_framework tower_height) (k : ℕ) (hk : 3 ≤ k) :
    ∃ J₀ Q : ℕ, witt_vector_submodule_bounds (Fin 3) Unit Unit 2 1 k J₀ Q := by
  obtain ⟨𝒯, hT, h⟩ := hC (Fin 3) Unit Unit 2 1 k (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega)
  obtain ⟨J₀, Q, hH⟩ := uniform_J0Q_exists hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

theorem hypotheses_imply_main_conjecture_diophantine_approximation_bounds_3 (hP : parameter_existence_diophantine_approximation_bounds_3) (hL : main_implication_diophantine_approximation_bounds_3)
    (hk : ∀ k : ℕ, 3 ≤ k → ∃ J₀ Q : ℕ, witt_vector_submodule_bounds (Fin 3) Unit Unit 2 1 k J₀ Q) : main_conjecture_diophantine_approximation_bounds_3_3 := by
  intro a b δ β hβ h_delta_4
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hβ
  by_cases hd : 0 < a ∧ a ≤ b ∧ a + b < δ
  · obtain ⟨K, e, μ, hG, hN⟩ := hP a b δ n hd.1 hd.2.1 hd.2.2 (by linarith)
    obtain ⟨J₀, Q, hC⟩ := hk _ hG.1
    refine ⟨(J₀ : ℝ) + 1, (Q : ℝ) + 1, fun Φ hΦ => condition_monotone_in_beta hn.le ?_ (by positivity)
      (hL a b δ n _ K J₀ Q e μ hd.1 hd.2.1 hd.2.2 hG hN hC Φ hΦ)⟩
    have := (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)
    linarith
  · exact ⟨0, 0, fun Φ hΦ => absurd ⟨hΦ.pos, hΦ.le, hΦ.sigma_tendsto_at_top⟩ hd⟩

theorem polynomial_condition_with_bound {B : ℕ → ℕ} (hB : finite_type_bound_property B) (hP : parameter_existence_diophantine_approximation_bounds_3) (hL : main_implication_diophantine_approximation_bounds_3) {a b δ n : ℕ}
    (hn : 1 / ((n : ℝ) + 1) ≤ δ - threshold_value_diophantine_approximation_bounds_3 a b δ) (Φ : MvPolynomial (Fin 2) ℤ) (hΦ : matrix_step_function_data_structure a b δ Φ) :
    height_bounded_by a b δ (1 / ((n : ℝ) + 1)) (b_bound_plus_one B a b δ n) (b_bound_plus_one_alt B a b δ n) Φ := by
  obtain ⟨K, e, μ, hG, hN⟩ := hP a b δ n hΦ.pos hΦ.le hΦ.sigma_tendsto_at_top hn
  have k_at_least_three : 3 ≤ delta_n_eighth_power δ n := hG.1
  have hC := hB (Fin 3) Unit Unit 2 1 (delta_n_eighth_power δ n) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega)
  have := hL a b δ n _ K _ _ e μ hΦ.pos hΦ.le hΦ.sigma_tendsto_at_top hG hN hC Φ hΦ
  simpa [b_bound_plus_one, b_bound_plus_one_alt] using this

theorem bounds_satisfy_finite_type_property {B : ℕ → ℕ} (hB : finite_type_bound_property B) (hP : parameter_existence_diophantine_approximation_bounds_3) (hL : main_implication_diophantine_approximation_bounds_3) : computable_bivariate_diophantine_bound_with_params (b_bound_plus_one B) (b_bound_plus_one_alt B) :=
  fun _ _ _ _ hn Φ hΦ => polynomial_condition_with_bound hB hP hL hn Φ hΦ

theorem four_tuple_predicate_is_computable : Computable fun q : ℕ × ℕ × ℕ × ℕ => delta_n_eighth_power q.2.2.1 q.2.2.2 := by
  have hδ : Computable fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hn : Computable fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  exact computable_pow_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework hδ (computable_mul_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 3) hδ) (computable_const_bound_expression_positivity 4)) (computable_add_bounded_height_framework hn (computable_const_bound_expression_positivity 1)))) (computable_const_bound_expression_positivity 2)) (computable_const_bound_expression_positivity 8)

theorem pair_predicate_is_computable : Computable fun q : ℕ × ℕ => delta_n_eighth_power q.1 q.2 :=
  computable_pow_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework Computable.fst (computable_mul_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 3) Computable.fst) (computable_const_bound_expression_positivity 4))
    (computable_add_bounded_height_framework Computable.snd (computable_const_bound_expression_positivity 1)))) (computable_const_bound_expression_positivity 2)) (computable_const_bound_expression_positivity 8)

theorem computable_bounds_imply_bivariate_diophantine_bound {B : ℕ → ℕ} (tower_height_base : Computable B) (h : computable_bivariate_diophantine_bound_with_params (b_bound_plus_one B) (b_bound_plus_one_alt B)) : exists_computable_bivariate_diophantine_bound := by
  have c0 : Computable fun q : ℕ × ℕ × ℕ × ℕ => b_bound_plus_one B q.1 q.2.1 q.2.2.1 q.2.2.2 := computable_add_bounded_height_framework (tower_height_base.comp four_tuple_predicate_is_computable) (computable_const_bound_expression_positivity 1)
  have c1 : Computable fun q : ℕ × ℕ × ℕ × ℕ => b_bound_plus_one_alt B q.1 q.2.1 q.2.2.1 q.2.2.2 := computable_add_bounded_height_framework (tower_height_base.comp four_tuple_predicate_is_computable) (computable_const_bound_expression_positivity 1)
  exact ⟨_, _, c0, c1, fun a b δ n hn Φ hΦ => h a b δ n hn Φ hΦ⟩

theorem computable_bounds_imply_joint_diophantine_bound {B : ℕ → ℕ} (tower_height_base : Computable B) (h : joint_diophantine_bound_with_params (c0_bound (b_bound_plus_one B)) (c1_bound (b_bound_plus_one_alt B))) : exists_computable_joint_diophantine_bound := by
  have c0 : Computable fun q : ℕ × ℕ => c0_bound (b_bound_plus_one B) q.1 q.2 :=
    computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (tower_height_base.comp pair_predicate_is_computable) (computable_const_bound_expression_positivity 1)) (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 4) Computable.fst) (computable_add_bounded_height_framework Computable.snd (computable_const_bound_expression_positivity 1))))
      (computable_const_bound_expression_positivity 4)
  have c1 : Computable fun q : ℕ × ℕ => c1_bound (b_bound_plus_one_alt B) q.1 q.2 :=
    computable_add_bounded_height_framework (computable_add_bounded_height_framework (tower_height_base.comp pair_predicate_is_computable) (computable_const_bound_expression_positivity 1)) (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 4) (computable_add_bounded_height_framework Computable.fst (computable_const_bound_expression_positivity 1)))
      (computable_add_bounded_height_framework Computable.snd (computable_const_bound_expression_positivity 1)))
  exact ⟨_, _, c0, c1, fun d n hd hn => h d n hd hn⟩

theorem six_minus_twice_beta_shift_identity (β : ℝ) : 6 - 2 * beta_shift β = 6 - Real.sqrt 30 - β := by
  unfold beta_shift
  have h : Real.sqrt 30 = 2 * Real.sqrt (15 / 2) := by
    rw [show (30 : ℝ) = 2 ^ 2 * (15 / 2) by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  linarith

theorem relation_implies_diophantine_approximation_bounds_3 {β schwarz_form_and_metric_smoothness : ℝ} (hX : cubic_thue_morse_lower_bound β schwarz_form_and_metric_smoothness) : discriminant_bound_property_diophantine_approximation_bounds_3 β schwarz_form_and_metric_smoothness := by
  intro c x y hD hF h_log_height_nonneg_4
  have hs := binary_cubic_covariant_identity c x y
  have kernel_nonzero : 4 * binary_cubic_hessian c x y ^ 3 ≠ binary_cubic_jacobian c x y ^ 2 := by
    intro he
    have h0 : 27 * binary_cubic_discriminant c * binary_cubic_form c x y ^ 2 = 0 := by rw [← hs, he]; ring
    rcases mul_eq_zero.1 h0 with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · norm_num at h2
      · exact hD h2
    · exact hF (pow_eq_zero_iff (by norm_num) |>.1 h1)
  have key := (hX (binary_cubic_hessian c x y) (binary_cubic_jacobian c x y)).2 kernel_nonzero h_log_height_nonneg_4
  have e2 : ((4 * binary_cubic_hessian c x y ^ 3 - binary_cubic_jacobian c x y ^ 2 : ℤ) : ℝ) = 27 * (binary_cubic_discriminant c : ℝ) * (binary_cubic_form c x y : ℝ) ^ 2 := by
    rw [hs]; push_cast; ring
  rw [six_minus_twice_beta_shift_identity]
  refine lt_of_lt_of_eq key ?_
  rw [e2, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (binary_cubic_form c x y : ℝ)), abs_of_pos (by norm_num : (0 : ℝ) < 27)]

theorem cubic_thue_morse_implies_discriminant_bound_diophantine_approximation_bounds_3 (h : exists_cubic_thue_morse_bound) : discriminant_bound_exists :=
  fun β hβ hβ' => (h β hβ hβ').imp fun _ hX => relation_implies_diophantine_approximation_bounds_3 hX

theorem sequence_properties_conjunction {schwarz_form_and_metric_smoothness : ℕ → ℕ} (hH : computable_cubic_thue_morse_bound schwarz_form_and_metric_smoothness) (cone_element_from_finset : beta_condition_implies_two_properties) : uniform_dual_height_bound schwarz_form_and_metric_smoothness ∧ sequence_of_bounds schwarz_form_and_metric_smoothness := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have hf := relation_implies_diophantine_approximation_bounds_3 (hH n hn)
    exact ⟨hf, (cone_element_from_finset _ _ (by positivity) hn hf).1⟩
  · exact (cone_element_from_finset _ _ (by positivity) hn (relation_implies_diophantine_approximation_bounds_3 (hH n hn))).2

theorem implies_conjunction_diophantine_approximation_bounds_3 (h : discriminant_bound_exists) (cone_element_from_finset : beta_condition_implies_two_properties) : root_approximation_exists ∧ exists_bound_for_beta :=
  ⟨fun β hβ hβ' => (h β hβ hβ').imp fun schwarz_form_and_metric_smoothness hX => (cone_element_from_finset β schwarz_form_and_metric_smoothness hβ hβ' hX).1,
   fun β hβ hβ' => (h β hβ hβ').imp fun schwarz_form_and_metric_smoothness hX => (cone_element_from_finset β schwarz_form_and_metric_smoothness hβ hβ' hX).2⟩

end bounded_height_framework.diophantine_approximation_bounds_2
