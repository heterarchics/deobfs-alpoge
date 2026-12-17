import Proofs.growth_bound_algebra

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.P
open matrix_quadratic_form_bounds Matrix Complex
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym restrict_upper transcendence_flatness_framework)
variable {g : ℕ}

theorem auxiliary_structure_hypotheses_transcendence_flatness_framework.to_nat_primrec {M : ℕ} (h : auxiliary_structure_hypotheses_transcendence_flatness_framework g M) : 0 < M := lt_of_lt_of_le (Nat.two_pow_pos _) h.1
theorem auxiliary_structure_hypotheses_transcendence_flatness_framework.iterate_R_ge_two {M : ℕ} (h : auxiliary_structure_hypotheses_transcendence_flatness_framework g M) : 2 ∣ M := dvd_trans ⟨2, rfl⟩ h.2

theorem four_R_le_A1R (weighted_step_sum : analytic_framework_hypotheses) (analytic_framework_implies_fourier_decomposition : fourier_decomposition_existence) (bilinear_decomposition_holds : bilinear_decomposition_property) {M : ℕ} (hM : auxiliary_structure_hypotheses_transcendence_flatness_framework g M) (c : separating_model_data g M) :
    ∃ z : (separating_model_data g M × separating_model_data g M × separating_model_data g M) × (Fin 4 → separating_model_data g M) → ℂ, ∀ v ∈ transcendence_flatness_framework g, ∀ s t : congruent_mod_n g,
      tau_condition M c (int_weight_to_lie s) v * section_retraction_structure M 0 0 (int_weight_to_lie t) v * section_retraction_structure M 0 (fun i => c i) 1 v * spec_condition_a M v =
      ∑ d, z d * (tau_condition M (d.2 0) (int_weight_to_lie ((1 / 2 : ℂ) • (s + t))) v * tau_condition M (d.2 1) (int_weight_to_lie ((1 / 2 : ℂ) • (s + t))) v *
        (tau_condition M (d.2 2) (int_weight_to_lie ((1 / 2 : ℂ) • (s - t))) v * tau_condition M (d.2 3) (int_weight_to_lie ((1 / 2 : ℂ) • (s - t))) v)) := by
  obtain ⟨z0, p0, h0⟩ := analytic_framework_implies_fourier_decomposition g M 0 0 hM.to_nat_primrec hM.iterate_R_ge_two
  obtain ⟨integer_matrix_one, p1, h1⟩ := analytic_framework_implies_fourier_decomposition g M 0 (fun i => c i) hM.to_nat_primrec hM.iterate_R_ge_two
  have : ∀ a : separating_model_data g M × separating_model_data g M × separating_model_data g M, ∃ Z : (Fin 4 → separating_model_data g M) → ℂ, ∀ v ∈ transcendence_flatness_framework g, ∀ s t : congruent_mod_n g,
      tau_condition M c (int_weight_to_lie s) v * (z0 a.1 * tau_condition M a.1 (int_weight_to_lie t) v) * (integer_matrix_one a.2.1 * tau_condition M a.2.1 1 v) * (z0 a.2.2 * tau_condition M a.2.2 1 v) =
      ∑ d, Z d * (tau_condition M (d 0) (int_weight_to_lie ((1 / 2 : ℂ) • (s + t))) v * tau_condition M (d 1) (int_weight_to_lie ((1 / 2 : ℂ) • (s + t))) v *
        (tau_condition M (d 2) (int_weight_to_lie ((1 / 2 : ℂ) • (s - t))) v * tau_condition M (d 3) (int_weight_to_lie ((1 / 2 : ℂ) • (s - t))) v)) := by
    rintro ⟨a, b, e⟩
    by_cases h : z0 a * integer_matrix_one b * z0 e = 0
    · refine ⟨0, fun v _ s t => ?_⟩
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      linear_combination tau_condition M c (int_weight_to_lie s) v * tau_condition M a (int_weight_to_lie t) v * tau_condition M b 1 v * tau_condition M e 1 v * h
    · simp only [mul_eq_zero, not_or] at h
      obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := bilinear_decomposition_holds g M ![c, a, b, e] hM.to_nat_primrec hM.iterate_R_ge_two fun i => by
        have matrix_right_inverse := p0 a h.1.1 i
        have matrix_left_inverse := p1 b h.1.2 i
        have unit_shift_lemma := p0 e h.2 i
        simp only [Fin.sum_univ_four, Pi.zero_apply] at matrix_right_inverse unit_shift_lemma ⊢
        show 2 ∣ (c i : ℕ) + a i + b i + e i
        omega
      refine ⟨fun d => z0 a * integer_matrix_one b * z0 e * Z d, fun v boolean_component_weight s t => ?_⟩
      have k : tau_condition M c (int_weight_to_lie s) v * tau_condition M a (int_weight_to_lie t) v * tau_condition M b 1 v * tau_condition M e 1 v = _ := one_point_weighted_sum_probabilistic_independence_bounds v boolean_component_weight s t
      simp only [mul_assoc (z0 a * integer_matrix_one b * z0 e), ← Finset.mul_sum]
      rw [← k]; ring
  choose Z one_point_weighted_sum_probabilistic_independence_bounds using this
  refine ⟨fun d => Z d.1 d.2, fun v boolean_component_weight s t => ?_⟩
  rw [Fintype.sum_prod_type, spec_condition_a, h0 _ (character_is_polynomial weighted_step_sum t) v boolean_component_weight, h1 _ (const_one_is_polynomial weighted_step_sum) v boolean_component_weight, h0 _ (const_one_is_polynomial weighted_step_sum) v boolean_component_weight]
  simp only [← one_point_weighted_sum_probabilistic_independence_bounds _ v boolean_component_weight s t, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

variable (M : ℕ)
def linearized_direction_value (w : congruent_mod_n g) (v : upper_triangle_function g) (u : congruent_mod_n g) : ℂ := u ⬝ᵥ (shifted_basis_orthogonal M v)⁻¹ *ᵥ w
def quadratic_form_value_of_w (w : congruent_mod_n g) (v : upper_triangle_function g) : ℂ := w ⬝ᵥ h_lift_zmod M v *ᵥ w
def successor_index_selector (μ : (congruent_mod_n g → ℂ) → upper_triangle_function g → ℂ) (w : congruent_mod_n g) (v : upper_triangle_function g) : ℕ → ℂ → ℂ := commutation_with (quadratic_form_value_of_w M w v) (spec_condition_a M v) fun k x =>
  μ (fun u => (u ⬝ᵥ (shifted_basis_orthogonal M v)⁻¹ *ᵥ w) ^ k * exp (u ⬝ᵥ x • (shifted_basis_orthogonal M v)⁻¹ *ᵥ w)) v
def hermite_polynomial_family (w : congruent_mod_n g) (v : upper_triangle_function g) : ℕ → congruent_mod_n g → ℂ
  | 0 => 1
  | 1 => linearized_direction_value M w v
  | 2 => fun u => linearized_direction_value M w v u ^ 2 - quadratic_form_value_of_w M w v * 1
  | 3 => fun u => linearized_direction_value M w v u ^ 3 - 3 * quadratic_form_value_of_w M w v * linearized_direction_value M w v u
  | _ + 4 => fun u => linearized_direction_value M w v u ^ 4 - 6 * quadratic_form_value_of_w M w v * linearized_direction_value M w v u ^ 2 + 3 * quadratic_form_value_of_w M w v ^ 2 * 1
variable {M}
theorem hermite_polynomial_family_satisfies_property (weighted_step_sum : analytic_framework_hypotheses) (w : congruent_mod_n g) (v : upper_triangle_function g) : ∀ k, maximal_ideal_lift_condition (hermite_polynomial_family M w v k)
  | 0 => const_one_is_polynomial weighted_step_sum
  | 1 => linear_form_is_polynomial weighted_step_sum _
  | 2 => poly_fun_sub_is_polynomial weighted_step_sum (moderate_growth_pow weighted_step_sum (linear_form_is_polynomial weighted_step_sum _) 2) (const_satisfies_growth weighted_step_sum _)
  | 3 => poly_fun_sub_is_polynomial weighted_step_sum (moderate_growth_pow weighted_step_sum (linear_form_is_polynomial weighted_step_sum _) 3) (moderate_growth_mul weighted_step_sum (const_satisfies_growth weighted_step_sum _) (linear_form_is_polynomial weighted_step_sum _))
  | _ + 4 => moderate_growth_add weighted_step_sum (poly_fun_sub_is_polynomial weighted_step_sum (moderate_growth_pow weighted_step_sum (linear_form_is_polynomial weighted_step_sum _) 4) (moderate_growth_mul weighted_step_sum (const_satisfies_growth weighted_step_sum _) (moderate_growth_pow weighted_step_sum (linear_form_is_polynomial weighted_step_sum _) 2)))
      (const_satisfies_growth weighted_step_sum _)

theorem moment_generating_ratio_formula (weighted_step_sum : analytic_framework_hypotheses) {μ : (congruent_mod_n g → ℂ) → upper_triangle_function g → ℂ} (hμ : mu_axioms μ) (w : congruent_mod_n g) {v : upper_triangle_function g} (boolean_component_weight : v ∈ transcendence_flatness_framework g) (k : ℕ)
    (hk : k < 5) : successor_index_selector M μ w v k 0 = μ (hermite_polynomial_family M w v k) v / spec_condition_a M v := by
  have y : maximal_ideal_lift_condition (linearized_direction_value M w v) := linear_form_is_polynomial weighted_step_sum _
  have c := fun z => const_satisfies_growth (g := g) weighted_step_sum z
  have o : μ (fun _ => 1) v = μ 1 v := rfl
  interval_cases k
  · simp [successor_index_selector, commutation_with, hermite_polynomial_family, o]
  · simp only [successor_index_selector, commutation_with, hermite_polynomial_family]; simp; rfl
  · simp only [hermite_polynomial_family]
    rw [hμ.sub' weighted_step_sum boolean_component_weight (moderate_growth_pow weighted_step_sum y 2) (c _), hμ.sandwich_mul_distrib]
    simp only [successor_index_selector, commutation_with, linearized_direction_value]; simp [sub_eq_add_neg]
  · simp only [hermite_polynomial_family]
    rw [hμ.sub' weighted_step_sum boolean_component_weight (moderate_growth_pow weighted_step_sum y 3) (moderate_growth_mul weighted_step_sum (c _) y), hμ.sandwich_mul_distrib]
    simp only [successor_index_selector, commutation_with]; simp [sub_eq_add_neg]; rfl
  · simp only [hermite_polynomial_family]
    rw [hμ.add' boolean_component_weight (poly_fun_sub_is_polynomial weighted_step_sum (moderate_growth_pow weighted_step_sum y 4) (moderate_growth_mul weighted_step_sum (c _) (moderate_growth_pow weighted_step_sum y 2))) (c _),
      hμ.sub' weighted_step_sum boolean_component_weight (moderate_growth_pow weighted_step_sum y 4) (moderate_growth_mul weighted_step_sum (c _) (moderate_growth_pow weighted_step_sum y 2)), hμ.sandwich_mul_distrib, hμ.sandwich_mul_distrib]
    simp only [successor_index_selector, commutation_with, linearized_direction_value]; simp [sub_eq_add_neg]

theorem linearized_direction_expansion (w : congruent_mod_n g) (v : upper_triangle_function g) (u : congruent_mod_n g) : linearized_direction_value M w v u = ∑ i, w i * tau_scales_unit_v M v i u := by
  rw [linearized_direction_value, dotProduct_mulVec, dotProduct_comm]; rfl

theorem nonvanishing_of_opaque_evaluation (twisted_eval_hom : p_henselian_separation_property) (hM : auxiliary_structure_hypotheses_transcendence_flatness_framework g M) {v : upper_triangle_function g} (boolean_component_weight : v ∈ divisibility_structure g) (c : fin_g_coproduct g → ℕ) : section_retraction_structure M 0 c 1 v ≠ 0 := by
  simpa [exp_decay_factor] using ((twisted_eval_hom g M hM).2.2 v boolean_component_weight).1 none none c

theorem quartic_hermite_vanishing (weighted_step_sum : analytic_framework_hypotheses) (twisted_eval_hom : p_henselian_separation_property) (hM : auxiliary_structure_hypotheses_transcendence_flatness_framework g M) (w : congruent_mod_n g) {v : upper_triangle_function g} (boolean_component_weight : v ∈ divisibility_structure g) :
    section_retraction_structure M 0 0 (hermite_polynomial_family M w v 2) v = 0 := by
  have hH := member_implies_in_span weighted_step_sum boolean_component_weight
  have f := weighted_sum_is_polynomial weighted_step_sum hM 0 0
  have h0 : spec_condition_a M v ≠ 0 := nonvanishing_of_opaque_evaluation twisted_eval_hom hM boolean_component_weight 0
  set W := (shifted_basis_orthogonal M v)⁻¹ *ᵥ w with hW
  have e1 : (fun u => linearized_direction_value M w v u ^ 2) = fun u : congruent_mod_n g => ∑ p : Fin g × Fin g, W p.1 * W p.2 * (u p.1 * u p.2) := by
    funext u
    rw [linearized_direction_value, ← hW, sq, dotProduct, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : quadratic_form_value_of_w M w v = W ⬝ᵥ factorial_power_bound_inductive_growth_and_conjugacy_bounds M v *ᵥ W := by
    rw [quadratic_form_value_of_w, h_lift_zmod, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec w, vecMul_transpose]
  simp only [hermite_polynomial_family]
  rw [f.sub' weighted_step_sum hH (moderate_growth_pow weighted_step_sum (show maximal_ideal_lift_condition (linearized_direction_value M w v) from linear_form_is_polynomial weighted_step_sum _) 2) (const_satisfies_growth weighted_step_sum _), f.sandwich_mul_distrib, e1,
    f.height_sum_le_bounded_arithmetic_instances_3 weighted_step_sum hH _ (fun p : Fin g × Fin g => W p.1 * W p.2) fun p => moderate_growth_mul weighted_step_sum (coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum p.1) (coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum p.2), e2, sub_eq_zero, Fintype.sum_prod_type]
  show _ = _ * spec_condition_a M v
  simp only [dotProduct, mulVec, factorial_power_bound_inductive_growth_and_conjugacy_bounds, of_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by field_simp

theorem hermite_moment_ratio_continuity (weighted_step_sum : analytic_framework_hypotheses) (analytic_framework_implies_fourier_decomposition : fourier_decomposition_existence) (bilinear_decomposition_holds : bilinear_decomposition_property) (twisted_eval_hom : p_henselian_separation_property) (hM : auxiliary_structure_hypotheses_transcendence_flatness_framework g M) (w : congruent_mod_n g) (c : separating_model_data g M) (k : ℕ) (hk : k < 5) :
    transcendental_witness (real_to_complex M) 90 fun v => tau_condition M c (hermite_polynomial_family M w v k) v / spec_condition_a M v := by
  let a : separating_model_data g M → ℕ → upper_triangle_function g → ℂ := fun c k v => successor_index_selector M (tau_condition M c) w v k 0
  have idempotent_commutes_with_a : ∀ c k, k < 5 → ∀ v ∈ divisibility_structure g, a c k v = tau_condition M c (hermite_polynomial_family M w v k) v / spec_condition_a M v := fun c k hk v boolean_component_weight =>
    moment_generating_ratio_formula weighted_step_sum (coeff_function_is_polynomial weighted_step_sum M c) w (member_implies_in_span weighted_step_sum boolean_component_weight) k hk
  have a0 : ∀ c, transcendental_witness (real_to_complex M) 1 (a c 0) := fun c => (transcendental_witness.projection_2 (φ := real_to_complex M) (Sum.inl c)).congr fun v boolean_component_weight => idempotent_commutes_with_a c 0 (by norm_num) v boolean_component_weight
  have a1 : ∀ c, transcendental_witness (real_to_complex M) 1 (a c 1) := fun c =>
    (transcendental_witness.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun i => (transcendental_witness.projection_2 (φ := real_to_complex M) (.inr (.inl (c, i)))).sandwich_mul_distrib (w i)).congr fun v boolean_component_weight => by
      rw [idempotent_commutes_with_a c 1 (by norm_num) v boolean_component_weight, hermite_polynomial_family, funext (linearized_direction_expansion w v), (coeff_function_is_polynomial weighted_step_sum M c).height_sum_le_bounded_arithmetic_instances_3 weighted_step_sum (member_implies_in_span weighted_step_sum boolean_component_weight) _ _ (matrix_coefficient_is_polynomial weighted_step_sum M v),
        Finset.sum_div]
      simp only [real_to_complex, mul_div_assoc]
  have K : ∀ c, ∃ z : (separating_model_data g M × separating_model_data g M × separating_model_data g M) × (Fin 4 → separating_model_data g M) → ℂ, ∀ v ∈ divisibility_structure g,
      let G := fun (d : _ × (Fin 4 → separating_model_data g M)) k => probability_x (successor_index_selector M (tau_condition M (d.2 0)) w v) (successor_index_selector M (tau_condition M (d.2 1)) w v) k 0
      let G' := fun (d : _ × (Fin 4 → separating_model_data g M)) k => probability_x (successor_index_selector M (tau_condition M (d.2 2)) w v) (successor_index_selector M (tau_condition M (d.2 3)) w v) k 0
      let r := real_to_complex M (.inr (.inr ((none, none), c))) v
      a c 2 v = (∑ d, z d * (G d 1 * G' d 1)) * r ∧ a c 3 v = (∑ d, z d * (1 / 2 * (G d 2 * G' d 1 + G d 1 * G' d 2))) * r ∧
        a c 4 v = (∑ d, z d * (1 / 4 * (G d 3 * G' d 1 + 2 * (G d 2 * G' d 2) + G d 1 * G' d 3))) * r := by
    intro c
    obtain ⟨z, hz⟩ := four_R_le_A1R weighted_step_sum analytic_framework_implies_fourier_decomposition bilinear_decomposition_holds hM c
    refine ⟨z, fun v boolean_component_weight => ?_⟩
    have hH := member_implies_in_span weighted_step_sum boolean_component_weight
    have h0 : spec_condition_a M v ≠ 0 := nonvanishing_of_opaque_evaluation twisted_eval_hom hM boolean_component_weight 0
    have h1 := nonvanishing_of_opaque_evaluation twisted_eval_hom hM boolean_component_weight fun i => c i
    have ch : ∀ {μ}, mu_axioms μ → matrix_inverse_data (successor_index_selector M μ w v) 4 := fun f => matrix_inverse_data.commutation_with _ _ fun k x => f.gen _ k v hH x
    have c_k_in_T := fun c => ch (coeff_function_is_polynomial weighted_step_sum M c)
    obtain ⟨matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := mem_open_map_mul z (section_retraction_structure M 0 (fun i => c i) 1 v / spec_condition_a M v) (c_k_in_T c) (ch (weighted_sum_is_polynomial weighted_step_sum hM 0 0))
      (fun d => (c_k_in_T (d.2 0)).probability_x (c_k_in_T (d.2 1))) (fun d => (c_k_in_T (d.2 2)).probability_x (c_k_in_T (d.2 3)))
      (by rw [moment_generating_ratio_formula weighted_step_sum (weighted_sum_is_polynomial weighted_step_sum hM 0 0) w hH 0 (by norm_num)]; exact div_self h0)
      (by rw [moment_generating_ratio_formula weighted_step_sum (weighted_sum_is_polynomial weighted_step_sum hM 0 0) w hH 2 (by norm_num), quartic_hermite_vanishing weighted_step_sum twisted_eval_hom hM w boolean_component_weight, zero_div]) fun s t => by
        have q := hz v hH (s • (shifted_basis_orthogonal M v)⁻¹ *ᵥ w) (t • (shifted_basis_orthogonal M v)⁻¹ *ᵥ w)
        rw [← add_smul, ← sub_smul, smul_smul, smul_smul, show 1 / 2 * (s + t) = (s + t) / 2 by ring,
          show 1 / 2 * (s - t) = (s + -1 * t) / 2 by ring] at q
        have ge : exp (-quadratic_form_value_of_w M w v * s ^ 2 / 2) * exp (-quadratic_form_value_of_w M w v * t ^ 2 / 2) =
            exp (-quadratic_form_value_of_w M w v * ((s + t) / 2) ^ 2 / 2) ^ 2 * exp (-quadratic_form_value_of_w M w v * ((s + -1 * t) / 2) ^ 2 / 2) ^ 2 := by
          simp only [sq (exp _), ← exp_add]; congr 1; ring
        have e0 : ∀ μ x, successor_index_selector M μ w v 0 x = exp (-quadratic_form_value_of_w M w v * x ^ 2 / 2) * μ (int_weight_to_lie (x • (shifted_basis_orthogonal M v)⁻¹ *ᵥ w)) v / spec_condition_a M v :=
          fun μ x => by simp only [successor_index_selector, commutation_with, pow_zero, one_mul]; rfl
        simp only [probability_x, e0]
        calc _ = exp (-quadratic_form_value_of_w M w v * s ^ 2 / 2) * exp (-quadratic_form_value_of_w M w v * t ^ 2 / 2) / spec_condition_a M v ^ 4 * (_ * _ * _ * spec_condition_a M v) := ?_
          _ = _ := by
            rw [q, ge, Finset.mul_sum]
            exact Finset.sum_congr rfl fun d _ => by ring
        field_simp
    have r : ∀ x y : ℂ, x * (section_retraction_structure M 0 (fun i => c i) 1 v / spec_condition_a M v) = y → x = y * real_to_complex M (.inr (.inr ((none, none), c))) v := by
      rintro x _ rfl
      simp only [real_to_complex, exp_decay_factor, Option.elim, add_zero]
      field_simp
    exact ⟨r _ _ matrix_left_inverse, r _ _ (unit_shift_lemma.trans (Finset.sum_congr rfl fun d _ => by ring)),
      r _ _ (pair_four_eq_neg_2.trans (Finset.sum_congr rfl fun d _ => by ring))⟩
  choose z hz using K
  have g1 := fun c d => ((a1 c).mul (a0 d)).add ((a0 c).mul (a1 d))
  have a2 : ∀ c, transcendental_witness (real_to_complex M) 5 (a c 2) := fun c =>
    ((transcendental_witness.height_sum_le_bounded_arithmetic_instances_3 _ fun d => ((g1 _ _).mul (g1 _ _)).sandwich_mul_distrib (z c d)).mul (transcendental_witness.projection_2 _)).congr fun v boolean_component_weight => (hz c v boolean_component_weight).1
  have g2 := fun c d => (((a2 c).mul (a0 d)).add (((a1 c).mul (a1 d)).sandwich_mul_distrib 2).mono).add ((a0 c).mul (a2 d))
  have a3 : ∀ c, transcendental_witness (real_to_complex M) 9 (a c 3) := fun c =>
    ((transcendental_witness.height_sum_le_bounded_arithmetic_instances_3 _ fun d => ((((g2 _ _).mul (g1 _ _)).add ((g1 _ _).mul (g2 _ _))).sandwich_mul_distrib _).sandwich_mul_distrib (z c d)).mul (transcendental_witness.projection_2 _)).congr
      fun v boolean_component_weight => (hz c v boolean_component_weight).2.1
  have eta2_over_eta3_cubed := fun c d => ((((a3 c).mul (a0 d)).add (((a2 c).mul (a1 d)).sandwich_mul_distrib 3).mono).add
    (((a1 c).mul (a2 d)).sandwich_mul_distrib 3).mono).add ((a0 c).mul (a3 d))
  have a_le_t_minus_invR_times_J_with_Q : transcendental_witness (real_to_complex M) 13 (a c 4) :=
    ((transcendental_witness.height_sum_le_bounded_arithmetic_instances_3 _ fun d => (((((eta2_over_eta3_cubed _ _).mul (g1 _ _)).add (((g2 _ _).mul (g2 _ _)).sandwich_mul_distrib 2)).add
      ((g1 _ _).mul (eta2_over_eta3_cubed _ _))).sandwich_mul_distrib _).sandwich_mul_distrib (z c d)).mul (transcendental_witness.projection_2 _)).congr fun v boolean_component_weight => (hz c v boolean_component_weight).2.2
  refine transcendental_witness.congr ?_ fun v boolean_component_weight => (idempotent_commutes_with_a c k hk v boolean_component_weight).symm
  interval_cases k
  exacts [(a0 c).mono, (a1 c).mono, (a2 c).mono, (a3 c).mono, a_le_t_minus_invR_times_J_with_Q.mono]

theorem boundedness_of_ratios_implies_composite_bundle : implies_boundedness_of_ratios_theta_series_analytic_framework_2 := by
  intro weighted_step_sum analytic_framework_implies_fourier_decomposition bilinear_decomposition_holds twisted_eval_hom g M hM c i j k l
  have to_mvpolynomial : ∀ (n m : ℕ) (z : Fin n → ℂ) (w : Fin n → congruent_mod_n g) (F : upper_triangle_function g → congruent_mod_n g → ℂ), m < 5 →
      (∀ v u, F v u = ∑ r, z r * hermite_polynomial_family M (w r) v m u) → transcendental_witness (real_to_complex M) 90 fun v => tau_condition M c (F v) v / spec_condition_a M v :=
    fun n m z w F hm e => (transcendental_witness.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun r => (hermite_moment_ratio_continuity weighted_step_sum analytic_framework_implies_fourier_decomposition bilinear_decomposition_holds twisted_eval_hom hM (w r) c m hm).sandwich_mul_distrib (z r)).congr fun v boolean_component_weight => by
      rw [funext (e v), (coeff_function_is_polynomial weighted_step_sum M c).height_sum_le_bounded_arithmetic_instances_3 weighted_step_sum (member_implies_in_span weighted_step_sum boolean_component_weight) _ _ fun r => hermite_polynomial_family_satisfies_property weighted_step_sum (w r) v m, Finset.sum_div]
      simp only [mul_div_assoc]
  let e : Fin g → congruent_mod_n g := fun i => Pi.single i 1
  have one_le_y_x : ∀ v i u, u ⬝ᵥ (shifted_basis_orthogonal M v)⁻¹ *ᵥ e i = tau_scales_unit_v M v i u := fun v i u => by
    rw [dotProduct_mulVec]; simp [e, tau_scales_unit_v]
  have h1 : ∀ v i j, e i ⬝ᵥ h_lift_zmod M v *ᵥ e j = h_lift_zmod M v i j := fun v i j => by simp [e]
  refine ⟨to_mvpolynomial 2 2 ![1 / 4, -1 / 4] ![e i + e j, e i - e j] _ (by norm_num) fun v u => ?_,
    to_mvpolynomial 4 3 ![1 / 24, -1 / 24, -1 / 24, 1 / 24] ![e i + e j + e k, e i + e j - e k, e i - e j + e k, e i - e j - e k] _
      (by norm_num) fun v u => ?_,
    to_mvpolynomial 8 4 ![1 / 192, -1 / 192, -1 / 192, 1 / 192, -1 / 192, 1 / 192, 1 / 192, -1 / 192]
      ![e i + e j + e k + e l, e i + e j + e k - e l, e i + e j - e k + e l, e i + e j - e k - e l,
        e i - e j + e k + e l, e i - e j + e k - e l, e i - e j - e k + e l, e i - e j - e k - e l] _
      (by norm_num) fun v u => ?_⟩
  all_goals
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, hermite_polynomial_family, linearized_direction_value, quadratic_form_value_of_w, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen, mulVec_add,
      mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, one_le_y_x, h1, matrix_entry_symmetry M v i j, matrix_entry_symmetry M v i k,
      matrix_entry_symmetry M v i l, matrix_entry_symmetry M v j k, matrix_entry_symmetry M v j l, matrix_entry_symmetry M v k l]
    ring

end approximation_growth_bounds.P
