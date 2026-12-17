import Proofs.growth_bound_algebra

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.P
open matrix_quadratic_form_bounds Matrix Complex
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym main_result_3_2 transcendence_flatness_framework)
variable {g : ℕ}

theorem delta_integrality_condition.to_nat_primrec {M : ℕ} (h : delta_integrality_condition g M) : 0 < M := lt_of_lt_of_le (Nat.two_pow_pos _) h.1
theorem delta_integrality_condition.computable_binary_composition_computable_function_closure_5 {M : ℕ} (h : delta_integrality_condition g M) : 2 ∣ M := dvd_trans ⟨2, rfl⟩ h.2

theorem step_5a17_reduction (weighted_step_sum : analytic_framework_hypotheses) (linear_combination_polynomials : box_closure_properties) (bilinear_decomposition_holds : bilinear_decomposition_property) {M : ℕ} (hM : delta_integrality_condition g M) (c : extended_index_type_sieve_bilinear_intersection_axioms g M) :
    ∃ z : (extended_index_type_sieve_bilinear_intersection_axioms g M × extended_index_type_sieve_bilinear_intersection_axioms g M × extended_index_type_sieve_bilinear_intersection_axioms g M) × (Fin 4 → extended_index_type_sieve_bilinear_intersection_axioms g M) → ℂ, ∀ v ∈ transcendence_flatness_framework g, ∀ s t : analytic_group_data g,
      theta_shifted_by_characteristic M c (int_mv_polynomial_eval s) v * relation_data_fast_growing_bounds_algebraic M 0 0 (int_mv_polynomial_eval t) v * relation_data_fast_growing_bounds_algebraic M 0 (fun i => c i) 1 v * spec_condition_a M v =
      ∑ d, z d * (theta_shifted_by_characteristic M (d.2 0) (int_mv_polynomial_eval ((1 / 2 : ℂ) • (s + t))) v * theta_shifted_by_characteristic M (d.2 1) (int_mv_polynomial_eval ((1 / 2 : ℂ) • (s + t))) v *
        (theta_shifted_by_characteristic M (d.2 2) (int_mv_polynomial_eval ((1 / 2 : ℂ) • (s - t))) v * theta_shifted_by_characteristic M (d.2 3) (int_mv_polynomial_eval ((1 / 2 : ℂ) • (s - t))) v)) := by
  obtain ⟨z0, p0, h0⟩ := linear_combination_polynomials g M 0 0 hM.to_nat_primrec hM.computable_binary_composition_computable_function_closure_5
  obtain ⟨term_one_x, p1, h1⟩ := linear_combination_polynomials g M 0 (fun i => c i) hM.to_nat_primrec hM.computable_binary_composition_computable_function_closure_5
  have : ∀ a : extended_index_type_sieve_bilinear_intersection_axioms g M × extended_index_type_sieve_bilinear_intersection_axioms g M × extended_index_type_sieve_bilinear_intersection_axioms g M, ∃ Z : (Fin 4 → extended_index_type_sieve_bilinear_intersection_axioms g M) → ℂ, ∀ v ∈ transcendence_flatness_framework g, ∀ s t : analytic_group_data g,
      theta_shifted_by_characteristic M c (int_mv_polynomial_eval s) v * (z0 a.1 * theta_shifted_by_characteristic M a.1 (int_mv_polynomial_eval t) v) * (term_one_x a.2.1 * theta_shifted_by_characteristic M a.2.1 1 v) * (z0 a.2.2 * theta_shifted_by_characteristic M a.2.2 1 v) =
      ∑ d, Z d * (theta_shifted_by_characteristic M (d 0) (int_mv_polynomial_eval ((1 / 2 : ℂ) • (s + t))) v * theta_shifted_by_characteristic M (d 1) (int_mv_polynomial_eval ((1 / 2 : ℂ) • (s + t))) v *
        (theta_shifted_by_characteristic M (d 2) (int_mv_polynomial_eval ((1 / 2 : ℂ) • (s - t))) v * theta_shifted_by_characteristic M (d 3) (int_mv_polynomial_eval ((1 / 2 : ℂ) • (s - t))) v)) := by
    rintro ⟨a, b, e⟩
    by_cases h : z0 a * term_one_x b * z0 e = 0
    · refine ⟨0, fun v _ s t => ?_⟩
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      linear_combination theta_shifted_by_characteristic M c (int_mv_polynomial_eval s) v * theta_shifted_by_characteristic M a (int_mv_polynomial_eval t) v * theta_shifted_by_characteristic M b 1 v * theta_shifted_by_characteristic M e 1 v * h
    · simp only [mul_eq_zero, not_or] at h
      obtain ⟨Z, morphism_evaluation_at_points⟩ := bilinear_decomposition_holds g M ![c, a, b, e] hM.to_nat_primrec hM.computable_binary_composition_computable_function_closure_5 fun i => by
        have nat_index_eq := p0 a h.1.1 i
        have pair_two_eq_add := p1 b h.1.2 i
        have pair_three_eq_mul := p0 e h.2 i
        simp only [Fin.sum_univ_four, Pi.zero_apply] at nat_index_eq pair_three_eq_mul ⊢
        show 2 ∣ (c i : ℕ) + a i + b i + e i
        omega
      refine ⟨fun d => z0 a * term_one_x b * z0 e * Z d, fun v ratio_le_sum_cross s t => ?_⟩
      have k : theta_shifted_by_characteristic M c (int_mv_polynomial_eval s) v * theta_shifted_by_characteristic M a (int_mv_polynomial_eval t) v * theta_shifted_by_characteristic M b 1 v * theta_shifted_by_characteristic M e 1 v = _ := morphism_evaluation_at_points v ratio_le_sum_cross s t
      simp only [mul_assoc (z0 a * term_one_x b * z0 e), ← Finset.mul_sum]
      rw [← k]; ring
  choose Z morphism_evaluation_at_points using this
  refine ⟨fun d => Z d.1 d.2, fun v ratio_le_sum_cross s t => ?_⟩
  rw [Fintype.sum_prod_type, spec_condition_a, h0 _ (character_is_polynomial weighted_step_sum t) v ratio_le_sum_cross, h1 _ (const_one_is_polynomial weighted_step_sum) v ratio_le_sum_cross, h0 _ (const_one_is_polynomial weighted_step_sum) v ratio_le_sum_cross]
  simp only [← morphism_evaluation_at_points _ v ratio_le_sum_cross s t, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

variable (M : ℕ)
def linearized_direction_value (w : analytic_group_data g) (v : upper_triangle_function g) (u : analytic_group_data g) : ℂ := u ⬝ᵥ (theta_matrix_first_moment M v)⁻¹ *ᵥ w
def quadratic_form_value_of_w (w : analytic_group_data g) (v : upper_triangle_function g) : ℂ := w ⬝ᵥ place_product_bound M v *ᵥ w
def moment_generating_function (μ : (analytic_group_data g → ℂ) → upper_triangle_function g → ℂ) (w : analytic_group_data g) (v : upper_triangle_function g) : ℕ → ℂ → ℂ := gauss_weighted_transform (quadratic_form_value_of_w M w v) (spec_condition_a M v) fun k x =>
  μ (fun u => (u ⬝ᵥ (theta_matrix_first_moment M v)⁻¹ *ᵥ w) ^ k * exp (u ⬝ᵥ x • (theta_matrix_first_moment M v)⁻¹ *ᵥ w)) v
def hermite_polynomial_family (w : analytic_group_data g) (v : upper_triangle_function g) : ℕ → analytic_group_data g → ℂ
  | 0 => 1
  | 1 => linearized_direction_value M w v
  | 2 => fun u => linearized_direction_value M w v u ^ 2 - quadratic_form_value_of_w M w v * 1
  | 3 => fun u => linearized_direction_value M w v u ^ 3 - 3 * quadratic_form_value_of_w M w v * linearized_direction_value M w v u
  | _ + 4 => fun u => linearized_direction_value M w v u ^ 4 - 6 * quadratic_form_value_of_w M w v * linearized_direction_value M w v u ^ 2 + 3 * quadratic_form_value_of_w M w v ^ 2 * 1
variable {M}
theorem hermite_polynomial_family_satisfies_property (weighted_step_sum : analytic_framework_hypotheses) (w : analytic_group_data g) (v : upper_triangle_function g) : ∀ k, test_data (hermite_polynomial_family M w v k)
  | 0 => const_one_is_polynomial weighted_step_sum
  | 1 => linear_form_is_polynomial weighted_step_sum _
  | 2 => poly_fun_sub_is_polynomial weighted_step_sum (moderate_growth_pow weighted_step_sum (linear_form_is_polynomial weighted_step_sum _) 2) (const_satisfies_growth weighted_step_sum _)
  | 3 => poly_fun_sub_is_polynomial weighted_step_sum (moderate_growth_pow weighted_step_sum (linear_form_is_polynomial weighted_step_sum _) 3) (moderate_growth_mul weighted_step_sum (const_satisfies_growth weighted_step_sum _) (linear_form_is_polynomial weighted_step_sum _))
  | _ + 4 => moderate_growth_add weighted_step_sum (poly_fun_sub_is_polynomial weighted_step_sum (moderate_growth_pow weighted_step_sum (linear_form_is_polynomial weighted_step_sum _) 4) (moderate_growth_mul weighted_step_sum (const_satisfies_growth weighted_step_sum _) (moderate_growth_pow weighted_step_sum (linear_form_is_polynomial weighted_step_sum _) 2)))
      (const_satisfies_growth weighted_step_sum _)

theorem moment_generating_ratio_formula (weighted_step_sum : analytic_framework_hypotheses) {μ : (analytic_group_data g → ℂ) → upper_triangle_function g → ℂ} (hμ : mu_axioms μ) (w : analytic_group_data g) {v : upper_triangle_function g} (ratio_le_sum_cross : v ∈ transcendence_flatness_framework g) (k : ℕ)
    (hk : k < 5) : moment_generating_function M μ w v k 0 = μ (hermite_polynomial_family M w v k) v / spec_condition_a M v := by
  have y : test_data (linearized_direction_value M w v) := linear_form_is_polynomial weighted_step_sum _
  have c := fun z => const_satisfies_growth (g := g) weighted_step_sum z
  have o : μ (fun _ => 1) v = μ 1 v := rfl
  interval_cases k
  · simp [moment_generating_function, gauss_weighted_transform, hermite_polynomial_family, o]
  · simp only [moment_generating_function, gauss_weighted_transform, hermite_polynomial_family]; simp; rfl
  · simp only [hermite_polynomial_family]
    rw [hμ.sub' weighted_step_sum ratio_le_sum_cross (moderate_growth_pow weighted_step_sum y 2) (c _), hμ.mu_smul]
    simp only [moment_generating_function, gauss_weighted_transform, linearized_direction_value]; simp [sub_eq_add_neg]
  · simp only [hermite_polynomial_family]
    rw [hμ.sub' weighted_step_sum ratio_le_sum_cross (moderate_growth_pow weighted_step_sum y 3) (moderate_growth_mul weighted_step_sum (c _) y), hμ.mu_smul]
    simp only [moment_generating_function, gauss_weighted_transform]; simp [sub_eq_add_neg]; rfl
  · simp only [hermite_polynomial_family]
    rw [hμ.add' ratio_le_sum_cross (poly_fun_sub_is_polynomial weighted_step_sum (moderate_growth_pow weighted_step_sum y 4) (moderate_growth_mul weighted_step_sum (c _) (moderate_growth_pow weighted_step_sum y 2))) (c _),
      hμ.sub' weighted_step_sum ratio_le_sum_cross (moderate_growth_pow weighted_step_sum y 4) (moderate_growth_mul weighted_step_sum (c _) (moderate_growth_pow weighted_step_sum y 2)), hμ.mu_smul, hμ.mu_smul]
    simp only [moment_generating_function, gauss_weighted_transform, linearized_direction_value]; simp [sub_eq_add_neg]

theorem linearized_direction_expansion (w : analytic_group_data g) (v : upper_triangle_function g) (u : analytic_group_data g) : linearized_direction_value M w v u = ∑ i, w i * projected_coordinate M v i u := by
  rw [linearized_direction_value, dotProduct_mulVec, dotProduct_comm]; rfl

theorem nonvanishing_of_opaque_evaluation (e_operator_linear_combination : nondegeneracy_and_determinant_conditions_theta_series_analytic_framework) (hM : delta_integrality_condition g M) {v : upper_triangle_function g} (ratio_le_sum_cross : v ∈ reduction_structure_residue_map_module_structure g) (c : fin_g_coproduct g → ℕ) : relation_data_fast_growing_bounds_algebraic M 0 c 1 v ≠ 0 := by
  simpa [e_anticommutation] using ((e_operator_linear_combination g M hM).2.2 v ratio_le_sum_cross).1 none none c

theorem quartic_hermite_vanishing (weighted_step_sum : analytic_framework_hypotheses) (e_operator_linear_combination : nondegeneracy_and_determinant_conditions_theta_series_analytic_framework) (hM : delta_integrality_condition g M) (w : analytic_group_data g) {v : upper_triangle_function g} (ratio_le_sum_cross : v ∈ reduction_structure_residue_map_module_structure g) :
    relation_data_fast_growing_bounds_algebraic M 0 0 (hermite_polynomial_family M w v 2) v = 0 := by
  have hH := member_implies_in_span weighted_step_sum ratio_le_sum_cross
  have f := weighted_sum_is_polynomial weighted_step_sum hM 0 0
  have h0 : spec_condition_a M v ≠ 0 := nonvanishing_of_opaque_evaluation e_operator_linear_combination hM ratio_le_sum_cross 0
  set W := (theta_matrix_first_moment M v)⁻¹ *ᵥ w with hW
  have e1 : (fun u => linearized_direction_value M w v u ^ 2) = fun u : analytic_group_data g => ∑ p : Fin g × Fin g, W p.1 * W p.2 * (u p.1 * u p.2) := by
    funext u
    rw [linearized_direction_value, ← hW, sq, dotProduct, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : quadratic_form_value_of_w M w v = W ⬝ᵥ mul_mem_pow_subgroup M v *ᵥ W := by
    rw [quadratic_form_value_of_w, place_product_bound, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec w, vecMul_transpose]
  simp only [hermite_polynomial_family]
  rw [f.sub' weighted_step_sum hH (moderate_growth_pow weighted_step_sum (show test_data (linearized_direction_value M w v) from linear_form_is_polynomial weighted_step_sum _) 2) (const_satisfies_growth weighted_step_sum _), f.mu_smul, e1,
    f.G_sum weighted_step_sum hH _ (fun p : Fin g × Fin g => W p.1 * W p.2) fun p => moderate_growth_mul weighted_step_sum (coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum p.1) (coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum p.2), e2, sub_eq_zero, Fintype.sum_prod_type]
  show _ = _ * spec_condition_a M v
  simp only [dotProduct, mulVec, mul_mem_pow_subgroup, of_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by field_simp

theorem hermite_moment_ratio_continuity (weighted_step_sum : analytic_framework_hypotheses) (linear_combination_polynomials : box_closure_properties) (bilinear_decomposition_holds : bilinear_decomposition_property) (e_operator_linear_combination : nondegeneracy_and_determinant_conditions_theta_series_analytic_framework) (hM : delta_integrality_condition g M) (w : analytic_group_data g) (c : extended_index_type_sieve_bilinear_intersection_axioms g M) (k : ℕ) (hk : k < 5) :
    place_type_measure_minkowski_constructions (weighted_root_sum M) 90 fun v => theta_shifted_by_characteristic M c (hermite_polynomial_family M w v k) v / spec_condition_a M v := by
  let a : extended_index_type_sieve_bilinear_intersection_axioms g M → ℕ → upper_triangle_function g → ℂ := fun c k v => moment_generating_function M (theta_shifted_by_characteristic M c) w v k 0
  have a_prime_decomposition : ∀ c k, k < 5 → ∀ v ∈ reduction_structure_residue_map_module_structure g, a c k v = theta_shifted_by_characteristic M c (hermite_polynomial_family M w v k) v / spec_condition_a M v := fun c k hk v ratio_le_sum_cross =>
    moment_generating_ratio_formula weighted_step_sum (coeff_function_is_polynomial weighted_step_sum M c) w (member_implies_in_span weighted_step_sum ratio_le_sum_cross) k hk
  have a0 : ∀ c, place_type_measure_minkowski_constructions (weighted_root_sum M) 1 (a c 0) := fun c => (place_type_measure_minkowski_constructions.G_base_variable (φ := weighted_root_sum M) (Sum.inl c)).congr fun v ratio_le_sum_cross => a_prime_decomposition c 0 (by norm_num) v ratio_le_sum_cross
  have a1 : ∀ c, place_type_measure_minkowski_constructions (weighted_root_sum M) 1 (a c 1) := fun c =>
    (place_type_measure_minkowski_constructions.G_sum Finset.univ fun i => (place_type_measure_minkowski_constructions.G_base_variable (φ := weighted_root_sum M) (.inr (.inl (c, i)))).mu_smul (w i)).congr fun v ratio_le_sum_cross => by
      rw [a_prime_decomposition c 1 (by norm_num) v ratio_le_sum_cross, hermite_polynomial_family, funext (linearized_direction_expansion w v), (coeff_function_is_polynomial weighted_step_sum M c).G_sum weighted_step_sum (member_implies_in_span weighted_step_sum ratio_le_sum_cross) _ _ (matrix_coefficient_is_polynomial weighted_step_sum M v),
        Finset.sum_div]
      simp only [weighted_root_sum, mul_div_assoc]
  have K : ∀ c, ∃ z : (extended_index_type_sieve_bilinear_intersection_axioms g M × extended_index_type_sieve_bilinear_intersection_axioms g M × extended_index_type_sieve_bilinear_intersection_axioms g M) × (Fin 4 → extended_index_type_sieve_bilinear_intersection_axioms g M) → ℂ, ∀ v ∈ reduction_structure_residue_map_module_structure g,
      let G := fun (d : _ × (Fin 4 → extended_index_type_sieve_bilinear_intersection_axioms g M)) k => probability_x (moment_generating_function M (theta_shifted_by_characteristic M (d.2 0)) w v) (moment_generating_function M (theta_shifted_by_characteristic M (d.2 1)) w v) k 0
      let G' := fun (d : _ × (Fin 4 → extended_index_type_sieve_bilinear_intersection_axioms g M)) k => probability_x (moment_generating_function M (theta_shifted_by_characteristic M (d.2 2)) w v) (moment_generating_function M (theta_shifted_by_characteristic M (d.2 3)) w v) k 0
      let r := weighted_root_sum M (.inr (.inr ((none, none), c))) v
      a c 2 v = (∑ d, z d * (G d 1 * G' d 1)) * r ∧ a c 3 v = (∑ d, z d * (1 / 2 * (G d 2 * G' d 1 + G d 1 * G' d 2))) * r ∧
        a c 4 v = (∑ d, z d * (1 / 4 * (G d 3 * G' d 1 + 2 * (G d 2 * G' d 2) + G d 1 * G' d 3))) * r := by
    intro c
    obtain ⟨z, hz⟩ := step_5a17_reduction weighted_step_sum linear_combination_polynomials bilinear_decomposition_holds hM c
    refine ⟨z, fun v ratio_le_sum_cross => ?_⟩
    have hH := member_implies_in_span weighted_step_sum ratio_le_sum_cross
    have h0 : spec_condition_a M v ≠ 0 := nonvanishing_of_opaque_evaluation e_operator_linear_combination hM ratio_le_sum_cross 0
    have h1 := nonvanishing_of_opaque_evaluation e_operator_linear_combination hM ratio_le_sum_cross fun i => c i
    have ch : ∀ {μ}, mu_axioms μ → auxiliary_sequence_data (moment_generating_function M μ w v) 4 := fun f => auxiliary_sequence_data.gauss_weighted_transform _ _ fun k x => f.gen _ k v hH x
    have c_k_in_T := fun c => ch (coeff_function_is_polynomial weighted_step_sum M c)
    obtain ⟨pair_two_eq_add, pair_three_eq_mul, pair_four_eq_neg⟩ := F_b_relation z (relation_data_fast_growing_bounds_algebraic M 0 (fun i => c i) 1 v / spec_condition_a M v) (c_k_in_T c) (ch (weighted_sum_is_polynomial weighted_step_sum hM 0 0))
      (fun d => (c_k_in_T (d.2 0)).probability_x (c_k_in_T (d.2 1))) (fun d => (c_k_in_T (d.2 2)).probability_x (c_k_in_T (d.2 3)))
      (by rw [moment_generating_ratio_formula weighted_step_sum (weighted_sum_is_polynomial weighted_step_sum hM 0 0) w hH 0 (by norm_num)]; exact div_self h0)
      (by rw [moment_generating_ratio_formula weighted_step_sum (weighted_sum_is_polynomial weighted_step_sum hM 0 0) w hH 2 (by norm_num), quartic_hermite_vanishing weighted_step_sum e_operator_linear_combination hM w ratio_le_sum_cross, zero_div]) fun s t => by
        have q := hz v hH (s • (theta_matrix_first_moment M v)⁻¹ *ᵥ w) (t • (theta_matrix_first_moment M v)⁻¹ *ᵥ w)
        rw [← add_smul, ← sub_smul, smul_smul, smul_smul, show 1 / 2 * (s + t) = (s + t) / 2 by ring,
          show 1 / 2 * (s - t) = (s + -1 * t) / 2 by ring] at q
        have ge : exp (-quadratic_form_value_of_w M w v * s ^ 2 / 2) * exp (-quadratic_form_value_of_w M w v * t ^ 2 / 2) =
            exp (-quadratic_form_value_of_w M w v * ((s + t) / 2) ^ 2 / 2) ^ 2 * exp (-quadratic_form_value_of_w M w v * ((s + -1 * t) / 2) ^ 2 / 2) ^ 2 := by
          simp only [sq (exp _), ← exp_add]; congr 1; ring
        have e0 : ∀ μ x, moment_generating_function M μ w v 0 x = exp (-quadratic_form_value_of_w M w v * x ^ 2 / 2) * μ (int_mv_polynomial_eval (x • (theta_matrix_first_moment M v)⁻¹ *ᵥ w)) v / spec_condition_a M v :=
          fun μ x => by simp only [moment_generating_function, gauss_weighted_transform, pow_zero, one_mul]; rfl
        simp only [probability_x, e0]
        calc _ = exp (-quadratic_form_value_of_w M w v * s ^ 2 / 2) * exp (-quadratic_form_value_of_w M w v * t ^ 2 / 2) / spec_condition_a M v ^ 4 * (_ * _ * _ * spec_condition_a M v) := ?_
          _ = _ := by
            rw [q, ge, Finset.mul_sum]
            exact Finset.sum_congr rfl fun d _ => by ring
        field_simp
    have r : ∀ x y : ℂ, x * (relation_data_fast_growing_bounds_algebraic M 0 (fun i => c i) 1 v / spec_condition_a M v) = y → x = y * weighted_root_sum M (.inr (.inr ((none, none), c))) v := by
      rintro x _ rfl
      simp only [weighted_root_sum, e_anticommutation, Option.elim, add_zero]
      field_simp
    exact ⟨r _ _ pair_two_eq_add, r _ _ (pair_three_eq_mul.trans (Finset.sum_congr rfl fun d _ => by ring)),
      r _ _ (pair_four_eq_neg.trans (Finset.sum_congr rfl fun d _ => by ring))⟩
  choose z hz using K
  have g1 := fun c d => ((a1 c).mul (a0 d)).add ((a0 c).mul (a1 d))
  have a2 : ∀ c, place_type_measure_minkowski_constructions (weighted_root_sum M) 5 (a c 2) := fun c =>
    ((place_type_measure_minkowski_constructions.G_sum _ fun d => ((g1 _ _).mul (g1 _ _)).mu_smul (z c d)).mul (place_type_measure_minkowski_constructions.G_base_variable _)).congr fun v ratio_le_sum_cross => (hz c v ratio_le_sum_cross).1
  have g2 := fun c d => (((a2 c).mul (a0 d)).add (((a1 c).mul (a1 d)).mu_smul 2).mono).add ((a0 c).mul (a2 d))
  have a3 : ∀ c, place_type_measure_minkowski_constructions (weighted_root_sum M) 9 (a c 3) := fun c =>
    ((place_type_measure_minkowski_constructions.G_sum _ fun d => ((((g2 _ _).mul (g1 _ _)).add ((g1 _ _).mul (g2 _ _))).mu_smul _).mu_smul (z c d)).mul (place_type_measure_minkowski_constructions.G_base_variable _)).congr
      fun v ratio_le_sum_cross => (hz c v ratio_le_sum_cross).2.1
  have eta2_over_eta3_cubed := fun c d => ((((a3 c).mul (a0 d)).add (((a2 c).mul (a1 d)).mu_smul 3).mono).add
    (((a1 c).mul (a2 d)).mu_smul 3).mono).add ((a0 c).mul (a3 d))
  have a_le_t_minus_invR_times_J_with_Q : place_type_measure_minkowski_constructions (weighted_root_sum M) 13 (a c 4) :=
    ((place_type_measure_minkowski_constructions.G_sum _ fun d => (((((eta2_over_eta3_cubed _ _).mul (g1 _ _)).add (((g2 _ _).mul (g2 _ _)).mu_smul 2)).add
      ((g1 _ _).mul (eta2_over_eta3_cubed _ _))).mu_smul _).mu_smul (z c d)).mul (place_type_measure_minkowski_constructions.G_base_variable _)).congr fun v ratio_le_sum_cross => (hz c v ratio_le_sum_cross).2.2
  refine place_type_measure_minkowski_constructions.congr ?_ fun v ratio_le_sum_cross => (a_prime_decomposition c k hk v ratio_le_sum_cross).symm
  interval_cases k
  exacts [(a0 c).mono, (a1 c).mono, (a2 c).mono, (a3 c).mono, a_le_t_minus_invR_times_J_with_Q.mono]

theorem implies_boundedness_of_ratios_theta_series_analytic_framework_3 : implies_boundedness_of_ratios_theta_series_analytic_framework_2 := by
  intro weighted_step_sum linear_combination_polynomials bilinear_decomposition_holds e_operator_linear_combination g M hM c i j k l
  have map_aeval_2 : ∀ (n m : ℕ) (z : Fin n → ℂ) (w : Fin n → analytic_group_data g) (F : upper_triangle_function g → analytic_group_data g → ℂ), m < 5 →
      (∀ v u, F v u = ∑ r, z r * hermite_polynomial_family M (w r) v m u) → place_type_measure_minkowski_constructions (weighted_root_sum M) 90 fun v => theta_shifted_by_characteristic M c (F v) v / spec_condition_a M v :=
    fun n m z w F hm e => (place_type_measure_minkowski_constructions.G_sum Finset.univ fun r => (hermite_moment_ratio_continuity weighted_step_sum linear_combination_polynomials bilinear_decomposition_holds e_operator_linear_combination hM (w r) c m hm).mu_smul (z r)).congr fun v ratio_le_sum_cross => by
      rw [funext (e v), (coeff_function_is_polynomial weighted_step_sum M c).G_sum weighted_step_sum (member_implies_in_span weighted_step_sum ratio_le_sum_cross) _ _ fun r => hermite_polynomial_family_satisfies_property weighted_step_sum (w r) v m, Finset.sum_div]
      simp only [mul_div_assoc]
  let e : Fin g → analytic_group_data g := fun i => Pi.single i 1
  have parameter_y_at_least_one : ∀ v i u, u ⬝ᵥ (theta_matrix_first_moment M v)⁻¹ *ᵥ e i = projected_coordinate M v i u := fun v i u => by
    rw [dotProduct_mulVec]; simp [e, projected_coordinate]
  have h1 : ∀ v i j, e i ⬝ᵥ place_product_bound M v *ᵥ e j = place_product_bound M v i j := fun v i j => by simp [e]
  refine ⟨map_aeval_2 2 2 ![1 / 4, -1 / 4] ![e i + e j, e i - e j] _ (by norm_num) fun v u => ?_,
    map_aeval_2 4 3 ![1 / 24, -1 / 24, -1 / 24, 1 / 24] ![e i + e j + e k, e i + e j - e k, e i - e j + e k, e i - e j - e k] _
      (by norm_num) fun v u => ?_,
    map_aeval_2 8 4 ![1 / 192, -1 / 192, -1 / 192, 1 / 192, -1 / 192, 1 / 192, 1 / 192, -1 / 192]
      ![e i + e j + e k + e l, e i + e j + e k - e l, e i + e j - e k + e l, e i + e j - e k - e l,
        e i - e j + e k + e l, e i - e j + e k - e l, e i - e j - e k + e l, e i - e j - e k - e l] _
      (by norm_num) fun v u => ?_⟩
  all_goals
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, hermite_polynomial_family, linearized_direction_value, quadratic_form_value_of_w, period_matrix_col1, third_moment_residual, fourth_moment_residual, mulVec_add,
      mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, parameter_y_at_least_one, h1, matrix_entry_symmetry M v i j, matrix_entry_symmetry M v i k,
      matrix_entry_symmetry M v i l, matrix_entry_symmetry M v j k, matrix_entry_symmetry M v j l, matrix_entry_symmetry M v k l]
    ring

end approximation_growth_bounds.P
