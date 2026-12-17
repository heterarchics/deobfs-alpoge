import Proofs.diophantine_height_resolution

noncomputable section
namespace bounded_height_framework.height_bound_framework
open NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.F
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

namespace main_hypotheses_bundle_six_prop

theorem discriminant_log_bound_at_least_one_height_bound_monomial_system (F : Type) [Field F] [NumberField F] : 1 ≤ discr_log_bound_height_bound_monomial_system F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold discr_log_bound_height_bound_monomial_system
  linarith

theorem triple_linear_bound_by_auxiliary_function (d q r : ℕ) :
    2 * (q + 1) * (d + q + 2) ≤ combined_degree_bound_root_height_bounds_3 d q r ∧ d + coefficient_bound_formula d ≤ combined_degree_bound_root_height_bounds_3 d q r ∧
      r ^ 4 * d ≤ combined_degree_bound_root_height_bounds_3 d q r := by
  have h1 : 1 ≤ (q + 1) ^ 2 * (d + q + 2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : 2 * (q + 1) * (d + q + 2) ≤ 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 := by
    have e : 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 =
        100 * ((q + 1) * (d + q + 2)) * ((q + 1) ^ 2 * (d + q + 2)) := by ring
    rw [e]
    nlinarith
  have h3 : 1 ≤ (r + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos r)
  have h4 : r ^ 4 ≤ (r + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ r) 4
  have h5 : d ≤ 100 * d * (r + 1) ^ 4 := by nlinarith
  have reduction_coordinate_height_dichotomy : r ^ 4 * d ≤ 100 * d * (r + 1) ^ 4 := by nlinarith
  unfold combined_degree_bound_root_height_bounds_3
  exact ⟨h2.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    Nat.add_le_add_right (h5.trans (Nat.le_add_left _ _)) _,
    reduction_coordinate_height_dichotomy.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))⟩

theorem iterate_bound_sum_product {C m : ℕ} {L B h : ℝ} (hm : m ≤ C) (spectrum_map_comp : 1 ≤ C) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hC : (C : ℝ) * (L + B) ≤ h) : B + m * L ≤ h := by
  have e1 : (m : ℝ) ≤ C := by exact_mod_cast hm
  have e2 : (1 : ℝ) ≤ C := by exact_mod_cast spectrum_map_comp
  nlinarith

theorem eq_log_abs_rational_approximation_height_bounds {n : ℤ} (hn : n ≠ 0) : negation_vector n = Real.log |(n : ℝ)| := by
  have h : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  unfold negation_vector
  rw [max_eq_right h]

theorem log_house_pow_le (h_height_axiom : height_axiom_system_algebraic_height_and_house_bound) {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (n : ℕ) :
    log_house (x ^ n) ≤ n * log_house x := by
  induction n with
  | zero =>
    have h := ((h_height_axiom F 1 1).2.2.2.2.2.2.2 1).1
    simp only [Int.cast_one] at h
    simp [h, negation_vector]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [(h_height_axiom F (x ^ n) x).1]

theorem height_bound_consequences {F : Type} [Field F] [NumberField F] {q r : ℕ} {B h : ℝ} (hB : 0 ≤ B)
    (hC : (combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r : ℝ) * (discr_log_bound_height_bound_monomial_system F + B) ≤ h) :
    1 ≤ discr_log_bound_height_bound_monomial_system F ∧ discr_log_bound_height_bound_monomial_system F ≤ h ∧ 1 ≤ h ∧ B + 2 * (q + 1) * (finrank ℚ F + q + 2) * discr_log_bound_height_bound_monomial_system F ≤ h ∧ r * discr_log_bound_height_bound_monomial_system F ≤ h ∧
      (r : ℝ) ^ 4 * finrank ℚ F * discr_log_bound_height_bound_monomial_system F ≤ h ∧ finrank ℚ F * discr_log_bound_height_bound_monomial_system F + coefficient_bound_formula (finrank ℚ F) * discr_log_bound_height_bound_monomial_system F ≤ h := by
  have moller_column_decomposition : 1 ≤ finrank ℚ F := Module.finrank_pos
  have complexification_tensor_lift : 1 ≤ discr_log_bound_height_bound_monomial_system F := discriminant_log_bound_at_least_one_height_bound_monomial_system F
  obtain ⟨hK1, hK2, h_one_le_pow⟩ := triple_linear_bound_by_auxiliary_function (finrank ℚ F) q r
  have c_pos : 1 ≤ combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r := le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) hK1
  have key : ∀ m : ℕ, m ≤ combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r → B + m * discr_log_bound_height_bound_monomial_system F ≤ h :=
    fun m hm => iterate_bound_sum_product hm c_pos (by linarith) hB hC
  have h1 := key 1 c_pos
  have h2 := key _ hK1
  have h3 := key r (le_trans (Nat.le_self_pow (by norm_num) r) (le_trans (Nat.le_mul_of_pos_right _ moller_column_decomposition) h_one_le_pow))
  have h4 := key _ h_one_le_pow
  have h5 := key _ hK2
  push_cast at h1 h2 h4 h5
  refine ⟨complexification_tensor_lift, by linarith, by linarith, h2, by linarith, by linarith, by linarith⟩

theorem rational_approximation_height_bounds (h_height_bound_23 : bivariate_house_mahler_bounds) {F : Type} [Field F] [NumberField F] {q r : ℕ}
    {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} {a b : 𝓞 F} {R : number_field_data_structure_height_bound_framework_4 F r} (hB : 0 ≤ B) (hR : R.good_function_structure_probabilistic_independence_bounds q G a b B)
    (hC : (combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r : ℝ) * (discr_log_bound_height_bound_monomial_system F + B) ≤ diophantine_approximation_height_bounds.ht ((a : F) / b)) :
    log_house R.num ≤ 2 * diophantine_approximation_height_bounds.ht ((a : F) / b) ∧ log_house R.den ≤ 2 * diophantine_approximation_height_bounds.ht ((a : F) / b) ∧
      log_house (R.gen_element_of_index_schanuel_main_existence G) ≤ (2 * q + 1) * diophantine_approximation_height_bounds.ht ((a : F) / b) := by
  set d : ℕ := finrank ℚ F with d_finrank
  set h : ℝ := diophantine_approximation_height_bounds.ht ((a : F) / b) with h_witt_eq
  set L : ℝ := discr_log_bound_height_bound_monomial_system F with l_def
  obtain ⟨complexification_tensor_lift, h_l_bound_2, -, hk, -, -, -⟩ := height_bound_consequences hB hC
  have hnum : log_house R.num ≤ 2 * h := by
    have h1 : log_house R.num ≤ h + L + Real.log ((d : ℝ) + q + 1) := hR.log_house_bound_10
    have h2 : Real.log ((d : ℝ) + q + 1) ≤ (d : ℝ) + q + 1 := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < d + q + 1)
      linarith
    have h3 : (d : ℝ) + q + 2 ≤ 2 * (q + 1) * (d + q + 2) := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ L)
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ d + q + 1) (sub_nonneg.mpr complexification_tensor_lift)]
  have hden : log_house R.den ≤ 2 * h := by
    have h1 : log_house R.den ≤ h + L := hR.h_log_house_bound_8
    linarith
  refine ⟨hnum, hden, ?_⟩
  have hB' : 0 ≤ B + q * Real.log (2 * ((d : ℝ) + q + 1)) + Real.log ((q : ℝ) + 1) := by
    have l1 : 0 ≤ Real.log (2 * ((d : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
    have q_times_H1_times_exp_le_H1_pi : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
    have := mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) l1
    linarith
  have h0 := h_height_bound_23 F q (R.submodule_x G) _ R.num R.den hR.double_variable_polynomial_map hB' hR.coeff
  have hmax : max (log_house R.num) (log_house R.den) ≤ 2 * h := max_le hnum hden
  have l1 : Real.log (2 * ((d : ℝ) + q + 1)) ≤ 2 * ((d : ℝ) + q + 1) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * ((d : ℝ) + q + 1))
    linarith
  have q_times_H1_times_exp_le_H1_pi : Real.log ((q : ℝ) + 1) ≤ q + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (q : ℝ) + 1)
    linarith
  have e1 := mul_le_mul_of_nonneg_left l1 (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have e2 := mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have eval_rename_sum_inr_eq_aeval_map : (q : ℝ) * (2 * ((d : ℝ) + q + 1)) + 2 * (q + 1) ≤ 2 * (q + 1) * (d + q + 2) := by nlinarith
  have bounded_rational_projection_from_linear_map : (2 * (q + 1) * (d + q + 2) : ℝ) ≤ 2 * (q + 1) * (d + q + 2) * L :=
    le_mul_of_one_le_right (by positivity) complexification_tensor_lift
  show log_house (eval_two_var_poly (R.submodule_x G) R.num R.den) ≤ _
  linarith

end main_hypotheses_bundle_six_prop

open main_hypotheses_bundle_six_prop in
theorem main_hypotheses_bundle_six : main_hypotheses_bundle_six_prop := by
  intro h_height_bound_23 h_height_axiom F _ _ q r K' G B a b R hq hr hB hR hC x
  set d : ℕ := finrank ℚ F with d_finrank
  set h : ℝ := diophantine_approximation_height_bounds.ht ((a : F) / b) with h_witt_eq
  set L : ℝ := discr_log_bound_height_bound_monomial_system F with l_def
  have moller_column_decomposition : 1 ≤ d := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast moller_column_decomposition
  have moller_character_formula : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have q_ne_zero_x : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨complexification_tensor_lift, h_l_bound_2, norm_le_one_2, -, h_r_in_l, height_bound_result, h_continuous_5⟩ := height_bound_consequences hB hC
  obtain ⟨hnum, hden, hV⟩ := rational_approximation_height_bounds h_height_bound_23 hB hR hC
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := by linarith
  have h_eval_ne_zero : 0 ≤ (d : ℝ) * L := by positivity
  have h_quarter_nonneg : 0 ≤ (coefficient_bound_formula d : ℝ) * L := by positivity
  have tower_degree_lower_bound : (d : ℝ) * L ≤ h := by linarith
  have h_r_le_r_pow4 : (r : ℝ) ^ 4 * L ≤ h := by
    have : (r : ℝ) ^ 4 * L ≤ (r : ℝ) ^ 4 * d * L := by
      have := mul_le_mul_of_nonneg_left hdR (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 4)
      nlinarith
    linarith
  have hV0 : 0 ≤ log_house (R.gen_element_of_index_schanuel_main_existence G) := (h_height_axiom F (R.gen_element_of_index_schanuel_main_existence G) 1).2.2.2.1
  have valuation_bound_submodule_2 : 0 ≤ place_weight_place_norm_weight_bound (R.gen_element_of_index_schanuel_main_existence G) := ((h_height_axiom F (R.gen_element_of_index_schanuel_main_existence G) 1).2.2.2.2.2.1 hR.nonzero_iff_nonvanishing).1
  have strong_approximation : place_weight_place_norm_weight_bound (R.gen_element_of_index_schanuel_main_existence G) ≤ d * log_house (R.gen_element_of_index_schanuel_main_existence G) := ((h_height_axiom F (R.gen_element_of_index_schanuel_main_existence G) 1).2.2.2.2.2.1 hR.nonzero_iff_nonvanishing).2
  have hr0 : (0 : ℝ) < r := by linarith
  have h_product_rule : log_house R.beta ≤ (2 * q + 2) * h := by
    have h1 : log_house R.beta ≤ (log_house (R.gen_element_of_index_schanuel_main_existence G) - place_weight_place_norm_weight_bound (R.gen_element_of_index_schanuel_main_existence G) / d) / r + d * L := hR.log_house_bound_18
    have h2 : (log_house (R.gen_element_of_index_schanuel_main_existence G) - place_weight_place_norm_weight_bound (R.gen_element_of_index_schanuel_main_existence G) / d) / r ≤ log_house (R.gen_element_of_index_schanuel_main_existence G) := by
      rw [div_le_iff₀ hr0]
      have : 0 ≤ place_weight_place_norm_weight_bound (R.gen_element_of_index_schanuel_main_existence G) / d := div_nonneg valuation_bound_submodule_2 (by positivity)
      nlinarith
    linarith
  have construction_bound : log_house (R.gen_element_of_index_schanuel_main_existence G * R.zeta ^ r) ≤ (2 * q + 2) * h := by
    have h1 : log_house (R.gen_element_of_index_schanuel_main_existence G * R.zeta ^ r) ≤ place_weight_place_norm_weight_bound (R.gen_element_of_index_schanuel_main_existence G) / d + r * L := hR.h_log_house_bound_6
    have h2 : place_weight_place_norm_weight_bound (R.gen_element_of_index_schanuel_main_existence G) / d ≤ log_house (R.gen_element_of_index_schanuel_main_existence G) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have beta_ne_zero : R.beta ≠ 0 := by
    intro h0
    have e := hR.of_target
    rw [h0, mul_zero] at e
    exact hR.nonzero_bounds.1 (Int.cast_eq_zero.mp e.symm)
  have h_zeta : log_house R.zeta ≤ (1 + ((d : ℝ) - 1) * (2 * q + 2)) * h := by
    have h1 := (h_height_axiom F R.zeta R.beta).2.2.2.2.1 beta_ne_zero
    rw [hR.of_target, ((h_height_axiom F 0 0).2.2.2.2.2.2.2 _).1, eq_log_abs_rational_approximation_height_bounds hR.nonzero_bounds.1] at h1
    have h2 : Real.log |(R.integer_val : ℝ)| ≤ d * L := hR.valuation_map_algebra_map
    have h3 := mul_le_mul_of_nonneg_left h_product_rule moller_character_formula
    linarith
  have hP : (∏ j, R.part j ^ ex r j) ≠ 0 := by
    intro h0
    have e := hR.split
    rw [h0, zero_mul] at e
    exact mul_ne_zero (Int.cast_ne_zero.mpr hR.nonzero_bounds.2.1) hR.nonzero_iff_nonvanishing e
  have hPs : log_house (∏ j, R.part j ^ ex r j) ≤ (2 * q + 2) * h := by
    have h1 : log_house (∏ j, R.part j ^ ex r j) ≤ log_house (R.gen_element_of_index_schanuel_main_existence G) + (r : ℝ) ^ 4 * L :=
      hR.bound_on_coefficients _ (fun _ => le_rfl)
    linarith
  have h_prod_bound_2 : log_house R.lower_step_map ≤ (d * (2 * q + 2)) * h := by
    have h1 := (h_height_axiom F R.lower_step_map _).2.2.2.2.1 hP
    rw [show R.lower_step_map * ∏ j, R.part j ^ ex r j = R.total_complexity_bound * R.gen_element_of_index_schanuel_main_existence G by
      rw [mul_comm]; exact hR.split.symm] at h1
    have h2 := (h_height_axiom F (R.total_complexity_bound : 𝓞 F) (R.gen_element_of_index_schanuel_main_existence G)).1
    rw [((h_height_axiom F 0 0).2.2.2.2.2.2.2 _).1, eq_log_abs_rational_approximation_height_bounds hR.nonzero_bounds.2.1] at h2
    have h3 : Real.log |(R.total_complexity_bound : ℝ)| ≤ (r : ℝ) ^ 4 * d * L := hR.complexity_log_bound
    have h5 := mul_le_mul_of_nonneg_left hPs moller_character_formula
    linarith
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ j, log_house (R.part j) ≤ (2 * q + 2) * h := by
    intro j
    have hk : ∀ i, (Pi.single j 1 : Fin (r ^ 2 + 1) → ℕ) i ≤ ex r i := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp only [Pi.single_eq_same, ex]
        split_ifs with hj0
        · omega
        · exact Nat.one_le_iff_ne_zero.mpr (fun e => hj0 (Fin.ext (by simp [e])))
      · simp [hij]
    have h1 := hR.bound_on_coefficients _ hk
    have e : ∏ i, R.part i ^ (Pi.single j 1 : Fin (r ^ 2 + 1) → ℕ) i = R.part j := by
      simp [Pi.single_apply, pow_ite]
    rw [e] at h1
    linarith
  have hlead : log_house (R.num ^ K' * R.power_param) ≤ (2 * K' + (2 * q + 2)) * h := by
    have h1 := (h_height_axiom F (R.num ^ K') R.power_param).1
    have h2 := log_house_pow_le h_height_axiom R.num K'
    have h3 := mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg K' : (0 : ℝ) ≤ K')
    have h4 : log_house R.power_param ≤ log_house (R.gen_element_of_index_schanuel_main_existence G) + (r : ℝ) ^ 4 * L :=
      hR.bound_on_coefficients (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    linarith
  have log_house_bound_7 : log_house R.var_index_type_constructors_2_3 ≤ (2 * d + 1) * h := by
    have h1 : log_house R.var_index_type_constructors_2_3 ≤ d * log_house R.den + coefficient_bound_formula d * L := hR.log_house_bound_17
    have h2 := mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    linarith
  have h_log_house_bound_22 : log_house R.var_index_type_constructors_2_4 ≤ (4 * d + 3) * h := by
    have e : R.var_index_type_constructors_2_4 * R.den = R.height_component + -(R.var_index_type_constructors_2_3 * R.num) := by
      rw [← hR.bezout_identity_for_norm_derivative]
      ring
    have h1 := (h_height_axiom F R.var_index_type_constructors_2_4 R.den).2.2.2.2.1 hR.positive_det_nonzero_entry
    rw [e] at h1
    have h2 := (h_height_axiom F (R.height_component : 𝓞 F) (-(R.var_index_type_constructors_2_3 * R.num))).2.1
    rw [(h_height_axiom F (R.var_index_type_constructors_2_3 * R.num) 0).2.2.1, ((h_height_axiom F 0 0).2.2.2.2.2.2.2 _).1,
      eq_log_abs_rational_approximation_height_bounds hR.nonzero_bounds.2.2.1] at h2
    have h3 := (h_height_axiom F R.var_index_type_constructors_2_3 R.num).1
    have h4 : Real.log |(R.height_component : ℝ)| ≤
        Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) + coefficient_bound_formula d * L := hR.h_log_bound_9
    have h5 : Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) ≤ d * L := hR.log_norm_bound_2
    have hm0 : 0 ≤ log_house (R.var_index_type_constructors_2_3 * R.num) := (h_height_axiom F (R.var_index_type_constructors_2_3 * R.num) 1).2.2.2.1
    have h_log_nonneg_16 : 0 ≤ Real.log |(R.height_component : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs hR.nonzero_bounds.2.2.1)
    have reduction_coordinate_height_dichotomy := max_le_add_of_nonneg h_log_nonneg_16 hm0
    have h7 := mul_le_mul_of_nonneg_left hden moller_character_formula
    linarith
  have h_q_in_omega_set : 3 * (d : ℝ) ≤ d * q := by nlinarith
  have h_fourth_component_3 : (q : ℝ) ≤ d * q := by nlinarith
  have hK0 : (0 : ℝ) ≤ K' := Nat.cast_nonneg K'
  have bound : ∀ y : 𝓞 F, ∀ c : ℝ, log_house y ≤ c * h → c ≤ 2 * K' + 9 * d * q →
      log_house y ≤ (2 * K' + 9 * d * q) * h :=
    fun y c hy hc => hy.trans (mul_le_mul_of_nonneg_right hc height_bound_with_discriminant_height_and_lattice_definitions)
  rcases x with i | j
  · fin_cases i
    · exact bound _ _ hnum (by nlinarith only [h_q_in_omega_set, h_fourth_component_3, hK0, q_ne_zero_x, hdR])
    · exact bound _ _ hden (by nlinarith only [h_q_in_omega_set, h_fourth_component_3, hK0, q_ne_zero_x, hdR])
    · exact bound _ _ h_product_rule (by nlinarith only [h_q_in_omega_set, h_fourth_component_3, hK0, q_ne_zero_x, hdR])
    · exact bound _ _ construction_bound (by nlinarith only [h_q_in_omega_set, h_fourth_component_3, hK0, q_ne_zero_x, hdR])
    · exact bound _ _ h_zeta (by nlinarith only [h_q_in_omega_set, h_fourth_component_3, hK0, q_ne_zero_x, hdR])
    · exact bound _ _ h_prod_bound_2 (by nlinarith only [h_q_in_omega_set, h_fourth_component_3, hK0, q_ne_zero_x, hdR])
    · exact bound _ _ hlead (by nlinarith only [h_q_in_omega_set, h_fourth_component_3, hK0, q_ne_zero_x, hdR])
    · exact bound _ _ log_house_bound_7 (by nlinarith only [h_q_in_omega_set, h_fourth_component_3, hK0, q_ne_zero_x, hdR])
    · exact bound _ _ h_log_house_bound_22 (by nlinarith only [h_q_in_omega_set, h_fourth_component_3, hK0, q_ne_zero_x, hdR])
  · exact bound _ _ (valuation_bound_estimate_discriminant_solution_decomposition j) (by nlinarith only [h_q_in_omega_set, h_fourth_component_3, hK0, q_ne_zero_x, hdR])

end bounded_height_framework.height_bound_framework
