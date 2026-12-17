import Proofs.witt_vector_growth_implication

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial NumberField Module bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure number_field_data
open bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.field_jacobian_criterion_main
open diophantine_approximation_height_bounds (ht)

variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

private theorem nat_ceil_mul_bounds {a l : ℝ} (ha : 0 ≤ a) (hl : 0 < l) :
    a ≤ (⌈a / l⌉₊ : ℝ) * l ∧ (⌈a / l⌉₊ : ℝ) * l ≤ a + l := by
  have h1 := Nat.le_ceil (a / l)
  have h2 := Nat.ceil_lt_add_one (div_nonneg ha hl.le)
  constructor
  · calc a = a / l * l := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hl.le
  · calc (⌈a / l⌉₊ : ℝ) * l ≤ (a / l + 1) * l := mul_le_mul_of_nonneg_right h2.le hl.le
      _ = a + l := by field_simp

private theorem log_term_bounds (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (hx : 0 ≤ d.J / (10 * d.K * d.T)) :
    d.J / (10 * d.K * d.T) ≤ d.log_threshold ∧ d.log_threshold ≤ d.J / (10 * d.K * d.T) + 1 := by
  set x := d.J / (10 * d.K * d.T) with h_x_def
  have hc : Real.exp x ≤ (⌈Real.exp x⌉₊ : ℝ) := Nat.le_ceil _
  have hc' : (⌈Real.exp x⌉₊ : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  have he1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have e2_intertwining : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have homogeneous_poly_norm_bound_variety_ideal_tools : Real.exp x + 1 ≤ Real.exp (x + 1) := by
    rw [Real.exp_add]; nlinarith
  have hpos : 0 < (⌈Real.exp x⌉₊ : ℝ) := lt_of_lt_of_le (Real.exp_pos x) hc
  unfold data_bundle_witt_vector_valuation_filtration_3.log_threshold data_bundle_witt_vector_valuation_filtration_3.loc_scale
  rw [← h_x_def]
  constructor
  · calc x = Real.log (Real.exp x) := (Real.log_exp x).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos x) hc
  · calc Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ Real.log (Real.exp (x + 1)) :=
          Real.log_le_log hpos (hc'.le.trans homogeneous_poly_norm_bound_variety_ideal_tools)
      _ = x + 1 := Real.log_exp _

private def extend_L_to_nat (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (n : ℕ) : ℝ := if h : n < s then d.L ⟨n, h⟩ else 0

private theorem fin_sum_eq_range_sum (f : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    ∑ i : Fin n with i.val < m, f i = ∑ i ∈ Finset.range m, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < m then f i else 0) n,
    ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private theorem sum_L_eq_sum_extended_L (d : data_bundle_witt_vector_valuation_filtration_3 F s r) {j : ℕ} (hj : j ≤ s) :
    ∑ k : Fin s with k.val < j, d.L k = ∑ i ∈ Finset.range j, extend_L_to_nat d i := by
  rw [← fin_sum_eq_range_sum (extend_L_to_nat d) hj]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [extend_L_to_nat, k.2]

private theorem size_within_range_bounds (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (hl : 0 < d.log_threshold) (hL : ∀ a, 0 < d.L a)
    {j : ℕ} (i : Fin (s + r)) (hij : i.val < j) (his : i.val < s) :
    d.L ⟨i, his⟩ + ((s + r) ^ 2 : ℕ) * Real.log 2 ≤ (d.size j i : ℝ) * d.log_threshold ∧
      (d.size j i : ℝ) * d.log_threshold ≤ d.L ⟨i, his⟩ + ((s + r) ^ 2 : ℕ) * Real.log 2 + d.log_threshold := by
  have hN : 0 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  unfold data_bundle_witt_vector_valuation_filtration_3.size
  rw [dite_eq_left ⟨hij, his⟩, max_eq_left (hL _).le]
  exact nat_ceil_mul_bounds (add_nonneg (hL _).le hN) hl

private theorem size_outside_range_bounds (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (hl : 0 < d.log_threshold) {j : ℕ} (i : Fin (s + r))
    (hij : ¬ i.val < j) :
    ((s + r) ^ 2 : ℕ) * Real.log 2 ≤ (d.size j i : ℝ) * d.log_threshold ∧
      (d.size j i : ℝ) * d.log_threshold ≤ ((s + r) ^ 2 : ℕ) * Real.log 2 + d.log_threshold := by
  have hN : 0 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  unfold data_bundle_witt_vector_valuation_filtration_3.size
  rw [dite_eq_right (fun h => hij h.1)]
  exact nat_ceil_mul_bounds hN hl

private theorem polynomial_power_inequality_witt_vector_valuation_filtration_3 (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (hl : 0 < d.log_threshold) (hL : ∀ a, 0 < d.L a)
    {j : ℕ} (hj : j ≤ s) (i : Fin (s + r)) :
    (d.size j i : ℝ) * d.log_threshold ≤
      (if i.val < j then extend_L_to_nat d i else 0) + (((s + r) ^ 2 : ℕ) * Real.log 2 + d.log_threshold) := by
  by_cases hij : i.val < j
  · have his : i.val < s := by omega
    have := (size_within_range_bounds d hl hL    i hij his).2
    simp only [ite_eq_left hij, extend_L_to_nat, dite_eq_left his]
    linarith
  · have := (size_outside_range_bounds d hl i hij).2
    simp only [ite_eq_right hij]
    linarith

private theorem monotone_filter_card_le (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (hmono : Monotone d.L) (c : ℝ) (m : Fin s)
    (h : c ≤ d.L m) : (Finset.univ.filter fun k : Fin s => d.L k < c).card ≤ m := by
  calc (Finset.univ.filter fun k : Fin s => d.L k < c).card ≤ (Finset.Iio m).card := by
        refine Finset.card_le_card fun k hk => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_Iio]
        by_contra final_assembly_result
        exact absurd (h.trans (hmono (not_lt.mp final_assembly_result))) (not_le.mpr hk)
    _ = m := Fin.card_Iio m

private theorem monotone_filter_card_ge (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (hmono : Monotone d.L) (c : ℝ) (m : Fin s)
    (h : d.L m < c) : m.val + 1 ≤ (Finset.univ.filter fun k : Fin s => d.L k < c).card := by
  calc m.val + 1 = (Finset.Iic m).card := (Fin.card_Iic m).symm
    _ ≤ _ := by
        refine Finset.card_le_card fun k hk => ?_
        simp only [Finset.mem_Iic] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_le_of_lt (hmono hk) h

private theorem L_lower_bound_at_first (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (hmono : Monotone d.L) (m : Fin s)
    (hm : d.first ≤ m) : 2 * d.K * d.J ≤ d.L m := by
  by_contra h
  have h1 := monotone_filter_card_ge d hmono _ m (not_le.mp h)
  have h2 : (Finset.univ.filter fun k : Fin s => d.L k < 2 * d.K * d.J).card ≤ d.first :=
    le_max_right _ _
  omega

private theorem L_below_2KJ_before_first (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (hmono : Monotone d.L) (m : Fin s)
    (hm : m.val < d.first) : d.L m < 2 * d.K * d.J ∨ m.val = 0 := by
  by_cases h : d.L m < 2 * d.K * d.J
  · exact Or.inl h
  · right
    have h1 := monotone_filter_card_le d hmono _ m (not_lt.mp h)
    have h2 : d.first ≤ max 1 m.val := max_le_max le_rfl h1
    have h3 : m.val < max 1 m.val := lt_of_lt_of_le hm h2
    rcases le_total 1 m.val with h4 | h4
    · rw [max_eq_right h4] at h3; omega
    · omega

private theorem antitone_witt_vector_valuation_filtration_3 (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (j : ℕ) : d.codimension_irreducible_component_dimension_3 (j + 1) ≤ d.codimension_irreducible_component_dimension_3 j := by
  conv_rhs => rw [data_bundle_witt_vector_valuation_filtration_3.codimension_irreducible_component_dimension_3]
  split_ifs with h
  · rw [data_bundle_witt_vector_valuation_filtration_3.codimension_irreducible_component_dimension_3, ite_eq_left (by omega)]
  · omega

private theorem recurrence_witt_vector_valuation_filtration_3 (d : data_bundle_witt_vector_valuation_filtration_3 F s r) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ s) :
    d.codimension_irreducible_component_dimension_3 (j - 1) = d.codimension_irreducible_component_dimension_3 j + (2 * d.codimension_irreducible_component_dimension_3 j + 1) * (j + 1) + 1 + 11 * (d.K + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, data_bundle_witt_vector_valuation_filtration_3.codimension_irreducible_component_dimension_3, ite_eq_right (by omega)]

private theorem factorial_difference_polynomial_bound (d : data_bundle_witt_vector_valuation_filtration_3 F s r) (m : ℕ) : ∀ j, j + m = s →
    (j + 2).factorial * (d.codimension_irreducible_component_dimension_3 j + 6 * (d.K + 1)) ≤
      2 ^ m * (s + 2).factorial * (d.y + 6 * (d.K + 1)) := by
  induction m with
  | zero =>
    intro j hj
    subst hj
    have : d.codimension_irreducible_component_dimension_3 (j + 0) = d.y := by rw [data_bundle_witt_vector_valuation_filtration_3.codimension_irreducible_component_dimension_3, ite_eq_left le_rfl]
    simp only [add_zero] at this ⊢
    rw [this]; simp
  | succ m ih =>
    intro j hj
    have h1 := ih (j + 1) (by omega)
    have h_ih_result_6 : d.codimension_irreducible_component_dimension_3 j = d.codimension_irreducible_component_dimension_3 (j + 1) + (2 * d.codimension_irreducible_component_dimension_3 (j + 1) + 1) * (j + 2) + 1 +
        11 * (d.K + 1) := by
      rw [data_bundle_witt_vector_valuation_filtration_3.codimension_irreducible_component_dimension_3, ite_eq_right (by omega)]
    have hz : d.codimension_irreducible_component_dimension_3 j + 6 * (d.K + 1) ≤ 2 * (j + 3) * (d.codimension_irreducible_component_dimension_3 (j + 1) + 6 * (d.K + 1)) := by
      rw [h_ih_result_6]; nlinarith
    have hf : (j + 1 + 2).factorial = (j + 3) * (j + 2).factorial := by
      rw [show j + 1 + 2 = (j + 2) + 1 by ring, Nat.factorial_succ]
    calc (j + 2).factorial * (d.codimension_irreducible_component_dimension_3 j + 6 * (d.K + 1))
        ≤ (j + 2).factorial * (2 * (j + 3) * (d.codimension_irreducible_component_dimension_3 (j + 1) + 6 * (d.K + 1))) :=
          Nat.mul_le_mul_left _ hz
      _ = 2 * ((j + 1 + 2).factorial * (d.codimension_irreducible_component_dimension_3 (j + 1) + 6 * (d.K + 1))) := by rw [hf]; ring
      _ ≤ 2 * (2 ^ m * (s + 2).factorial * (d.y + 6 * (d.K + 1))) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (m + 1) * (s + 2).factorial * (d.y + 6 * (d.K + 1)) := by ring

private theorem times_6_bound (d : data_bundle_witt_vector_valuation_filtration_3 F s r) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ s) :
    6 * (d.codimension_irreducible_component_dimension_3 j + 6 * (d.K + 1)) ≤ 2 ^ s * (s + 2).factorial * (d.y + 6 * (d.K + 1)) := by
  have h := factorial_difference_polynomial_bound d (s - j) j (by omega)
  have hf : 6 ≤ (j + 2).factorial := by
    calc 6 = (1 + 2).factorial := by decide
      _ ≤ _ := Nat.factorial_le (by omega)
  have hp : 2 ^ (s - j) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 6 * (d.codimension_irreducible_component_dimension_3 j + 6 * (d.K + 1)) ≤ (j + 2).factorial * (d.codimension_irreducible_component_dimension_3 j + 6 * (d.K + 1)) :=
        Nat.mul_le_mul_right _ hf
    _ ≤ _ := h
    _ ≤ _ := by gcongr


private theorem height_bound_constant_nonneg_height_bound_main_3 (F : Type) [Field F] [NumberField F] : 0 ≤ height_bound_constant_def F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold height_bound_constant_def
  positivity

private theorem one_le_height_bound {γ : Type} [Fintype γ] (c : γ → F) : 1 ≤ conductor_sum c := by
  have h : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ =>
    div_nonneg (Height.zero_le_logHeight₁ (c k)) (Nat.cast_nonneg _)
  unfold conductor_sum
  linarith

private theorem cubic_growth_lower_bound_ambient (hF : growth_hierarchy_axioms_number_field_approximation_and_witt_vectors) (g : ℕ) : 1000 * (g + 1) ^ 6 ≤ step_three 0 2 g := by
  have h := ((hF 0).2.2 (tower_growth_function_number_field_approximation_and_witt_vectors 0) (hF 0).1).1 1 (9 ^ 2) g g (by norm_num) le_rfl
  rw [Function.iterate_one] at h
  refine le_trans ?_ h
  have h1 : (g + 1) ^ 6 ≤ (g + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have h2 : 1000 ≤ (g + 2) ^ 94 :=
    calc 1000 ≤ 2 ^ 94 := by norm_num
      _ ≤ (g + 2) ^ 94 := Nat.pow_le_pow_left (by omega) 94
  calc 1000 * (g + 1) ^ 6 ≤ (g + 2) ^ 94 * (g + 2) ^ 6 := Nat.mul_le_mul h2 h1
    _ = tower_growth_function_number_field_approximation_and_witt_vectors 0 g := by simp only [tower_growth_function_number_field_approximation_and_witt_vectors]; ring

private theorem linear_combination_bound_witt_vector_valuation_filtration_3 {T y K J l N2 ceiling_of_N n j jacobian_det_quotient_formula_quotient_eval_jacobian_determinant G P E c : ℝ} (hc : c = N2 + l)
    (hE : E = N2 + 2 * (n + 1) ^ 2 * jacobian_det_quotient_formula_quotient_eval_jacobian_determinant) (hN2 : 0 ≤ N2) (h_n2_le_ceiling : N2 ≤ ceiling_of_N) (h_last_bound_2 : 0 ≤ l)
    (hl : 10 * K * T * l ≤ J + 10 * K * T) (hj : j ≤ K) (quadratic_form_real_part_nonnegativity : 0 ≤ n) (hn : n ≤ K)
    (hy : 2 * y + 1 ≤ T) (hT : 2 ≤ T) (hK : 1 ≤ K)
    (eval_homogeneous_scaling_integral_nullstellensatz : 3 * K * T * ceiling_of_N + 3 * K * T + T * ceiling_of_N ≤ 7 * P) (h_t_n_sq_le_p : T * (n + 1) ^ 2 ≤ P)
    (hP : 1000 * P ≤ G) (h_in_vanishing_ideal_2 : G ≤ J) (g_times_const_le_j : G * jacobian_det_quotient_formula_quotient_eval_jacobian_determinant ≤ J) (hfe : 0 ≤ jacobian_det_quotient_formula_quotient_eval_jacobian_determinant) :
    T * j * c + (2 * y + 1) * n * c + (j + n) * c + T * E ≤ J := by
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hP0 : 0 ≤ P := le_trans (by positivity) h_t_n_sq_le_p
  have a1 : T * j ≤ T * K := mul_le_mul_of_nonneg_left hj (by linarith)
  have a2 : (2 * y + 1) * n ≤ T * K := mul_le_mul hy hn quadratic_form_real_part_nonnegativity (by linarith)
  have a3 : 0 ≤ K * (T - 2) := mul_nonneg (by linarith) (by linarith)
  have h_divisibility_4 : T * j + (2 * y + 1) * n + (j + n) ≤ 3 * K * T := by nlinarith
  have e0 : (T * j + (2 * y + 1) * n + (j + n)) * c ≤ 3 * K * T * c :=
    mul_le_mul_of_nonneg_right h_divisibility_4 hc0
  have e1 : K * T * N2 ≤ K * T * ceiling_of_N := mul_le_mul_of_nonneg_left h_n2_le_ceiling (by positivity)
  have e2 : T * N2 ≤ T * ceiling_of_N := mul_le_mul_of_nonneg_left h_n2_le_ceiling (by linarith)
  have phi_preserves_sum_condition : T * (n + 1) ^ 2 * jacobian_det_quotient_formula_quotient_eval_jacobian_determinant ≤ P * jacobian_det_quotient_formula_quotient_eval_jacobian_determinant := mul_le_mul_of_nonneg_right h_t_n_sq_le_p hfe
  have bounded_rational_projection_from_linear_map : 1000 * P * jacobian_det_quotient_formula_quotient_eval_jacobian_determinant ≤ G * jacobian_det_quotient_formula_quotient_eval_jacobian_determinant := mul_le_mul_of_nonneg_right hP hfe
  subst hc hE
  nlinarith

private theorem recursive_bound_step1 {T y D K J R Γ SL U Q matrix_weighted_bound_property E c n j growth_bound_schwarz consistency_condition_masking_complexity_framework : ℝ}
    (hΓ : R + SL + U - E ≤ Γ) (r_nonneg : 0 ≤ R) (hR : R ≤ 2 * K * J) (h_support_finite_3 : 2 * K * J ≤ growth_bound_schwarz)
    (sl_condition : SL ≤ j * growth_bound_schwarz) (hQ : Q ≤ SL + j * c) (hU : U ≤ n * c) (h_eval_eq_zero : matrix_weighted_bound_property ≤ Q + U)
    (h_key_result : growth_bound_schwarz ≤ consistency_condition_masking_complexity_framework) (h_d_in_adjoin : D + 1 ≤ T) (hy0 : 0 ≤ y) (hM : 2 * y + 1 ≤ T) (hE : 0 ≤ E)
    (hj0 : 0 ≤ j) (hj : j ≤ K) (hK : 2 ≤ K)
    (hB : T * j * c + (2 * y + 1) * n * c + (j + n) * c + T * E ≤ J) (left_kernel_of_one_minus_eps : 0 ≤ J) :
    J ≤ (T - 2 * y - 1) * Γ - (D + 1) * R - 10 * (K + 1) ^ 2 * J -
      (T * (Q + U) + matrix_weighted_bound_property + y * consistency_condition_masking_complexity_framework - (y + ((2 * y + 1) * (j + 1) + 1 + 11 * (K + 1))) * consistency_condition_masking_complexity_framework) := by
  have h_integrality_bounded : 0 ≤ growth_bound_schwarz := le_trans (by positivity) h_support_finite_3
  have p1 : (T - 2 * y - 1) * (R + SL + U - E) ≤ (T - 2 * y - 1) * Γ :=
    mul_le_mul_of_nonneg_left hΓ (by linarith)
  have p2 : T * Q ≤ T * (SL + j * c) := mul_le_mul_of_nonneg_left hQ (by linarith)
  have main_composite_result_height_bounds : (2 * y + 1) * U ≤ (2 * y + 1) * (n * c) := mul_le_mul_of_nonneg_left hU (by linarith)
  have primrec2_pair_fst : 0 ≤ (2 * y + 1) * E := mul_nonneg (by linarith) hE
  have primrec2_const_second : 0 ≤ (T - D - 1) * R := mul_nonneg (by linarith) r_nonneg
  have hecke_Hv_satisfies_condition : (2 * y + 1) * R ≤ (2 * y + 1) * growth_bound_schwarz := mul_le_mul_of_nonneg_left (hR.trans h_support_finite_3) (by linarith)
  have prime_bound : (2 * y + 2) * SL ≤ (2 * y + 2) * (j * growth_bound_schwarz) := mul_le_mul_of_nonneg_left sl_condition (by linarith)
  have power_eight_le_two_pow : ((2 * y + 1) * (j + 1) + 1 + 11 * (K + 1)) * growth_bound_schwarz ≤
      ((2 * y + 1) * (j + 1) + 1 + 11 * (K + 1)) * consistency_condition_masking_complexity_framework := mul_le_mul_of_nonneg_left h_key_result (by positivity)
  have lower_bound_9 : j * growth_bound_schwarz ≤ K * growth_bound_schwarz := mul_le_mul_of_nonneg_right hj h_integrality_bounded
  have h_w_pos_2 : (K + 1) * (2 * K * J) ≤ (K + 1) * growth_bound_schwarz := mul_le_mul_of_nonneg_left h_support_finite_3 (by linarith)
  have p11 : 0 ≤ (K ^ 2 - 4) * J := mul_nonneg (by nlinarith) left_kernel_of_one_minus_eps
  linarith

private theorem polynomial_bound_by_Y {y K Y : ℝ} (hy0 : 0 ≤ y) (hK : 2 ≤ K)
    (hY : 6 * (y + 6 * (K + 1)) ≤ Y) :
    y + 3 + (2 * y + 2) * K + 2 * K * (2 * y + 1) + 4 * K ^ 2 * (y + 1) + 10 * (K + 1) ^ 2 + 2 ≤
      20 * (K + 1) ^ 2 * Y := by
  have h1 : (K + 1) ^ 2 * (6 * (y + 6 * (K + 1))) ≤ (K + 1) ^ 2 * Y :=
    mul_le_mul_of_nonneg_left hY (by positivity)
  have h2 : 0 ≤ y * K := mul_nonneg hy0 (by linarith)
  have h3 : 0 ≤ y * K ^ 2 := mul_nonneg hy0 (by positivity)
  have h4 : 0 ≤ K ^ 3 := by positivity
  nlinarith

private theorem recursive_bound_step2 {T y D K J R Γ SL U Q matrix_weighted_bound_property E c n j h_zero_smul e_two_arg_function k Z : ℝ}
    (hΓ : R + SL + U - E ≤ Γ) (r_nonneg : 0 ≤ R) (hR : R ≤ 2 * K * J)
    (sl_condition : SL ≤ K * (h_zero_smul + 2 * K * J)) (hQ : Q ≤ SL + j * c) (hU : U ≤ n * c) (h_eval_eq_zero : matrix_weighted_bound_property ≤ Q + U)
    (h_poly_coeff_nonneg : h_zero_smul ≤ e_two_arg_function) (l_pos : J ≤ k * h_zero_smul) (hk : 1 ≤ k) (factorial_degree_bound : k * Z ≤ T)
    (morphism_evaluation_at_points : y + 3 + (2 * y + 2) * K + 2 * K * (2 * y + 1) + 4 * K ^ 2 * (y + 1) + 10 * (K + 1) ^ 2 + 2 ≤ Z)
    (h_d_in_adjoin : D + 1 ≤ T) (hy0 : 0 ≤ y) (hE : 0 ≤ E) (hK : 2 ≤ K)
    (hB : T * j * c + (2 * y + 1) * n * c + (j + n) * c + T * E ≤ J) (left_kernel_of_one_minus_eps : 0 ≤ J) :
    J ≤ (T - 2 * y - 1) * Γ - (D + 1) * R - 10 * (K + 1) ^ 2 * J -
      (T * (Q + U) + matrix_weighted_bound_property + (y + 3) * e_two_arg_function - T * e_two_arg_function) := by
  set w := y + 3 + (2 * y + 2) * K with hw
  have hw0 : 0 ≤ w := by positivity
  have h_morphism_eval_2 : w ≤ Z := by nlinarith
  have h_z_nonneg : 0 ≤ Z := hw0.trans h_morphism_eval_2
  have h_torus : Z ≤ T := le_trans (le_mul_of_one_le_left h_z_nonneg hk) factorial_degree_bound
  have eval_at_zero : 0 ≤ h_zero_smul := by nlinarith
  have p1 : (T - 2 * y - 1) * (R + SL + U - E) ≤ (T - 2 * y - 1) * Γ :=
    mul_le_mul_of_nonneg_left hΓ (by nlinarith)
  have p2 : T * Q ≤ T * (SL + j * c) := mul_le_mul_of_nonneg_left hQ (by linarith)
  have main_composite_result_height_bounds : (2 * y + 1) * U ≤ (2 * y + 1) * (n * c) := mul_le_mul_of_nonneg_left hU (by linarith)
  have primrec2_pair_fst : 0 ≤ (2 * y + 1) * E := mul_nonneg (by linarith) hE
  have primrec2_const_second : 0 ≤ (T - D - 1) * R := mul_nonneg (by linarith) r_nonneg
  have hecke_Hv_satisfies_condition : (2 * y + 1) * R ≤ (2 * y + 1) * (2 * K * J) := mul_le_mul_of_nonneg_left hR (by linarith)
  have prime_bound : (2 * y + 2) * SL ≤ (2 * y + 2) * (K * (h_zero_smul + 2 * K * J)) :=
    mul_le_mul_of_nonneg_left sl_condition (by linarith)
  have power_eight_le_two_pow : (T - y - 3) * h_zero_smul ≤ (T - y - 3) * e_two_arg_function := mul_le_mul_of_nonneg_left h_poly_coeff_nonneg (by nlinarith)
  have lower_bound_9 : 0 ≤ (T - w - k * (Z - w)) * h_zero_smul := mul_nonneg (by nlinarith) eval_at_zero
  have h_w_pos_2 : 0 ≤ (Z - w) * (k * h_zero_smul - J) := mul_nonneg (by linarith) (by linarith)
  have p11 : 0 ≤ (Z - (w + 2 * K * (2 * y + 1) + 4 * K ^ 2 * (y + 1) + 10 * (K + 1) ^ 2 + 2)) * J :=
    mul_nonneg (by linarith) left_kernel_of_one_minus_eps
  nlinarith

theorem main_result_growth_to_parameter_implication : main_implication_statement_witt_vector_valuation_filtration_3_2 := by
  intro hF F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC j hj R Γ r_nonneg hR hΓ
  obtain ⟨hk, hs, hr, h_extra_82, h_d_in_adjoin, h_kernel_bound_3, hKW, -, obtain_hyp, h_first_3, -, -, h_extra_52, -, -, -, -, hMin, length_le_diam, -⟩ := hP
  have hmono : Monotone d.L := hMin.2.1
  have hK2 : 2 ≤ d.K := by omega
  have d_k_le_g : d.K ≤ g := by
    have : d.K + 1 ≤ (d.K + 1) ^ d.K := Nat.le_self_pow (by omega) _
    omega
  have h_threshold_le_t : d.T ≤ g := h_kernel_bound_3.trans h_first_3
  have hjs : j.val ≤ s := Nat.lt_succ_iff.mp j.2
  have hj1 : 1 ≤ j.val := le_trans (le_max_left _ _) hj
  set Y := 2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1)) with hY
  have h_diag_nonneg_2 : 6 * (d.codimension_irreducible_component_dimension_3 j + 6 * (d.K + 1)) ≤ Y := by
    refine (times_6_bound d hj1 hjs).trans ?_
    rw [hY]; gcongr; omega
  have h_k_z_eq : k * (20 * (d.K + 1) ^ 2 * Y) ≤ d.T := by
    calc k * (20 * (d.K + 1) ^ 2 * Y) = 20 * k * (d.K + 1) ^ 2 * Y := by ring
      _ ≤ d.T := obtain_hyp
  have morphism_eq_z : Y ≤ 20 * (d.K + 1) ^ 2 * Y := Nat.le_mul_of_pos_left _ (by positivity)
  have dim_bound_4 : 20 * (d.K + 1) ^ 2 * Y ≤ d.T := le_trans (Nat.le_mul_of_pos_left _ hk) h_k_z_eq
  have h_le_submodule : 2 * d.codimension_irreducible_component_dimension_3 j + 1 ≤ d.T := by omega
  have hG := cubic_growth_lower_bound_ambient hF g
  generalize step_three 0 2 g = generic_point_structure at hG h_extra_52
  have h_extra_65 : 1000 * ((g : ℝ) + 1) ^ 6 ≤ (generic_point_structure : ℝ) := by exact_mod_cast hG
  have h_gen_point_nonneg : (0 : ℝ) ≤ generic_point_structure := Nat.cast_nonneg _
  have hfe := height_bound_constant_nonneg_height_bound_main_3 F
  have hh := one_le_height_bound c
  have h_in_vanishing_ideal_2 : (generic_point_structure : ℝ) ≤ d.J := by nlinarith
  have g_times_const_le_j : (generic_point_structure : ℝ) * height_bound_constant_def F ≤ d.J := by nlinarith
  have h_pos_2 : 0 < d.J := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) h_extra_65) h_in_vanishing_ideal_2
  have h_pos_product_5 : (0 : ℝ) < 10 * d.K * d.T := by
    have : 0 < d.T := by omega
    positivity
  have hx : 0 ≤ d.J / (10 * d.K * d.T) := (div_pos h_pos_2 h_pos_product_5).le
  obtain ⟨l_ne_one, path_extension_with_constraints⟩ := log_term_bounds d hx
  have h_lam_pos : 0 < d.log_threshold := lt_of_lt_of_le (div_pos h_pos_2 h_pos_product_5) l_ne_one
  have hl : 10 * (d.K : ℝ) * d.T * d.log_threshold ≤ d.J + 10 * d.K * d.T := by
    have := mul_le_mul_of_nonneg_left path_extension_with_constraints h_pos_product_5.le
    rwa [mul_add, mul_div_cancel₀ _ h_pos_product_5.ne', mul_one] at this
  have h_k_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have h_left_kernel_6 : ∀ a, d.J ≤ k * d.L a := fun a => by
    have := length_le_diam a
    rw [div_lt_iff₀ h_k_pos] at this
    linarith
  have hL : ∀ a, 0 < d.L a := fun a => lt_trans (div_pos h_pos_2 h_k_pos) (length_le_diam a)
  set l := d.log_threshold with h_l_eq
  set N2 : ℝ := (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 with hN2
  set cc := N2 + l with hcc
  set SL := ∑ k : Fin s with k.val < j.val, d.L k with sl_def
  set Q := ∑ i : Fin (s + r) with i.val < j.val, (d.size j i : ℝ) * l with q_zero_eq
  set U := ∑ i : Fin (s + r) with j.val ≤ i.val, (d.size j i : ℝ) * l with submatrix_def
  have hsum : ∑ i, (d.size j i : ℝ) * l = Q + U := by
    rw [q_zero_eq, submatrix_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (s + r) => i.val < j.val)]
    simp only [not_lt]
  have h_sum_l_eq_ext := sum_L_eq_sum_extended_L d hjs
  have hQ : Q ≤ SL + j.val * cc := by
    calc Q ≤ ∑ i : Fin (s + r) with i.val < j.val,
          ((if i.val < j.val then extend_L_to_nat d i else 0) + cc) :=
          Finset.sum_le_sum fun i _ => polynomial_power_inequality_witt_vector_valuation_filtration_3 d h_lam_pos hL hjs i
      _ = ∑ n ∈ Finset.range j.val, ((if n < j.val then extend_L_to_nat d n else 0) + cc) :=
          fin_sum_eq_range_sum (fun n => (if n < j.val then extend_L_to_nat d n else 0) + cc) (by omega)
      _ = SL + j.val * cc := by
          rw [Finset.sum_add_distrib, sl_def, h_sum_l_eq_ext, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          congr 1
          exact Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_range.mp hn)
  have hU : U ≤ ((s + r : ℕ) : ℝ) * cc := by
    calc U ≤ (Finset.univ.filter fun i : Fin (s + r) => j.val ≤ i.val).card • cc :=
          Finset.sum_le_card_nsmul _ _ _ fun i hi =>
            (size_outside_range_bounds d h_lam_pos i (not_lt.mpr (Finset.mem_filter.mp hi).2)).2
      _ ≤ ((s + r : ℕ) : ℝ) * cc := by
          rw [nsmul_eq_mul]
          have hc0 : 0 ≤ cc := by positivity
          have : ((Finset.univ.filter fun i : Fin (s + r) => j.val ≤ i.val).card : ℝ) ≤ (s + r : ℕ) := by
            exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
          exact mul_le_mul_of_nonneg_right this hc0
  have h_eval_eq_zero : ((Finset.univ.sup (d.size j) : ℕ) : ℝ) * l ≤ Q + U := by
    rw [← hsum, ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ h_lam_pos.le
    exact_mod_cast Finset.sup_le fun i _ =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have size_le_sum : ∀ i, d.size j i ≤ ∑ i, d.size j i := fun i =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hB : d.T * (j.val : ℝ) * cc + (2 * (d.codimension_irreducible_component_dimension_3 j : ℝ) + 1) * ((s + r : ℕ) : ℝ) * cc +
      ((j.val : ℝ) + ((s + r : ℕ) : ℝ)) * cc +
      d.T * (N2 + 2 * (((s + r : ℕ) : ℝ) + 1) ^ 2 * height_bound_constant_def F) ≤ d.J := by
    have h_n2_le_ceiling : N2 ≤ (((s + r) ^ 2 : ℕ) : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) (by
        have := Real.log_two_lt_d9; linarith)
    have unit_inverse_in_group : d.K ≤ g + 1 := by omega
    have seq_q_param_toM : d.T ≤ g + 1 := by omega
    have h_sum_bound_31 : s + r ≤ g + 1 := by omega
    have sum_le_bound_2 : s + r + 1 ≤ g + 1 := by omega
    have eval_homogeneous_scaling_integral_nullstellensatz : 3 * d.K * d.T * (s + r) ^ 2 + 3 * d.K * d.T + d.T * (s + r) ^ 2 ≤ 7 * (g + 1) ^ 6 := by
      have h1 : d.K * d.T * (s + r) ^ 2 ≤ (g + 1) ^ 6 := by
        calc d.K * d.T * (s + r) ^ 2 ≤ (g + 1) * (g + 1) * (g + 1) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul unit_inverse_in_group seq_q_param_toM) (Nat.pow_le_pow_left h_sum_bound_31 2)
          _ ≤ (g + 1) ^ 6 := by rw [← pow_two, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have h2 : d.K * d.T ≤ (g + 1) ^ 6 := by
        calc d.K * d.T ≤ (g + 1) * (g + 1) := Nat.mul_le_mul unit_inverse_in_group seq_q_param_toM
          _ ≤ (g + 1) ^ 6 := by rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have h3 : d.T * (s + r) ^ 2 ≤ (g + 1) ^ 6 := by
        calc d.T * (s + r) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 := Nat.mul_le_mul seq_q_param_toM (Nat.pow_le_pow_left h_sum_bound_31 2)
          _ ≤ (g + 1) ^ 6 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      nlinarith
    have h_t_n_sq_le_p : d.T * (s + r + 1) ^ 2 ≤ (g + 1) ^ 6 := by
      calc d.T * (s + r + 1) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 := Nat.mul_le_mul seq_q_param_toM (Nat.pow_le_pow_left sum_le_bound_2 2)
        _ ≤ (g + 1) ^ 6 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    refine linear_combination_bound_witt_vector_valuation_filtration_3 (T := d.T) (y := d.codimension_irreducible_component_dimension_3 j) (K := d.K) (l := l) (ceiling_of_N := (((s + r) ^ 2 : ℕ) : ℝ))
      (P := ((g : ℝ) + 1) ^ 6) (G := (generic_point_structure : ℝ)) rfl rfl (by positivity) h_n2_le_ceiling h_lam_pos.le hl
      (by exact_mod_cast (le_trans hjs (by omega) : j.val ≤ d.K)) (by positivity)
      (by exact_mod_cast h_extra_82) (by exact_mod_cast h_le_submodule) (by exact_mod_cast (by omega : 2 ≤ d.T))
      (by exact_mod_cast (by omega : 1 ≤ d.K)) ?_ ?_ h_extra_65 h_in_vanishing_ideal_2 g_times_const_le_j hfe
    · exact_mod_cast eval_homogeneous_scaling_integral_nullstellensatz
    · exact_mod_cast h_t_n_sq_le_p
  have m_eq_ceil : ((d.T - 2 * d.codimension_irreducible_component_dimension_3 j - 1 : ℕ) : ℝ) = d.T - 2 * d.codimension_irreducible_component_dimension_3 j - 1 := by
    rw [Nat.sub_sub, Nat.cast_sub h_le_submodule]; push_cast; ring
  rw [m_eq_ceil]
  have h_d_plus_one_le_t : (d.D : ℝ) + 1 ≤ d.T := by exact_mod_cast h_d_in_adjoin
  have hy0 : (0 : ℝ) ≤ d.codimension_irreducible_component_dimension_3 j := Nat.cast_nonneg _
  have inner_sum_bound : 2 * (d.codimension_irreducible_component_dimension_3 j : ℝ) + 1 ≤ d.T := by exact_mod_cast h_le_submodule
  have hE : 0 ≤ N2 + 2 * ((s : ℝ) + r + 1) ^ 2 * height_bound_constant_def F := by positivity
  have d_degree_bound : (2 : ℝ) ≤ d.K := by exact_mod_cast hK2
  have j_not_in_k : (j.val : ℝ) ≤ d.K := by exact_mod_cast (by omega : j.val ≤ d.K)
  have h_n_inl : 0 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 := by positivity
  have hs0 : 0 < s + r := by omega
  push_cast at hU hB
  by_cases differentiability_of_specific_matrix_map : j.val = d.first
  ·
    have hb : d.T * d.size_at_zero j ≤ d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) +
        (d.codimension_irreducible_component_dimension_3 j + 3) * d.size_at_zero j := by
      have h1 : d.size_at_zero j ≤ ∑ i, d.size j i := by
        unfold data_bundle_witt_vector_valuation_filtration_3.size_at_zero; rw [dite_eq_left hs0]; exact size_le_sum _
      exact (Nat.mul_le_mul_left d.T h1).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have house_pow_le_pow_house : (d.shifted_n j : ℝ) * l = d.T * (Q + U) + ((Finset.univ.sup (d.size j) : ℕ) : ℝ) * l +
        (d.codimension_irreducible_component_dimension_3 j + 3) * ((d.size_at_zero j : ℝ) * l) - d.T * ((d.size_at_zero j : ℝ) * l) := by
      rw [data_bundle_witt_vector_valuation_filtration_3.shifted_n, ite_eq_left differentiability_of_specific_matrix_map, Nat.cast_sub hb]
      push_cast
      rw [← hsum, ← Finset.sum_mul]
      ring
    have h_poly_coeff_nonneg : d.L ⟨0, hs⟩ ≤ (d.size_at_zero j : ℝ) * l := by
      unfold data_bundle_witt_vector_valuation_filtration_3.size_at_zero; rw [dite_eq_left hs0]
      have h0 : d.L ⟨0, hs⟩ + (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ (d.size j ⟨0, hs0⟩ : ℝ) * l :=
        (size_within_range_bounds d h_lam_pos hL (j := j.val) ⟨0, hs0⟩ (by show 0 < j.val; omega) hs).1
      linarith only [h0, h_n_inl]
    have sl_condition : SL ≤ d.K * (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := by
      have l_pos := hL ⟨0, hs⟩
      have k_j_eq_j : 0 ≤ 2 * (d.K : ℝ) * d.J := by positivity
      rw [sl_def, h_sum_l_eq_ext]
      calc ∑ n ∈ Finset.range j.val, extend_L_to_nat d n
          ≤ ∑ n ∈ Finset.range j.val, (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnj := Finset.mem_range.mp hn
            have hns : n < s := by omega
            unfold extend_L_to_nat; rw [dite_eq_left hns]
            rcases L_below_2KJ_before_first d hmono ⟨n, hns⟩ (by show n < d.first; omega) with h | h
            · linarith
            · have : (⟨n, hns⟩ : Fin s) = ⟨0, hs⟩ := Fin.ext h
              rw [this]; linarith
        _ = j.val * (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ d.K * (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := mul_le_mul_of_nonneg_right j_not_in_k (by positivity)
    have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have factorial_degree_bound : (k : ℝ) * (20 * ((d.K : ℝ) + 1) ^ 2 * (Y : ℝ)) ≤ d.T := by exact_mod_cast h_k_z_eq
    have h_exp_neg_small_2 : 6 * ((d.codimension_irreducible_component_dimension_3 j : ℝ) + 6 * ((d.K : ℝ) + 1)) ≤ (Y : ℝ) := by exact_mod_cast h_diag_nonneg_2
    have key := recursive_bound_step2 hΓ r_nonneg hR sl_condition hQ hU h_eval_eq_zero h_poly_coeff_nonneg (h_left_kernel_6 _) from_membership factorial_degree_bound
      (polynomial_bound_by_Y hy0 d_degree_bound h_exp_neg_small_2) h_d_plus_one_le_t hy0 hE d_degree_bound hB h_pos_2.le
    rw [← house_pow_le_pow_house] at key
    exact key
  ·
    have hlt : d.first < j.val := lt_of_le_of_ne hj (Ne.symm differentiability_of_specific_matrix_map)
    have hf1 : 1 ≤ d.first := le_max_left _ _
    have h_j_lt_s_r : j.val - 1 < s + r := by omega
    have j_val_lt_s : j.val - 1 < s := by omega
    have hlast : d.size_at_pred j = d.size j ⟨j.val - 1, h_j_lt_s_r⟩ := by
      unfold data_bundle_witt_vector_valuation_filtration_3.size_at_pred; rw [dite_eq_left h_j_lt_s_r]
    have y_le_p : 6 * (d.codimension_irreducible_component_dimension_3 (j.val - 1) + 6 * (d.K + 1)) ≤ Y := by
      refine (times_6_bound d (by omega) (by omega)).trans ?_
      rw [hY]; gcongr; omega
    have factorial_smul_divided_power := recurrence_witt_vector_valuation_filtration_3 d hj1 hjs
    have hb : d.codimension_irreducible_component_dimension_3 (j.val - 1) * d.size_at_pred j ≤ d.T * ∑ i, d.size j i +
        Finset.univ.sup (d.size j) + d.codimension_irreducible_component_dimension_3 j * d.size_at_pred j := by
      have h1 : d.codimension_irreducible_component_dimension_3 (j.val - 1) ≤ d.T := by omega
      have h2 : d.size_at_pred j ≤ ∑ i, d.size j i := by rw [hlast]; exact size_le_sum _
      exact (Nat.mul_le_mul h1 h2).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have house_pow_le_pow_house : (d.shifted_n j : ℝ) * l = d.T * (Q + U) + ((Finset.univ.sup (d.size j) : ℕ) : ℝ) * l +
        d.codimension_irreducible_component_dimension_3 j * ((d.size_at_pred j : ℝ) * l) - (d.codimension_irreducible_component_dimension_3 j + ((2 * d.codimension_irreducible_component_dimension_3 j + 1) * (j.val + 1) + 1 +
          11 * (d.K + 1))) * ((d.size_at_pred j : ℝ) * l) := by
      rw [data_bundle_witt_vector_valuation_filtration_3.shifted_n, ite_eq_right differentiability_of_specific_matrix_map, Nat.cast_sub hb, factorial_smul_divided_power]
      push_cast
      rw [← hsum, ← Finset.sum_mul]
      ring
    have h_support_finite_3 : 2 * d.K * d.J ≤ d.L ⟨j.val - 1, j_val_lt_s⟩ :=
      L_lower_bound_at_first d hmono _ (by show d.first ≤ j.val - 1; omega)
    have h_key_result : d.L ⟨j.val - 1, j_val_lt_s⟩ ≤ (d.size_at_pred j : ℝ) * l := by
      rw [hlast]
      have h0 : d.L ⟨j.val - 1, j_val_lt_s⟩ + (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤
          (d.size j ⟨j.val - 1, h_j_lt_s_r⟩ : ℝ) * l :=
        (size_within_range_bounds d h_lam_pos hL (j := j.val) ⟨j.val - 1, h_j_lt_s_r⟩ (by show j.val - 1 < j.val; omega)
          j_val_lt_s).1
      linarith only [h0, h_n_inl]
    have sl_condition : SL ≤ j.val * d.L ⟨j.val - 1, j_val_lt_s⟩ := by
      rw [sl_def, h_sum_l_eq_ext]
      calc ∑ n ∈ Finset.range j.val, extend_L_to_nat d n
          ≤ ∑ n ∈ Finset.range j.val, d.L ⟨j.val - 1, j_val_lt_s⟩ := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnj := Finset.mem_range.mp hn
            have hns : n < s := by omega
            unfold extend_L_to_nat; rw [dite_eq_left hns]
            exact hmono (Fin.mk_le_mk.mpr (by omega))
        _ = j.val * d.L ⟨j.val - 1, j_val_lt_s⟩ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have key := recursive_bound_step1 hΓ r_nonneg hR h_support_finite_3 sl_condition hQ hU h_eval_eq_zero h_key_result h_d_plus_one_le_t hy0 inner_sum_bound hE (Nat.cast_nonneg _) j_not_in_k d_degree_bound hB
      h_pos_2.le
    rw [← house_pow_le_pow_house] at key
    exact key

end bounded_height_framework_2.witt_vector_valuation_filtration
