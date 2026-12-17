module
public import Proofs.iterate_step_gap_bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Proofs.truncation_defect_bound

@[expose] public section

open MeasureTheory
noncomputable section
namespace additive_combinatorics_sieve.zmod_equidistribution_main

def defect_term (t lam μ : ℝ) : ℝ := 2 * min 1 (μ / t) - 2 * μ / lam - 1

def block_diagonal_matrix_house_bound_infrastructure (j : ℕ) (lo hi : ℝ) (i : ℕ) (μ : ℝ) : ℝ := if i < j ∧ μ ∈ Set.Ioo lo hi then 1 else 0

def composite_approximation_weight (j : ℕ) (de e quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL : ℝ) (i : ℕ) (μ : ℝ) : ℝ :=
  max (min (4 * (iterate_step_gap_bounds.fold_list (defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one μ) e ((4 * j + 2) ^ 3) i - iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j)) 1 +
      min (20 / de * iterate_step_gap_bounds.fold_list (defect_term trans_basis_subset h_extended_model μ) e ((4 * j + 2) ^ 3) i) 1 +
      min (20 / de * iterate_step_gap_bounds.fold_list (defect_term h_convex_comb_2 lL μ) e ((4 * j + 2) ^ 3) i) 1 - 2) 0

theorem upper_bound_one_truncation_defect_and_composite_approximation_2 {t lam μ : ℝ} (is_homogeneous : 0 < lam) (hμ : 0 ≤ μ) : defect_term t lam μ ≤ 1 := by
  unfold defect_term
  have h1 : min 1 (μ / t) ≤ 1 := min_le_left _ _
  have h2 : 0 ≤ 2 * μ / lam := div_nonneg (by linarith) is_homogeneous.le
  linarith

theorem measurable_truncation_defect_and_composite_approximation_2 (t lam : ℝ) : Measurable (defect_term t lam) := by
  unfold defect_term
  exact (((measurable_const.min (measurable_id.div_const t)).const_mul 2).sub
    ((measurable_id.const_mul 2).div_const lam)).sub measurable_const

theorem lower_bound_neg_one {t lam μ : ℝ} (ht : 0 < t) (main_result_with_hypotheses_padic_matrix_lie_algebra : t ≤ lam) (hμ : μ ≤ 0) : defect_term t lam μ ≤ -1 := by
  unfold defect_term
  have is_homogeneous : 0 < lam := ht.trans_le main_result_with_hypotheses_padic_matrix_lie_algebra
  have h1 : min 1 (μ / t) ≤ μ / t := min_le_right _ _
  have h2 : μ / t ≤ μ / lam := by
    rw [div_le_div_iff₀ ht is_homogeneous]
    nlinarith
  have h3 : 2 * μ / lam = 2 * (μ / lam) := by ring
  linarith

theorem upper_bound_one_general {t lam : ℝ} (ht : 0 < t) (main_result_with_hypotheses_padic_matrix_lie_algebra : t ≤ lam) (μ : ℝ) : defect_term t lam μ ≤ 1 := by
  rcases le_total 0 μ with hμ | hμ
  · exact upper_bound_one_truncation_defect_and_composite_approximation_2 (ht.trans_le main_result_with_hypotheses_padic_matrix_lie_algebra) hμ
  · linarith [lower_bound_neg_one ht main_result_with_hypotheses_padic_matrix_lie_algebra hμ]

theorem lower_bound_near_one {lo hi t lam : ℝ} {N : ℕ} (hN : 0 < N) (hlo : 0 < lo) (ht : 0 < t) (t_le_lower_bound : t ≤ lo)
    (is_homogeneous : 8 * N * hi ≤ lam) {μ : ℝ} (hμ : μ ∈ Set.Icc lo hi) : 1 - 1 / (4 * N) ≤ defect_term t lam μ := by
  obtain ⟨hμ1, d_pow_ineq⟩ := hμ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hhi : 0 < hi := by linarith
  have h_lam_nonneg : 0 < lam := by nlinarith
  have exists_orthogonal_nilpotent_element : min 1 (μ / t) = 1 := by
    apply min_eq_left
    rw [le_div_iff₀ ht]
    linarith
  unfold defect_term
  rw [exists_orthogonal_nilpotent_element]
  have key : 2 * μ / lam ≤ 1 / (4 * N) := by
    rw [div_le_div_iff₀ h_lam_nonneg (by positivity)]
    nlinarith
  linarith

theorem sign_transition {lo hi de t lam : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (ht : 0 < t) (t_le_lower_bound : t ≤ lo)
    (is_homogeneous : lam = 2 * hi) :
    (∀ μ, hi ≤ μ → defect_term t lam μ ≤ 0) ∧ ∀ μ ∈ Set.Icc lo (hi * (1 - de)), de ≤ defect_term t lam μ := by
  have hhi : 0 < hi := hlo.trans hlh
  have hq : ∀ μ, 2 * μ / lam = μ / hi := by
    intro μ
    rw [is_homogeneous]
    field_simp
  refine ⟨fun μ hμ => ?_, fun μ hμ => ?_⟩
  · unfold defect_term
    have h1 : min 1 (μ / t) ≤ 1 := min_le_left _ _
    have h2 : 1 ≤ μ / hi := by rw [le_div_iff₀ hhi]; linarith
    rw [hq]
    linarith
  · obtain ⟨hμ1, d_pow_ineq⟩ := hμ
    have exists_orthogonal_nilpotent_element : min 1 (μ / t) = 1 := by
      apply min_eq_left
      rw [le_div_iff₀ ht]
      linarith
    unfold defect_term
    rw [exists_orthogonal_nilpotent_element, hq]
    have h2 : μ / hi ≤ 1 - de := by rw [div_le_iff₀ hhi]; linarith
    linarith

theorem sign_transition_strict {lo hi de t lam : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de) (h_one_lt_de : de ≤ 1 / 10)
    (ht : 0 < t) (main_result_with_hypotheses_padic_matrix_lie_algebra : t < lam) (heq : 2 * lo * (1 / t - 1 / lam) = 1) (is_homogeneous : 8 * hi ≤ lam) :
    (∀ μ, 0 ≤ μ → μ ≤ lo → defect_term t lam μ ≤ 0) ∧ ∀ μ ∈ Set.Icc (lo * (1 + de)) hi, de / 6 ≤ defect_term t lam μ := by
  have h_lam_nonneg : 0 < lam := ht.trans main_result_with_hypotheses_padic_matrix_lie_algebra
  have hhi : 0 < hi := hlo.trans hlh
  have key : ∀ μ, 2 * (μ / t) - 2 * μ / lam = μ / lo := by
    intro μ
    have e1 : 2 * (μ / t) - 2 * μ / lam = μ / lo * (2 * lo * (1 / t - 1 / lam)) := by
      field_simp
    rw [e1, heq, mul_one]
  refine ⟨fun μ hμ0 hμ => ?_, fun μ hμ => ?_⟩
  · unfold defect_term
    have h1 : min 1 (μ / t) ≤ μ / t := min_le_right _ _
    have h2 := key μ
    have h3 : μ / lo ≤ 1 := by rw [div_le_iff₀ hlo]; linarith
    linarith
  · obtain ⟨hμ1, d_pow_ineq⟩ := hμ
    unfold defect_term
    rcases le_total 1 (μ / t) with h | h
    · rw [min_eq_left h]
      have h2 : 2 * μ / lam ≤ 1 / 4 := by
        rw [div_le_iff₀ h_lam_nonneg]
        linarith
      linarith
    · rw [min_eq_right h]
      have h2 := key μ
      have h3 : 1 + de ≤ μ / lo := by rw [le_div_iff₀ hlo]; linarith
      linarith

theorem monotone_truncation_defect_and_composite_approximation {t lam e : ℝ} (ht : 0 < t) (main_result_with_hypotheses_padic_matrix_lie_algebra : t ≤ lam) (he : 0 ≤ e) (N i : ℕ) (μ : ℝ) :
    iterate_step_gap_bounds.fold_list (defect_term t lam μ) e N i ≤ iterate_step_gap_bounds.fold_list 1 0 N i := by
  rcases le_total 0 (defect_term t lam μ) with hγ | hγ
  · have h1 := (iterate_step_gap_bounds.gamma_scaling_bounds_iterate_step_gap_bounds hγ he N i).2
    have h2 := upper_bound_one_general ht main_result_with_hypotheses_padic_matrix_lie_algebra μ
    have h3 := iterate_step_gap_bounds.nonneg_iterate_step_gap_bounds 1 0 N i
    nlinarith
  · rw [iterate_step_gap_bounds.zero_gamma hγ he N]
    exact iterate_step_gap_bounds.nonneg_iterate_step_gap_bounds 1 0 N i

theorem nonpositive_zero {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N i : ℕ) : iterate_step_gap_bounds.fold_list γ e N i = 0 := by
  rw [iterate_step_gap_bounds.zero_gamma hγ he N]
  rfl

theorem composite_weight_measurable (j : ℕ) (de e quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL : ℝ) (i : ℕ) :
    Measurable fun μ => composite_approximation_weight j de e quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL i μ := by
  have hH := iterate_step_gap_bounds.measurable_in_gamma (measurable_truncation_defect_and_composite_approximation_2 quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i
  have hU := iterate_step_gap_bounds.measurable_in_gamma (measurable_truncation_defect_and_composite_approximation_2 trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i
  have hL := iterate_step_gap_bounds.measurable_in_gamma (measurable_truncation_defect_and_composite_approximation_2 h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i
  simp only [composite_approximation_weight]
  refine Measurable.max ?_ measurable_const
  refine Measurable.sub ?_ measurable_const
  refine Measurable.add (Measurable.add ?_ ?_) ?_
  · exact Measurable.min ((hH.sub measurable_const).const_mul 4) measurable_const
  · exact Measurable.min (hU.const_mul _) measurable_const
  · exact Measurable.min (hL.const_mul _) measurable_const

theorem measurable_truncation_defect_and_composite_approximation_3 (j : ℕ) (lo hi : ℝ) (i : ℕ) : Measurable fun μ => block_diagonal_matrix_house_bound_infrastructure j lo hi i μ := by
  unfold block_diagonal_matrix_house_bound_infrastructure
  refine Measurable.ite ?_ measurable_const measurable_const
  by_cases hij : i < j
  · simp only [hij, true_and]
    exact measurableSet_Ioo
  · simp [hij]

theorem bounds_zero_one (j : ℕ) (lo hi : ℝ) (i : ℕ) (μ : ℝ) : 0 ≤ block_diagonal_matrix_house_bound_infrastructure j lo hi i μ ∧ block_diagonal_matrix_house_bound_infrastructure j lo hi i μ ≤ 1 := by
  unfold block_diagonal_matrix_house_bound_infrastructure
  split_ifs <;> norm_num

theorem composite_weight_decomposition (j : ℕ) (de e quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL : ℝ) (i : ℕ) (μ : ℝ) :
    composite_approximation_weight j de e quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL i μ = truncation_defect (4 * (iterate_step_gap_bounds.fold_list (defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one μ) e ((4 * j + 2) ^ 3) i - iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j))
      (20 / de * iterate_step_gap_bounds.fold_list (defect_term trans_basis_subset h_extended_model μ) e ((4 * j + 2) ^ 3) i) (20 / de * iterate_step_gap_bounds.fold_list (defect_term h_convex_comb_2 lL μ) e ((4 * j + 2) ^ 3) i) := rfl

theorem composite_weight_approximation_bound {lo hi de e : ℝ} (j : ℕ) (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de) (h_one_lt_de : de ≤ 1 / 10)
    (he : 0 ≤ e) (coroot_commutes_with_other_e : e ≤ de / (50 * ((4 * j + 2) ^ 3 : ℕ))) {quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL : ℝ}
    (hH : 0 < quadruple_a_plus_eight_b_plus_five ∧ quadruple_a_plus_eight_b_plus_five ≤ lo ∧ 8 * ((4 * j + 2) ^ 3 : ℕ) * hi ≤ scaled_square_minus_linear_minus_one) (hU : 0 < trans_basis_subset ∧ trans_basis_subset ≤ lo ∧ h_extended_model = 2 * hi)
    (hL : 0 < h_convex_comb_2 ∧ h_convex_comb_2 < lL ∧ 2 * lo * (1 / h_convex_comb_2 - 1 / lL) = 1 ∧ 8 * hi ≤ lL) :
    (∀ i μ, 0 ≤ composite_approximation_weight j de e quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL i μ ∧ composite_approximation_weight j de e quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL i μ ≤ block_diagonal_matrix_house_bound_infrastructure j lo hi i μ) ∧
      (∀ i < j, ∀ μ ∈ Set.Icc (lo * (1 + de)) (hi * (1 - de)), composite_approximation_weight j de e quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL i μ = 1) ∧
      (∀ i, IntegrableOn (fun μ => (composite_approximation_weight j de e quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL i μ - block_diagonal_matrix_house_bound_infrastructure j lo hi i μ) ^ 2 / μ) (Set.Ioi 0)) ∧
      ∑ i ∈ Finset.range j, ∫ μ in Set.Ioi (0 : ℝ), (composite_approximation_weight j de e quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL i μ - block_diagonal_matrix_house_bound_infrastructure j lo hi i μ) ^ 2 / μ ≤
        3 * j * de := by
  obtain ⟨w_height_bound, h_second_2, hlH⟩ := hH
  obtain ⟨htU, second_component_2, h_remaining_38⟩ := hU
  obtain ⟨h_intro_16, heql_witness, heqL, h_lift_mem_span⟩ := hL
  have hhi : 0 < hi := hlo.trans hlh
  have h_pos_n : (0 : ℝ) < ((4 * j + 2) ^ 3 : ℕ) := by positivity
  have hN1 : (1 : ℝ) ≤ ((4 * j + 2) ^ 3 : ℕ) := by
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have h_log_bound_26 : quadruple_a_plus_eight_b_plus_five ≤ scaled_square_minus_linear_minus_one := by nlinarith
  have h_measure_bound_5 : trans_basis_subset ≤ h_extended_model := by rw [h_remaining_38]; linarith
  have hw0 : ∀ k, 0 ≤ iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) k := fun k => iterate_step_gap_bounds.nonneg_iterate_step_gap_bounds 1 0 _ k
  have hwa : Antitone (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3)) := iterate_step_gap_bounds.antitone_in_i le_rfl _
  have hwq : ∀ k, iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) k ≤ ((4 * j + 2) ^ 3 : ℕ) / 4 :=
    fun k => iterate_step_gap_bounds.upper_bound_N4 le_rfl le_rfl _ k
  have linear_map_diff : ∀ i < j, 1 / 2 ≤ iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) i - iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) (i + 1) :=
    fun i hi => iterate_step_gap_bounds.consecutive_gap j hi
  have heN : e * ((4 * j + 2) ^ 3 : ℕ) ≤ de / 50 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 50 * ((4 * j + 2) ^ 3 : ℕ))).1 coroot_commutes_with_other_e
    nlinarith
  have exists_nonsingular_matrix : ∀ i μ, 0 ≤ composite_approximation_weight j de e quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL i μ ∧ composite_approximation_weight j de e quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL i μ ≤ block_diagonal_matrix_house_bound_infrastructure j lo hi i μ := by
    intro i μ
    rw [composite_weight_decomposition]
    refine ⟨truncation_defect_nonneg _ _ _, ?_⟩
    unfold block_diagonal_matrix_house_bound_infrastructure
    split_ifs with hc
    · exact truncation_defect_le_one _ _ _
    · by_cases hij : i < j
      · have hn : μ ∉ Set.Ioo lo hi := fun h => hc ⟨hij, h⟩
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hn
        rcases hn with h | h
        · rcases le_total 0 μ with h0 | h0
          · have hg := (sign_transition_strict hlo hlh hde h_one_lt_de h_intro_16 heql_witness heqL h_lift_mem_span).1 μ h0 h
            refine truncation_defect_w_nonpos _ _ ?_
            rw [nonpositive_zero hg he, mul_zero]
          · have hg := lower_bound_neg_one h_intro_16 heql_witness.le h0
            refine truncation_defect_w_nonpos _ _ ?_
            rw [nonpositive_zero (by linarith) he, mul_zero]
        · have hg := (sign_transition (de := de) hlo hlh htU second_component_2 h_remaining_38).1 μ h
          refine truncation_defect_xU_nonpos _ ?_ _
          rw [nonpositive_zero hg he, mul_zero]
      · have h1 := monotone_truncation_defect_and_composite_approximation w_height_bound h_log_bound_26 he ((4 * j + 2) ^ 3) i μ
        have h2 : iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) i ≤ iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j := hwa (not_lt.1 hij)
        refine truncation_defect_xH_nonpos ?_ _ _
        linarith
  have h_log_cubed_bound_2 : ∀ i < j, ∀ μ ∈ Set.Icc (lo * (1 + de)) (hi * (1 - de)), composite_approximation_weight j de e quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL i μ = 1 := by
    intro i hij μ hμ
    obtain ⟨hμ1, d_pow_ineq⟩ := hμ
    have h_scaled_height_bound : lo ≤ μ := by nlinarith
    have mu_second : μ ≤ hi := by nlinarith
    have hwi : 1 / 2 ≤ iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) i := by
      have := linear_map_diff i hij
      have := hw0 (i + 1)
      linarith
    rw [composite_weight_decomposition]
    apply truncation_defect_all_ge_one
    · have hγ := lower_bound_near_one (N := (4 * j + 2) ^ 3) (by positivity) hlo w_height_bound h_second_2 hlH ⟨h_scaled_height_bound, mu_second⟩
      have hq : 1 / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have h_diag_bound : 0 ≤ defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one μ := by linarith
      have hr := (iterate_step_gap_bounds.gamma_scaling_bounds_iterate_step_gap_bounds h_diag_bound he ((4 * j + 2) ^ 3) i).1
      have h_w_eq_w : iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j ≤ iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) (i + 1) := hwa (by omega)
      have hh := linear_map_diff i hij
      have e1 : (1 - 1 / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ))) * iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) i ≤
          defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one μ * iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) i := mul_le_mul_of_nonneg_right hγ (hw0 i)
      have e2 : (1 - 1 / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ))) * iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) i =
          iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) i - iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) i / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ)) := by ring
      have eval_rename_sum_inr_eq_aeval_map : iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) i / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ)) ≤ 1 / 16 := by
        rw [div_le_iff₀ (by positivity)]
        have := hwq i
        nlinarith
      linarith
    · have hγ := (sign_transition (de := de) hlo hlh htU second_component_2 h_remaining_38).2 μ ⟨h_scaled_height_bound, d_pow_ineq⟩
      have h_diag_bound : 0 ≤ defect_term trans_basis_subset h_extended_model μ := by linarith
      have hr := (iterate_step_gap_bounds.gamma_scaling_bounds_iterate_step_gap_bounds h_diag_bound he ((4 * j + 2) ^ 3) i).1
      have e1 : de * iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) i ≤ defect_term trans_basis_subset h_extended_model μ * iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) i :=
        mul_le_mul_of_nonneg_right hγ (hw0 i)
      have e2 : de * (1 / 2) ≤ de * iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) i := mul_le_mul_of_nonneg_left hwi hde.le
      rw [show 20 / de * iterate_step_gap_bounds.fold_list (defect_term trans_basis_subset h_extended_model μ) e ((4 * j + 2) ^ 3) i = 20 * iterate_step_gap_bounds.fold_list (defect_term trans_basis_subset h_extended_model μ) e ((4 * j + 2) ^ 3) i / de by ring,
        le_div_iff₀ hde]
      linarith
    · have hγ := (sign_transition_strict hlo hlh hde h_one_lt_de h_intro_16 heql_witness heqL h_lift_mem_span).2 μ ⟨hμ1, mu_second⟩
      have h_diag_bound : 0 ≤ defect_term h_convex_comb_2 lL μ := by linarith
      have hr := (iterate_step_gap_bounds.gamma_scaling_bounds_iterate_step_gap_bounds h_diag_bound he ((4 * j + 2) ^ 3) i).1
      have e1 : de / 6 * iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) i ≤ defect_term h_convex_comb_2 lL μ * iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) i :=
        mul_le_mul_of_nonneg_right hγ (hw0 i)
      have e2 : de / 6 * (1 / 2) ≤ de / 6 * iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) i :=
        mul_le_mul_of_nonneg_left hwi (by linarith)
      rw [show 20 / de * iterate_step_gap_bounds.fold_list (defect_term h_convex_comb_2 lL μ) e ((4 * j + 2) ^ 3) i = 20 * iterate_step_gap_bounds.fold_list (defect_term h_convex_comb_2 lL μ) e ((4 * j + 2) ^ 3) i / de by ring,
        le_div_iff₀ hde]
      linarith
  have h_integrable_sq : ∀ i, IntegrableOn (fun μ => (composite_approximation_weight j de e quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL i μ - block_diagonal_matrix_house_bound_infrastructure j lo hi i μ) ^ 2 / μ) (Set.Ioi 0) ∧
      ∫ μ in Set.Ioi (0 : ℝ), (composite_approximation_weight j de e quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL i μ - block_diagonal_matrix_house_bound_infrastructure j lo hi i μ) ^ 2 / μ ≤ 3 * de := by
    intro i
    refine integral_f_over_mu_bound (f := fun μ => (composite_approximation_weight j de e quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL i μ - block_diagonal_matrix_house_bound_infrastructure j lo hi i μ) ^ 2) hlo hlh hde h_one_lt_de
      (((composite_weight_measurable j de e quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL i).sub (measurable_truncation_defect_and_composite_approximation_3 j lo hi i)).pow_const 2) ?_ ?_ ?_
    · intro μ _
      obtain ⟨h0, h1⟩ := exists_nonsingular_matrix i μ
      obtain ⟨index_three, choice_2_aI1_n1_le_k0_2T⟩ := bounds_zero_one j lo hi i μ
      have moller_character_formula : 0 ≤ block_diagonal_matrix_house_bound_infrastructure j lo hi i μ - composite_approximation_weight j de e quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL i μ := by linarith
      have moller_column_decomposition : block_diagonal_matrix_house_bound_infrastructure j lo hi i μ - composite_approximation_weight j de e quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL i μ ≤ 1 := by linarith
      refine ⟨sq_nonneg _, ?_⟩
      nlinarith
    · intro μ _ hμ
      have corollary_Q : block_diagonal_matrix_house_bound_infrastructure j lo hi i μ = 0 := by
        unfold block_diagonal_matrix_house_bound_infrastructure
        rw [if_neg fun h => hμ h.2]
      obtain ⟨h0, h1⟩ := exists_nonsingular_matrix i μ
      rw [corollary_Q] at h1
      show (composite_approximation_weight j de e quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL i μ - block_diagonal_matrix_house_bound_infrastructure j lo hi i μ) ^ 2 = 0
      rw [corollary_Q, le_antisymm h1 h0]
      norm_num
    · intro μ hμ
      obtain ⟨hμ1, d_pow_ineq⟩ := hμ
      show (composite_approximation_weight j de e quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL i μ - block_diagonal_matrix_house_bound_infrastructure j lo hi i μ) ^ 2 = 0
      by_cases hij : i < j
      · have hIoo : μ ∈ Set.Ioo lo hi := ⟨by nlinarith, by nlinarith⟩
        have hb1 : block_diagonal_matrix_house_bound_infrastructure j lo hi i μ = 1 := by
          unfold block_diagonal_matrix_house_bound_infrastructure
          rw [if_pos ⟨hij, hIoo⟩]
        rw [hb1, h_log_cubed_bound_2 i hij μ ⟨hμ1, d_pow_ineq⟩]
        norm_num
      · have corollary_Q : block_diagonal_matrix_house_bound_infrastructure j lo hi i μ = 0 := by
          unfold block_diagonal_matrix_house_bound_infrastructure
          rw [if_neg fun h => hij h.1]
        obtain ⟨h0, h1⟩ := exists_nonsingular_matrix i μ
        rw [corollary_Q] at h1
        rw [corollary_Q, le_antisymm h1 h0]
        norm_num
  refine ⟨exists_nonsingular_matrix, h_log_cubed_bound_2, fun i => (h_integrable_sq i).1, ?_⟩
  calc ∑ i ∈ Finset.range j, ∫ μ in Set.Ioi (0 : ℝ), (composite_approximation_weight j de e quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL i μ - block_diagonal_matrix_house_bound_infrastructure j lo hi i μ) ^ 2 / μ
      ≤ ∑ _i ∈ Finset.range j, 3 * de := Finset.sum_le_sum fun i _ => (h_integrable_sq i).2
    _ = 3 * j * de := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end additive_combinatorics_sieve.zmod_equidistribution_main
