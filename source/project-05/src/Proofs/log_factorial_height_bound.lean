module
public import Proofs.place_component_injectivity
public import Proofs.degree_bound_functions

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField Finset

private theorem log_le_linear_bigraded_wronskian_height (m : ℕ) : Real.log m ≤ m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · have := Real.log_le_sub_one_of_pos (Nat.cast_pos.2 h : (0 : ℝ) < m)
    linarith

private theorem log_factorial_le_quadratic (m : ℕ) : Real.log (m.factorial : ℝ) ≤ (m : ℝ) ^ 2 := by
  have h1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have h2 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos m) h1
  rw [Real.log_pow] at h2
  calc Real.log (m.factorial : ℝ) ≤ m * Real.log m := h2
    _ ≤ m * m := mul_le_mul_of_nonneg_left (log_le_linear_bigraded_wronskian_height m) (Nat.cast_nonneg _)
    _ = (m : ℝ) ^ 2 := by ring

private theorem lower_bounds_height_and_lattice_definitions (n R d : ℕ) :
    5 * d * n ^ 2 + d ^ 2 * n ^ 2 ≤ kappa34_eq_reference n R d ∧ d * n ≤ kappa34_eq_reference n R d ∧
      n ≤ kappa34_eq_reference n R d ∧
      (d * d + d * R ^ n) * n ^ 2 + d * n ^ 2 ≤ kappa34_eq_reference n R d ∧
      (d * d + d * R ^ n) * n ≤ kappa34_eq_reference n R d := by
  set X := R ^ n with hX
  set Q := (n + 1) ^ 2 * (d + 1) ^ 2 * (X + d + 2) with hQ
  have hC : kappa34_eq_reference n R d = 6 * Q := rfl
  have hn2 : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hn1 : n ≤ (n + 1) ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero (n + 1))
  have moller_column_decomposition : d ≤ (d + 1) ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero (d + 1))
  have h_diff_at_zero : d * (d + X + 1) ≤ (d + 1) ^ 2 * (X + d + 2) := Nat.mul_le_mul moller_column_decomposition (by omega)
  have mul_le_bound : d * (d + X) ≤ (d + 1) ^ 2 * (X + d + 2) := Nat.mul_le_mul moller_column_decomposition (by omega)
  have h_d_le_iterate_2 : d * (d + 5) ≤ 6 * (d + 1) ^ 2 := by
    calc d * (d + 5) ≤ (d + 1) * (6 * (d + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6 * (d + 1) ^ 2 := by ring
  have hd : d ≤ (d + 1) ^ 2 * (X + d + 2) :=
    le_trans moller_column_decomposition (Nat.le_mul_of_pos_right _ (by omega))
  have h_q_plus_one_bound : (n + 1) ^ 2 * (d + 1) ^ 2 ≤ Q := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc 5 * d * n ^ 2 + d ^ 2 * n ^ 2 = (d * (d + 5)) * n ^ 2 := by ring
      _ ≤ (6 * (d + 1) ^ 2) * (n + 1) ^ 2 := Nat.mul_le_mul h_d_le_iterate_2 hn2
      _ = 6 * ((n + 1) ^ 2 * (d + 1) ^ 2) := by ring
      _ ≤ 6 * Q := Nat.mul_le_mul_left _ h_q_plus_one_bound
      _ = _ := hC.symm
  · calc d * n ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul hd hn1
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc n ≤ (n + 1) ^ 2 := hn1
      _ ≤ (n + 1) ^ 2 * ((d + 1) ^ 2 * (X + d + 2)) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc (d * d + d * X) * n ^ 2 + d * n ^ 2 = (d * (d + X + 1)) * n ^ 2 := by ring
      _ ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul h_diff_at_zero hn2
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc (d * d + d * X) * n = (d * (d + X)) * n := by ring
      _ ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul mul_le_bound hn1
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm

theorem main_result_with (hP : matrix_permutation_norm_bound_height_and_lattice_definitions_3) : schwarz_lemma_type_I kappa34_eq_reference := by
  intro n R d K _ _ hd L h₁ hL hh T h_infinite_place main_upper_bound_expression hF a b x lam hS
  have h_log_disc_nonneg_2 : 0 ≤ Real.log |(discr K : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (NumberField.discr_ne_zero (K := K))
    exact_mod_cast this
  have hs1 : 1 ≤ minkowski_bound_constant K h₁ := by unfold minkowski_bound_constant; linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hV : lattice_volume_bound (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) a b = 0 := by simp [lattice_volume_bound]
    rw [hV]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Real.log_one, mul_zero, add_zero,
      abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_radical_bound : ∀ w, ((zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression).inf w).det ≠ 0 := fun w =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (h_infinite_place w i) j)).mp (hF.1 w))).ne_zero
  have is_homogeneous_2 := lam_positive_height_and_lattice_definitions _ a b x lam hS h_radical_bound
  have hq_inv : 0 < ∏ j, lam j := prod_pos fun j _ => is_homogeneous_2 j
  have h_pos_n : ∀ v : FinitePlace K, 0 < finite_place_abs_norm_height_and_lattice_definitions v := fun v => lt_trans one_pos (finite_place_value_exceeds_one v)
  have prod_height_pos : 0 < ∏ v ∈ T, ∏ i, finite_place_abs_norm_height_and_lattice_definitions v ^ a v i :=
    prod_pos fun v _ => prod_pos fun i _ => pow_pos (h_pos_n v) _
  have h_log_prod_eq_2 : Real.log (∏ v ∈ T, ∏ i, finite_place_abs_norm_height_and_lattice_definitions v ^ a v i) =
      ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (finite_place_abs_norm_height_and_lattice_definitions v) := by
    rw [Real.log_prod fun v _ => (prod_pos fun i _ => pow_pos (h_pos_n v) _).ne']
    refine sum_congr rfl fun v _ => ?_
    rw [Real.log_prod fun i _ => (pow_pos (h_pos_n v) _).ne']
    exact sum_congr rfl fun i _ => Real.log_pow _ _
  have hV : lattice_volume_bound (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) a b =
      (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
        Real.log (∏ v ∈ T, ∏ i, finite_place_abs_norm_height_and_lattice_definitions v ^ a v i) := by
    rw [h_log_prod_eq_2]; rfl
  have h_ideal_restriction_norm := minkowski_second_theorem (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) a b x lam hS
  have coeff_neg_eq_zero := determinant_product_lower_bound L h₁ hL hh T h_infinite_place main_upper_bound_expression hF
  rw [hd] at h_ideal_restriction_norm coeff_neg_eq_zero
  have hF0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h_prod_bound : ∏ v ∈ T, ∏ i, finite_place_abs_norm_height_and_lattice_definitions v ^ a v i ≤
      ((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
        ((n.factorial : ℝ) ^ d * Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) *
          (∏ j, lam j) ^ d) := by
    calc ∏ v ∈ T, ∏ i, finite_place_abs_norm_height_and_lattice_definitions v ^ a v i ≤
          (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
            ((∏ w : InfinitePlace K, w ((zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression).inf w).det ^ w.mult) *
              ∏ v ∈ T, v ((zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression).fin v).det)) *
            ∏ v ∈ T, ∏ i, finite_place_abs_norm_height_and_lattice_definitions v ^ a v i := le_mul_of_one_le_left prod_height_pos.le coeff_neg_eq_zero
      _ = ((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
            ((∏ w : InfinitePlace K, w ((zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression).inf w).det ^ w.mult) *
              (∏ v ∈ T, v ((zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression).fin v).det) *
              ∏ v ∈ T, ∏ i, finite_place_abs_norm_height_and_lattice_definitions v ^ a v i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_ideal_restriction_norm
            (pow_nonneg (mul_nonneg hF0.le (Real.exp_pos _).le) _)
  have h_up_single := minkowski_main_bound hP (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) a b x lam hS h_radical_bound
    (fun v _ i j => (hL _ _).1) (fun w i j => (hL _ _).2) hn
  rw [hd] at h_up_single
  set P := ∏ j, lam j with h_p_def_3
  set NT := ∏ v ∈ T, ∏ i, finite_place_abs_norm_height_and_lattice_definitions v ^ a v i with h_nt_product
  set index_type_sum_product := ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i with h_exists_bound
  set cone_pullback_descent := Real.log |(discr K : ℝ)| with log_ratio_nonneg
  set F := (n.factorial : ℝ) with h_theta_zero_linear
  set gauge_maps_and_lattice_decompositions := F * Real.exp (n * h₁) with h_extra_39
  set c0 : ℝ := 2 * n * 2 ^ n with hc0_2
  set pair_nb_condition := ((d * n).factorial : ℝ) with h_pair_nb_def
  set nonvanishing_quotient_injectivity := (2 * n * Real.exp h₁) ^ (d * n) with h_height_growth_2
  set degree_bound_structure := Real.sqrt |(discr K : ℝ)| ^ n with h_degree_bound_def
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hdn : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h2n : (0 : ℝ) < 2 * n := by have : (0 : ℝ) < n := Nat.cast_pos.2 hn; linarith
  have hc0 : 0 < c0 := mul_pos h2n (pow_pos two_pos n)
  have hFa : 0 < pair_nb_condition := by rw [h_pair_nb_def]; exact_mod_cast Nat.factorial_pos _
  have point_map_eval : 0 < nonvanishing_quotient_injectivity := pow_pos (mul_pos h2n (Real.exp_pos _)) _
  have hsq : 0 < Real.sqrt |(discr K : ℝ)| := Real.sqrt_pos.2 (abs_pos.2
    (by exact_mod_cast NumberField.discr_ne_zero (K := K)))
  have h_bilinear_bound_2 : 0 < degree_bound_structure := pow_pos hsq n
  have h_gauge_pos : 0 < gauge_maps_and_lattice_decompositions := mul_pos hF0 (Real.exp_pos _)
  have bound_monotone_exponent : P ^ d / (c0 ^ n) ^ d ≤ Real.exp (-index_type_sum_product) * (pair_nb_condition * nonvanishing_quotient_injectivity) * (NT * degree_bound_structure) := by
    have h := h_up_single
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, div_pow] at h
    exact h
  have twisted_gl_identity : P ^ d ≤ (c0 ^ n) ^ d * (Real.exp (-index_type_sum_product) * (pair_nb_condition * nonvanishing_quotient_injectivity) * (NT * degree_bound_structure)) := by
    rwa [div_le_iff₀ (pow_pos (pow_pos hc0 n) d), mul_comm] at bound_monotone_exponent
  have hR1 : 0 < Real.exp (-index_type_sum_product) * (pair_nb_condition * nonvanishing_quotient_injectivity) := mul_pos (Real.exp_pos _) (mul_pos hFa point_map_eval)
  have valuation_compat : 0 < NT * degree_bound_structure := mul_pos prod_height_pos h_bilinear_bound_2
  have h_log_pow_eq : Real.log ((c0 ^ n) ^ d * (Real.exp (-index_type_sum_product) * (pair_nb_condition * nonvanishing_quotient_injectivity) * (NT * degree_bound_structure))) =
      Real.log ((c0 ^ n) ^ d) + -index_type_sum_product + Real.log pair_nb_condition + Real.log nonvanishing_quotient_injectivity + Real.log NT + Real.log degree_bound_structure := by
    rw [Real.log_mul (pow_pos (pow_pos hc0 n) d).ne' (mul_pos hR1 valuation_compat).ne',
      Real.log_mul hR1.ne' valuation_compat.ne', Real.log_mul (Real.exp_pos _).ne' (mul_pos hFa point_map_eval).ne',
      Real.log_exp, Real.log_mul hFa.ne' point_map_eval.ne', Real.log_mul prod_height_pos.ne' h_bilinear_bound_2.ne']
    ring
  have h_log_pow : Real.log ((c0 ^ n) ^ d) = ((n : ℝ) * d) * Real.log c0 := by
    rw [← pow_mul, Real.log_pow]
    push_cast
    ring
  have h_log_height_growth : Real.log nonvanishing_quotient_injectivity = ((d : ℝ) * n) * (Real.log (2 * n) + h₁) := by
    rw [h_height_growth_2, Real.log_pow, Real.log_mul h2n.ne' (Real.exp_pos _).ne', Real.log_exp]
    push_cast
    ring
  have log_degree_eq : Real.log degree_bound_structure = n * (cone_pullback_descent / 2) := by
    rw [h_degree_bound_def, Real.log_pow, Real.log_sqrt (abs_nonneg _)]
  have h_log_le_log := Real.log_le_log (pow_pos hq_inv d) twisted_gl_identity
  rw [Real.log_pow, h_log_pow_eq, h_log_pow, h_log_height_growth, log_degree_eq] at h_log_le_log
  have complexification_tensor_lift : 0 < F ^ d * Real.exp index_type_sum_product := mul_pos (pow_pos hF0 d) (Real.exp_pos _)
  have hL2 : 0 < F ^ d * Real.exp index_type_sum_product * P ^ d := mul_pos complexification_tensor_lift (pow_pos hq_inv d)
  have h_coeff_zero_5 := Real.log_le_log prod_height_pos h_prod_bound
  rw [Real.log_mul (pow_pos h_gauge_pos _).ne' hL2.ne', Real.log_pow, Real.log_mul complexification_tensor_lift.ne'
      (pow_pos hq_inv d).ne', Real.log_mul (pow_pos hF0 d).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_pow, Real.log_pow, h_extra_39, Real.log_mul hF0.ne' (Real.exp_pos _).ne',
    Real.log_exp] at h_coeff_zero_5
  push_cast at h_coeff_zero_5
  have h_log_f : Real.log F ≤ (n : ℝ) ^ 2 := log_factorial_le_quadratic n
  have h_log_bound_12 : Real.log pair_nb_condition ≤ ((d : ℝ) * n) ^ 2 := by
    have := log_factorial_le_quadratic (d * n)
    push_cast at this
    exact this
  have tower_le_l : Real.log (2 * n) ≤ 2 * n := by
    have := log_le_linear_bigraded_wronskian_height (2 * n)
    push_cast at this
    exact this
  have linear_le_tower : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_log_nonneg_20 : Real.log c0 ≤ 3 * n := by
    rw [hc0_2, Real.log_mul h2n.ne' (pow_pos two_pos n).ne', Real.log_pow]
    have := mul_le_mul_of_nonneg_left linear_le_tower hnn
    linarith
  obtain ⟨semiconj_map, countable_alg_closed, qc, weighted_matrix_sum, root_of_unity_map⟩ := lower_bounds_height_and_lattice_definitions n R d
  set analytic_stratification_jets : ℝ := (kappa34_eq_reference n R d : ℝ) with cramer_rule_det
  have valuation_subalgebra_aeval : (5 * d * n ^ 2 + d ^ 2 * n ^ 2 : ℝ) ≤ analytic_stratification_jets := by rw [cramer_rule_det]; exact_mod_cast semiconj_map
  have bool_flag_fin4 : ((d : ℝ) * n) ≤ analytic_stratification_jets := by rw [cramer_rule_det]; exact_mod_cast countable_alg_closed
  have rc : (n : ℝ) ≤ analytic_stratification_jets := by rw [cramer_rule_det]; exact_mod_cast qc
  have reindex_multiset_element : (((d : ℝ) * d + d * (R : ℝ) ^ n) * n ^ 2 + d * n ^ 2 : ℝ) ≤ analytic_stratification_jets := by
    rw [cramer_rule_det]; exact_mod_cast weighted_matrix_sum
  have re : (((d : ℝ) * d + d * (R : ℝ) ^ n) * n : ℝ) ≤ analytic_stratification_jets := by rw [cramer_rule_det]; exact_mod_cast root_of_unity_map
  have valuation_compat_3 : 0 ≤ analytic_stratification_jets := Nat.cast_nonneg _
  have hCs : analytic_stratification_jets * (1 + h₁ + cone_pullback_descent) = analytic_stratification_jets + analytic_stratification_jets * h₁ + analytic_stratification_jets * cone_pullback_descent := by ring
  have h_product_nonneg : 0 ≤ analytic_stratification_jets * cone_pullback_descent := mul_nonneg valuation_compat_3 h_log_disc_nonneg_2
  rw [hV]
  unfold minkowski_bound_constant
  rw [← log_ratio_nonneg, abs_le]
  constructor
  ·
    set presentation_data_pade_approximation_main : ℝ := (d : ℝ) * d + d * (R : ℝ) ^ n with h_alg_map_nonzero
    have ceiling_quotient_formula : -(d * Real.log P + (index_type_sum_product - Real.log NT)) ≤
        presentation_data_pade_approximation_main * (Real.log F + n * h₁) + d * Real.log F := by linarith
    have degree_formula_local_embedding_approximation : presentation_data_pade_approximation_main * (Real.log F + n * h₁) + d * Real.log F ≤
        (presentation_data_pade_approximation_main * n ^ 2 + d * n ^ 2) + (presentation_data_pade_approximation_main * n) * h₁ := by
      have e1 : presentation_data_pade_approximation_main * Real.log F ≤ presentation_data_pade_approximation_main * n ^ 2 := mul_le_mul_of_nonneg_left h_log_f (by positivity)
      have e2 : (d : ℝ) * Real.log F ≤ d * n ^ 2 := mul_le_mul_of_nonneg_left h_log_f hdn
      have eval_rename_sum_inr_eq_aeval_map : presentation_data_pade_approximation_main * (Real.log F + n * h₁) = presentation_data_pade_approximation_main * Real.log F + (presentation_data_pade_approximation_main * n) * h₁ := by ring
      linarith
    have unit_shift_lemma : (presentation_data_pade_approximation_main * n ^ 2 + d * n ^ 2) + (presentation_data_pade_approximation_main * n) * h₁ ≤ analytic_stratification_jets + analytic_stratification_jets * h₁ := by
      have bounded_rational_projection_from_linear_map : (presentation_data_pade_approximation_main * n) * h₁ ≤ analytic_stratification_jets * h₁ := mul_le_mul_of_nonneg_right re hh
      linarith
    linarith
  ·
    have ceiling_quotient_formula : (d : ℝ) * Real.log P + (index_type_sum_product - Real.log NT) ≤ ((n : ℝ) * d) * Real.log c0 +
        Real.log pair_nb_condition + ((d : ℝ) * n) * (Real.log (2 * n) + h₁) + n * (cone_pullback_descent / 2) := by linarith
    have e1 : ((n : ℝ) * d) * Real.log c0 ≤ ((n : ℝ) * d) * (3 * n) :=
      mul_le_mul_of_nonneg_left h_log_nonneg_20 (mul_nonneg hnn hdn)
    have e2 : ((d : ℝ) * n) * (Real.log (2 * n) + h₁) ≤ ((d : ℝ) * n) * (2 * n + h₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hdn hnn)
    have eval_rename_sum_inr_eq_aeval_map : ((n : ℝ) * d) * (3 * n) + ((d : ℝ) * n) ^ 2 + ((d : ℝ) * n) * (2 * n + h₁) =
        (5 * d * n ^ 2 + d ^ 2 * n ^ 2 : ℝ) + ((d : ℝ) * n) * h₁ := by ring
    have bounded_rational_projection_from_linear_map : ((d : ℝ) * n) * h₁ ≤ analytic_stratification_jets * h₁ := mul_le_mul_of_nonneg_right bool_flag_fin4 hh
    have bounded_height_and_index_main_implication : (n : ℝ) * (cone_pullback_descent / 2) ≤ analytic_stratification_jets * cone_pullback_descent := by
      have : (n : ℝ) * cone_pullback_descent ≤ analytic_stratification_jets * cone_pullback_descent := mul_le_mul_of_nonneg_right rc h_log_disc_nonneg_2
      have : (0 : ℝ) ≤ n * cone_pullback_descent := mul_nonneg hnn h_log_disc_nonneg_2
      linarith
    linarith

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
