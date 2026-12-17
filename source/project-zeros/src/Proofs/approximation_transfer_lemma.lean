module
public import Proofs.field_sieve_approximation_5
public import Proofs.field_sieve_construction_2
public import Proofs.composite_approximation
import Proofs.projection_contraction_props
import Proofs.truncation_sum_preservation
import Proofs.smoothed_wasserstein_bound
import Proofs.adic_truncation_approximation
import Proofs.field_galois_approximation_2
import Proofs.field_ext_transfer
import Proofs.composite_approx_weight
import Proofs.sieve_property_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.sieve_property_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace parameter_size_constraints

theorem squeeze_between (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} {S : ℝ} {n q₀ q q₁ : ℕ} (h₀ : w.parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : Unit => q₀))
    (h₁ : w.parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : Unit => q₁)) (hq₀ : q₀ ≤ q) (hq₁ : q ≤ q₁) (hq : 0 < q) :
    w.parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : Unit => q) := by
  intro α
  refine ⟨le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hq₁))
    (by positivity)) (h₁ α).1, fun P hP => le_trans ((h₀ α).2 P hP) (by exact_mod_cast hq₀)⟩

theorem downward_closure (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} {S : ℝ} {j n q : ℕ} (hjn : j ≤ n)
    (hq : w.parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : Unit => q)) : w.parameter_size_constraints_complexity_degree_bounds ω S j (fun _ : Unit => q) := by
  intro α
  obtain ⟨nonvanishing_log_representation, ideal_restriction_norm_bound⟩ := hq α
  refine ⟨nonvanishing_log_representation, fun P hP => le_trans ?_ (ideal_restriction_norm_bound P hP)⟩
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 hjn) (by norm_num)) (by positivity)

end parameter_size_constraints

set_option maxHeartbeats 800000 in
theorem main_construction_data_additive_combinatorics_sieve.main_iterative_estimate_additive_combinatorics_sieve (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n n' j : ℕ}
    (hj : 1 ≤ j) (hjn : j ≤ n) (h_j1_le_n : j ≤ n') {lo hi de e : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de)
    (h_one_lt_de : de ≤ 1 / 10) (h_frac_simplify : 20 / de * ((((4 * j + 2) ^ 3) : ℕ) : ℝ) / 4 ≤ S) (he : 0 ≤ e)
    (coroot_commutes_with_other_e : e ≤ de / (50 * ((((4 * j + 2) ^ 3) : ℕ) : ℝ))) {quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL : ℝ}
    (hH : 0 < quadruple_a_plus_eight_b_plus_five ∧ quadruple_a_plus_eight_b_plus_five ≤ lo ∧ 8 * ((((4 * j + 2) ^ 3) : ℕ) : ℝ) * hi ≤ scaled_square_minus_linear_minus_one) (hU : 0 < trans_basis_subset ∧ trans_basis_subset ≤ lo ∧ h_extended_model = 2 * hi)
    (hL : 0 < h_convex_comb_2 ∧ h_convex_comb_2 < lL ∧ 2 * lo * (1 / h_convex_comb_2 - 1 / lL) = 1 ∧ 8 * hi ≤ lL)
    (hz : ∀ i, n' ≤ i → ∀ μ, fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ = 0 ∧ fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ = 0 ∧
      fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ = 0)
    {β : L ≃ₐ[ℚ] L} {q₁ q₀ q : ℕ} [NeZero q₁] [NeZero q₀] [NeZero q] (hq₁ : w.parameter_size_constraints_complexity_degree_bounds ω S n' (fun _ : Unit => q₁))
    (hq₀ : w.parameter_size_constraints_complexity_degree_bounds ω S n' (fun _ : Unit => q₀)) (hq : w.parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : Unit => q)) (q_s_bound : (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 40 ≤ q₁)
    (h_q0_leq_q_sq : (q : ℝ) * S ^ 20 ≤ q₀) (h_pow_ineq_10 : ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * S ^ 20 ≤ q₀)
    {B e₀ : ℝ} (hB : 0 ≤ B) (h_bound_ge : (4 + 40 / de) * B + 40 * S ^ 30 ≤ G) (he₀ : 0 ≤ e₀)
    (fiber_stalk_iso : (4 + 40 / de) * e₀ + 40 / S ≤ 1)
    (h_h_bound : w.compatibility_condition_extension_data_boundedness ω S n' (fun _ (_ : Unit) => fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3)) β (fun _ : Unit => q₁) B e₀)
    (u_r_nonneg : w.compatibility_condition_extension_data_boundedness ω S n' (fun _ (_ : Unit) => fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3)) β (fun _ : Unit => q₁) B e₀)
    (hLr : w.compatibility_condition_extension_data_boundedness ω S n' (fun _ (_ : Unit) => fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3)) β (fun _ : Unit => q₁) B e₀) :
    w.compatibility_condition_extension_data_boundedness ω S n (fun _ (_ : Unit) => sigma_reindexed_sum j (Set.Ioc lo hi)) β (fun _ : Unit => q)
      ((4 + 40 / de) * B + 40 * S ^ 30) ((4 + 40 / de) * e₀ + 40 / S + Real.sqrt (3 * j * de)) := by
  have h_height_bound_6 : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_pos_n : (0 : ℝ) < (((4 * j + 2) ^ 3 : ℕ) : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlH : quadruple_a_plus_eight_b_plus_five ≤ scaled_square_minus_linear_minus_one := by nlinarith [hH.2.1, hH.2.2, hN1]
  have h_remaining_38 : trans_basis_subset ≤ h_extended_model := by linarith [hU.2.1, hU.2.2]
  have correction_term_lattice_approximation_constructions := fun μ => zmod_equidistribution_main.upper_bound_one_truncation_defect_and_composite_approximation_3 hH.1 hlH μ
  have prob_ind_bounds := fun μ => zmod_equidistribution_main.upper_bound_one_truncation_defect_and_composite_approximation_3 hU.1 h_remaining_38 μ
  have defect_function := fun μ => zmod_equidistribution_main.upper_bound_one_truncation_defect_and_composite_approximation_3 hL.1 hL.2.1.le μ
  have h_log_bound_80 := sieve_property_implies_log_bound hS1 (main_construction_data_additive_combinatorics_sieve.parameter_size_constraints_complexity_degree_bounds.omega_is_good w hq₁)
  have h_cubic_bound_2 : (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 ≤ S := by
    have : (1 : ℝ) ≤ 20 / de := by rw [le_div_iff₀ hde]; linarith
    nlinarith
  have transformed_z := vanishing_implies_sieve_property (zmod_equidistribution_main.measurable_truncation_defect_and_composite_approximation_2 quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) correction_term_lattice_approximation_constructions he (fun i hi μ => (hz i hi μ).1)
  have sU := vanishing_implies_sieve_property (zmod_equidistribution_main.measurable_truncation_defect_and_composite_approximation_2 trans_basis_subset h_extended_model) prob_ind_bounds he (fun i hi μ => (hz i hi μ).2.1)
  have antisymmetric_bilinear_form := vanishing_implies_sieve_property (zmod_equidistribution_main.measurable_truncation_defect_and_composite_approximation_2 h_convex_comb_2 lL) defect_function he (fun i hi μ => (hz i hi μ).2.2)
  have bounded_coeff_add : bounded_coefficient_condition_additive_combinatorics_sieve ω S n' (fun _ (_ : Unit) => fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3)) :=
    bounded_family_from_log_bound transformed_z (fun i μ => (upper_bound_N4 correction_term_lattice_approximation_constructions he _ i μ).trans h_cubic_bound_2) hS1 h_log_bound_80
  have hceil : S ≤ (⌈S⌉₊ : ℝ) := Nat.le_ceil S
  have h_ceil_ge_one_3 : (1 : ℝ) ≤ (⌈S⌉₊ : ℝ) := hS1.trans hceil
  have s_pow_20_pos : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
  have q_pos_4 : (0 : ℝ) < q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₀)
  have imag_lower_bound : S ^ 20 ≤ (⌈S⌉₊ : ℝ) ^ 20 := pow_le_pow_left₀ hS0.le hceil 20
  have h_q0_ceil_le_q1 : ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) * S ^ 20 ≤ q₁ := by
    push_cast
    calc (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 20 * S ^ 20 ≤ (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 20 * (⌈S⌉₊ : ℝ) ^ 20 := by gcongr
      _ = (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 40 := by ring
      _ ≤ q₁ := q_s_bound
  have q0_s_pow_bound : (q₀ : ℝ) * S ^ 20 ≤ ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) := by push_cast; gcongr
  have h_pos_product_4 : 0 < q₀ * ⌈S⌉₊ ^ 20 := by
    have : 0 < ⌈S⌉₊ := Nat.ceil_pos.mpr hS0
    exact Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne q₀)) (pow_pos this 20)
  haveI : NeZero (q₀ * ⌈S⌉₊ ^ 20) := ⟨h_pos_product_4.ne'⟩
  have h_param_constraints_5 : w.parameter_size_constraints_complexity_degree_bounds ω S n' (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) := by
    refine parameter_size_constraints.squeeze_between w hq₀ hq₁ ?_ ?_ h_pos_product_4
    · exact_mod_cast (le_mul_of_one_le_right q_pos_4.le s_pow_20_pos).trans q0_s_pow_bound
    · have := (le_mul_of_one_le_right (by positivity) s_pow_20_pos).trans h_q0_ceil_le_q1
      exact_mod_cast this
  have hB1 : B ≤ G := by
    have : (0 : ℝ) ≤ 40 / de := by positivity
    nlinarith [pow_pos hS0 30]
  have he1 : e₀ ≤ 1 := by
    have : (0 : ℝ) ≤ 40 / de := by positivity
    nlinarith [div_pos (by norm_num : (0:ℝ) < 40) hS0]
  have hσ : 2 * (Fintype.card Unit : ℝ) ≤ S := by simp; linarith
  have w_nonzero : ((iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal : ℝ) ≤ S := by
    rw [Real.coe_toNNReal _ (iterate_step_gap_bounds.nonneg_iterate_step_gap_bounds _ _ _ _)]
    exact (iterate_step_gap_bounds.upper_bound_N4 le_rfl le_rfl _ _).trans h_cubic_bound_2
  have h1 := main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.step_indicator_diff_orthogonal_pair_lattice_steps hreg bounded_coeff_add hσ hq₁ h_param_constraints_5 (fun _ => h_q0_ceil_le_q1) w_nonzero hB1 he1 h_h_bound
  have ratio_lower_bound_2 : (400 : ℝ) ≤ 40 / de := by rw [le_div_iff₀ hde]; linarith
  have h_contradiction : (((4 * j + 2) ^ 3 : ℕ) : ℝ) ≤ S := by
    have h_pow_le_pow_48 : (4 : ℝ) ≤ 20 / de := by rw [le_div_iff₀ hde]; linarith
    have h := mul_le_mul_of_nonneg_right h_pow_le_pow_48 (by positivity : (0 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4)
    have e1 : 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
    linarith
  have forall_k_prop : (0 : ℝ) < 1 / S := by positivity
  have h_self_pow : (0 : ℝ) < S ^ 30 := by positivity
  have h_seminorm_3 : decreasing_truncated_sequence_prop n' (fun i μ => fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal) :=
    sieve_property_monotone_composition (a := fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3)) (F := fun x => x - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal) transformed_z
      (fun _ _ h => tsub_le_tsub_right h _) (zero_tsub _) (measurable_id.sub_const _)
  have log_bound_height_and_lattice_definitions : ∀ i μ, ((fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal : ℝ≥0) : ℝ) ≤
      fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ := fun i μ => by exact_mod_cast tsub_le_self
  have h_bounded_coeff_cond_3 : bounded_coefficient_condition_additive_combinatorics_sieve ω S n' (fun _ (_ : Unit) i μ => fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal) :=
    bounded_family_from_log_bound h_seminorm_3 (fun i μ => (log_bound_height_and_lattice_definitions i μ).trans ((upper_bound_N4 correction_term_lattice_approximation_constructions he _ i μ).trans h_cubic_bound_2)) hS1 h_log_bound_80
  have h_coeff_eq_5 : w.compatibility_condition_extension_data_boundedness ω S n' (fun _ (_ : Unit) i μ => fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)
      β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) (B + 2 * S ^ 30) (e₀ + 2 / S) := h1
  have b_le_g : 4 * B + 40 / de * B + 40 * S ^ 30 ≤ G := by
    have e1 : (4 + 40 / de) * B = 4 * B + 40 / de * B := by ring
    linarith
  have h_error_bound_4 : 4 * e₀ + 40 / de * e₀ + 40 / S ≤ 1 := by
    have e1 : (4 + 40 / de) * e₀ = 4 * e₀ + 40 / de * e₀ := by ring
    linarith
  have h_nonneg_ratio : 0 ≤ 40 / de * B := by positivity
  have nonneg_ratio : 0 ≤ 40 / de * e₀ := by positivity
  have div_eq_mul_inv_2 : 40 / S = 40 * (1 / S) := by ring
  have h_iter_le : 2 / S = 2 * (1 / S) := by ring
  have h_poly_bound_5 : ∀ _ : Unit, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * S ^ 40 ≤ ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) := by
    intro _ P hP
    push_cast
    have h := h_pow_ineq_10 P hP
    calc 8 * (P : ℝ) ^ n' * S ^ 40 = 8 * (P : ℝ) ^ n' * S ^ 20 * S ^ 20 := by ring
      _ ≤ (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 20 := mul_le_mul h imag_lower_bound (by positivity) q_pos_4.le
  have seminorm_support : decreasing_truncated_sequence_prop n' (fun i μ => 4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) :=
    sieve_property_monotone_composition (a := fun i μ => fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal) (F := fun x => 4 * x) h_seminorm_3
      (fun _ _ h => mul_le_mul_of_nonneg_left h zero_le) (mul_zero 4) (measurable_id.const_mul 4)
  have h_coefficient_condition : bounded_coefficient_condition_additive_combinatorics_sieve ω S n' (fun _ (_ : Unit) i μ => 4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) :=
    bounded_family_from_log_bound seminorm_support (fun i μ => by
      have := (log_bound_height_and_lattice_definitions i μ).trans (upper_bound_N4 correction_term_lattice_approximation_constructions he _ i μ)
      push_cast
      linarith) hS1 h_log_bound_80
  have h2 : w.compatibility_condition_extension_data_boundedness ω S n' (fun _ (_ : Unit) i μ => 4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      (4 * (B + 2 * S ^ 30)) (4 * (e₀ + 2 / S) + 1 / S) :=
    main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.smul hreg h_bounded_coeff_cond_3 (c := 4) (by norm_num; linarith) h_coefficient_condition h_param_constraints_5 (by linarith) (by linarith)
      (by push_cast; linarith) h_coeff_eq_5
  have h_decreasing_seq_prop : decreasing_truncated_sequence_prop n' (fun i μ => min (4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1) :=
    sieve_property_monotone_composition (a := fun i μ => 4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) (F := fun x => min x 1) seminorm_support
      (fun _ _ h => min_le_min h le_rfl) (by simp) (measurable_id.min measurable_const)
  have bounded_coeff_condition : bounded_coefficient_condition_additive_combinatorics_sieve ω S n' (fun _ (_ : Unit) i μ => min (4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1) :=
    bounded_family_from_log_bound h_decreasing_seq_prop (fun i μ => by
      have h : ((min (4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
      linarith) hS1 h_log_bound_80
  have h3 : w.compatibility_condition_extension_data_boundedness ω S n' (fun _ (_ : Unit) i μ => min (4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      (4 * (B + 2 * S ^ 30) + 2 * S ^ 30) (4 * (e₀ + 2 / S) + 1 / S + 2 / S) :=
    main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.meet_ladder hreg h_coefficient_condition hσ h_param_constraints_5 h_poly_bound_5 (θ := 1) (by norm_num; linarith) (by linarith) (by linarith) h2
  have hρ : ((((20 / de).toNNReal : ℝ≥0)) : ℝ) = 20 / de := Real.coe_toNNReal _ (by positivity)
  have has_retraction : 20 / de ≤ S := by
    have h_dist_bound_15 : (1 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by
      have : (4 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) := by
        have : 4 ≤ (4 * j + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ 4 * j + 2) 3)
        exact_mod_cast this
      linarith
    have h := mul_le_mul_of_nonneg_left h_dist_bound_15 (by positivity : (0 : ℝ) ≤ 20 / de)
    have e1 : 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
    linarith
  have h_ring_eq : 20 / de * e₀ = 40 / de * e₀ / 2 := by ring
  have ratio_simplification : 20 / de * B = 40 / de * B / 2 := by ring
  have poly_bound_3 : ∀ _ : Unit, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * S ^ 40 ≤ (q₁ : ℝ) := by
    intro u P hP
    have h := h_poly_bound_5 u P hP
    have h' : ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) ≤ ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) * S ^ 20 :=
      le_mul_of_one_le_right (by positivity) s_pow_20_pos
    linarith
  have h_coefficient_condition_3 : bounded_coefficient_condition_additive_combinatorics_sieve ω S n' (fun _ (_ : Unit) => fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3)) :=
    bounded_family_from_log_bound sU (fun i μ => (upper_bound_N4 prob_ind_bounds he _ i μ).trans h_cubic_bound_2) hS1 h_log_bound_80
  have h_decreasing_trunc : decreasing_truncated_sequence_prop n' (fun i μ => (20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) :=
    sieve_property_monotone_composition (a := fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3)) (F := fun x => (20 / de).toNNReal * x) sU
      (fun _ _ h => mul_le_mul_of_nonneg_left h zero_le) (mul_zero _) (measurable_id.const_mul _)
  have h_bdd_coeff : bounded_coefficient_condition_additive_combinatorics_sieve ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) :=
    bounded_family_from_log_bound h_decreasing_trunc (fun i μ => by
      push_cast
      rw [hρ]
      have h := upper_bound_N4 prob_ind_bounds he ((4 * j + 2) ^ 3) i μ
      calc 20 / de * ((fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ : ℝ≥0) : ℝ) ≤ 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) := by gcongr
        _ = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
        _ ≤ S := h_frac_simplify) hS1 h_log_bound_80
  have h_pow_le_pow_29 : w.compatibility_condition_extension_data_boundedness ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S) :=
    main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.smul hreg h_coefficient_condition_3 (c := (20 / de).toNNReal) (by rw [hρ]; exact has_retraction) h_bdd_coeff hq₁ hB1 he1 (by rw [hρ]; linarith) u_r_nonneg
  have decreasing_truncated_seq : decreasing_truncated_sequence_prop n' (fun i μ => min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) 1) :=
    sieve_property_monotone_composition (a := fun i μ => (20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) (F := fun x => min x 1) h_decreasing_trunc
      (fun _ _ h => min_le_min h le_rfl) (by simp) (measurable_id.min measurable_const)
  have h_bounded_coeff : bounded_coefficient_condition_additive_combinatorics_sieve ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) 1) :=
    bounded_family_from_log_bound decreasing_truncated_seq (fun i μ => by
      have h : ((min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
      linarith) hS1 h_log_bound_80
  have l_pos_pow5 : w.compatibility_condition_extension_data_boundedness ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S) :=
    main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.meet_ladder hreg h_bdd_coeff hσ hq₁ poly_bound_3 (θ := 1) (by norm_num; linarith) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) h_pow_le_pow_29
  have h_g_mem_u : w.compatibility_condition_extension_data_boundedness ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30 + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S + 2 / S) :=
    main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.convex_combination_toward_point hreg h_bounded_coeff hσ hq₁ h_param_constraints_5 (fun _ => h_q0_ceil_le_q1) (by rw [hρ]; linarith) (by rw [hρ]; linarith) l_pos_pow5
  have bounded_coeff_cond_2 : bounded_coefficient_condition_additive_combinatorics_sieve ω S n' (fun _ (_ : Unit) => fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3)) :=
    bounded_family_from_log_bound antisymmetric_bilinear_form (fun i μ => (upper_bound_N4 defect_function he _ i μ).trans h_cubic_bound_2) hS1 h_log_bound_80
  have h_decreasing_seq : decreasing_truncated_sequence_prop n' (fun i μ => (20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ) :=
    sieve_property_monotone_composition (a := fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3)) (F := fun x => (20 / de).toNNReal * x) antisymmetric_bilinear_form
      (fun _ _ h => mul_le_mul_of_nonneg_left h zero_le) (mul_zero _) (measurable_id.const_mul _)
  have bounded_coefficient_additive : bounded_coefficient_condition_additive_combinatorics_sieve ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ) :=
    bounded_family_from_log_bound h_decreasing_seq (fun i μ => by
      push_cast
      rw [hρ]
      have h := upper_bound_N4 defect_function he ((4 * j + 2) ^ 3) i μ
      calc 20 / de * ((fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ : ℝ≥0) : ℝ) ≤ 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) := by gcongr
        _ = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
        _ ≤ S := h_frac_simplify) hS1 h_log_bound_80
  have analytic_coord_subalg : w.compatibility_condition_extension_data_boundedness ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S) :=
    main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.smul hreg bounded_coeff_cond_2 (c := (20 / de).toNNReal) (by rw [hρ]; exact has_retraction) bounded_coefficient_additive hq₁ hB1 he1 (by rw [hρ]; linarith) hLr
  have decreasing_seq : decreasing_truncated_sequence_prop n' (fun i μ => min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ) 1) :=
    sieve_property_monotone_composition (a := fun i μ => (20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ) (F := fun x => min x 1) h_decreasing_seq
      (fun _ _ h => min_le_min h le_rfl) (by simp) (measurable_id.min measurable_const)
  have h_bounded_coeff_cond_2 : bounded_coefficient_condition_additive_combinatorics_sieve ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ) 1) :=
    bounded_family_from_log_bound decreasing_seq (fun i μ => by
      have h : ((min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
      linarith) hS1 h_log_bound_80
  have gram_det : w.compatibility_condition_extension_data_boundedness ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S) :=
    main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.meet_ladder hreg bounded_coefficient_additive hσ hq₁ poly_bound_3 (θ := 1) (by norm_num; linarith) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) analytic_coord_subalg
  have block_decomp_2 : w.compatibility_condition_extension_data_boundedness ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30 + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S + 2 / S) :=
    main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.convex_combination_toward_point hreg h_bounded_coeff_cond_2 hσ hq₁ h_param_constraints_5 (fun _ => h_q0_ceil_le_q1) (by rw [hρ]; linarith) (by rw [hρ]; linarith) gram_det
  have h_defect_le_one : ∀ i μ, ((min (4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by exact_mod_cast min_le_right _ _
  have min_defect_le_one : ∀ i μ, ((min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by exact_mod_cast min_le_right _ _
  have min_le_one : ∀ i μ, ((min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by exact_mod_cast min_le_right _ _
  have decreasing_seq_prop_2 : decreasing_truncated_sequence_prop n' (fun i μ => min (4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) 1) := cone_property_additive h_decreasing_seq_prop decreasing_truncated_seq
  have h_bdd_coeff_2 : bounded_coefficient_condition_additive_combinatorics_sieve ω S n' (fun _ (_ : Unit) i μ => min (4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) 1) :=
    bounded_family_from_log_bound decreasing_seq_prop_2 (fun i μ => by rw [NNReal.coe_add]; linarith [h_defect_le_one i μ, min_defect_le_one i μ]) hS1 h_log_bound_80
  have h_sub_map_le_sub : w.compatibility_condition_extension_data_boundedness ω S n' (fun _ (_ : Unit) i μ => min (4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) _ _ :=
    main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.add hreg bounded_coeff_condition h_bounded_coeff h_bdd_coeff_2 h_param_constraints_5 (by linarith) (by rw [hρ]; linarith) (by linarith)
      (by rw [hρ]; linarith) h3 h_g_mem_u
  have h_decreasing_seq_4 : decreasing_truncated_sequence_prop n' (fun i μ => min (4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ) 1) := cone_property_additive decreasing_seq_prop_2 decreasing_seq
  have bounded_coeff_cond : bounded_coefficient_condition_additive_combinatorics_sieve ω S n' (fun _ (_ : Unit) i μ => min (4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ) 1) :=
    bounded_family_from_log_bound h_decreasing_seq_4 (fun i μ => by rw [NNReal.coe_add, NNReal.coe_add]; linarith [h_defect_le_one i μ, min_defect_le_one i μ, min_le_one i μ])
      hS1 h_log_bound_80
  have compat_extension : w.compatibility_condition_extension_data_boundedness ω S n' (fun _ (_ : Unit) i μ => min (4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) _ _ :=
    main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.add hreg h_bdd_coeff_2 h_bounded_coeff_cond_2 bounded_coeff_cond h_param_constraints_5 (by rw [hρ]; linarith) (by rw [hρ]; linarith) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) h_sub_map_le_sub block_decomp_2
  have h_k_g_snd : w.compatibility_condition_extension_data_boundedness ω S n' (fun _ (_ : Unit) i μ => min (4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) β (fun _ : Unit => q₀) _ _ :=
    main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.step_indicator_diff_orthogonal_pair_lattice_steps hreg bounded_coeff_cond hσ h_param_constraints_5 hq₀ (fun _ => q0_s_pow_bound) (θ := 2) (by norm_num; linarith)
      (by rw [hρ]; linarith) (by rw [hρ]; linarith) compat_extension
  have hr : ∀ (γ : ℝ → ℝ) (i : ℕ) (μ : ℝ), ((fold_list γ e ((4 * j + 2) ^ 3) i μ : ℝ≥0) : ℝ) = iterate_step_gap_bounds.fold_list (γ μ) e ((4 * j + 2) ^ 3) i :=
    fun γ i μ => Real.coe_toNNReal _ (iterate_step_gap_bounds.nonneg_iterate_step_gap_bounds _ _ _ _)
  have hw : (((iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal : ℝ≥0) : ℝ) = iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j := Real.coe_toNNReal _ (iterate_step_gap_bounds.nonneg_iterate_step_gap_bounds _ _ _ _)
  have hb_eq : ∀ i μ, (((min (4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) : ℝ≥0) : ℝ) = zmod_equidistribution_main.composite_approximation_weight j de e quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL i μ := by
    intro i μ
    rw [zmod_equidistribution_main.expansion_additive_combinatorics_sieve_4 j hde he]
    simp only [NNReal.coe_sub_def, NNReal.coe_add, NNReal.coe_min, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_ofNat,
      hρ, hr, hw]
  obtain ⟨hp1, -, -, radical_sum⟩ := zmod_equidistribution_main.composite_weight_approximation_bound j hlo hlh hde h_one_lt_de he coroot_commutes_with_other_e hH hU hL
  have hbz : ∀ i μ, ¬ (i < j ∧ μ ∈ Set.Ioo lo hi) → (min (4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) = 0 := by
    intro i μ h
    have h1 := (hp1 i μ).2
    rw [← hb_eq] at h1
    simp only [zmod_equidistribution_main.block_diagonal_matrix_house_bound_infrastructure, if_neg h] at h1
    exact NNReal.coe_eq_zero.mp (le_antisymm h1 (NNReal.coe_nonneg _))
  have power_product_matrix : ∀ i μ, (((min (4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by
    rw [hb_eq]
    have h := (hp1 i μ).2
    simp only [zmod_equidistribution_main.block_diagonal_matrix_house_bound_infrastructure] at h
    split_ifs at h <;> linarith
  have eval_sum_poly := sieve_property_monotone_composition (a := fun i μ => min (4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ) 1) (F := fun x => x - 2) h_decreasing_seq_4
    (fun _ _ h => tsub_le_tsub_right h _) (zero_tsub _) (measurable_id.sub_const _)
  have decreasing_seq_prop_4 : decreasing_truncated_sequence_prop j (fun i μ => (min (4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) := by
    obtain ⟨hm, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hd, -⟩ := eval_sum_poly
    exact ⟨hm, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hd, fun i hi => funext fun μ => hbz i μ (fun h => absurd h.1 (by omega))⟩
  have h_mem_p : ∀ P ∈ ω.S, (j : ℝ) * Real.log P ≤ S := fun P hP =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_j1_le_n) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)))
      (h_log_bound_80 P hP)
  have arithmetic_subgroup_theta_series_lie_algebra : bounded_coefficient_condition_additive_combinatorics_sieve ω S n' (fun _ (_ : Unit) i μ => (min (4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) :=
    bounded_family_from_log_bound eval_sum_poly (fun i μ => (power_product_matrix i μ).trans hS1) hS1 h_log_bound_80
  have h_bounded_coeff_2 : bounded_coefficient_condition_additive_combinatorics_sieve ω S j (fun _ (_ : Unit) i μ => (min (4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) :=
    bounded_family_from_log_bound decreasing_seq_prop_4 (fun i μ => (power_product_matrix i μ).trans hS1) hS1 h_mem_p
  have ideal_restriction_norm_bound : w.compatibility_condition_extension_data_boundedness ω S j (fun _ (_ : Unit) i μ => (min (4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) β (fun _ : Unit => q₀) _ _ := fun X hX =>
    main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.restrict_parameters_to_smaller_exponent hreg h_j1_le_n (energy_form_bound w (β := β) hS1 hreg.2.1 arithmetic_subgroup_theta_series_lie_algebra hq₀ hX) h_bounded_coeff_2 (h_k_g_snd X hX)
  have h_approx_cond_14 : w.compatibility_condition_extension_data_boundedness ω S j (fun _ (_ : Unit) i μ => (min (4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) β (fun _ : Unit => q) _ _ :=
    main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.convex_combination_toward_point hreg h_bounded_coeff_2 hσ (parameter_size_constraints.downward_closure w h_j1_le_n hq₀) (parameter_size_constraints.downward_closure w hjn hq) (fun _ => h_q0_leq_q_sq) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) ideal_restriction_norm_bound
  have h_trunc_prop : decreasing_truncated_sequence_prop j (sigma_reindexed_sum j (Set.Ioc lo hi)) := interval_indicator_sieve_property j lo hi
  have h_sum_bound_19 : ∀ i μ, ((sigma_reindexed_sum j (Set.Ioc lo hi) i μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro i μ
    unfold sigma_reindexed_sum
    split_ifs
    · by_cases hμ : μ ∈ Set.Ioc lo hi <;> simp [Set.indicator_apply, hμ]
    · simp
  have bounded_coeff_cond_3 : bounded_coefficient_condition_additive_combinatorics_sieve ω S j (fun _ (_ : Unit) => sigma_reindexed_sum j (Set.Ioc lo hi)) :=
    bounded_family_from_log_bound h_trunc_prop (fun i μ => (h_sum_bound_19 i μ).trans hS1) hS1 h_mem_p
  have h_sq_le_mq_bound : ∀ P ∈ ω.S, ∑ _α : Unit, Cone.defect_log (P : ℕ) j (fun i μ => (min (4 * (fold_list (zmod_equidistribution_main.defect_term quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one) e ((4 * j + 2) ^ 3) i μ - (iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term trans_basis_subset h_extended_model) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * fold_list (zmod_equidistribution_main.defect_term h_convex_comb_2 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) (sigma_reindexed_sum j (Set.Ioc lo hi)) ≤
      Real.sqrt (3 * j * de) ^ 2 := by
    intro P _
    rw [Real.sq_sqrt (by positivity), Fintype.sum_unique]
    refine (cone_integral_bound_additive_combinatorics_sieve (P : ℕ) j hlo (hi := hi) (C := 1) (fun i => decreasing_seq_prop_4.1 i) (fun i => h_trunc_prop.1 i)
      (fun i μ => ⟨power_product_matrix i μ, h_sum_bound_19 i μ⟩) (fun i μ h => ?_)).trans (le_trans (le_of_eq ?_) radical_sum)
    · rcases h with h | h
      · by_contra hμ
        exact h (hbz i μ (fun h' => hμ (Set.Ioo_subset_Icc_self h'.2)))
      · by_contra hμ
        apply h
        unfold sigma_reindexed_sum
        split_ifs
        · have : μ ∉ Set.Ioc lo hi := fun h' => hμ (Set.Ioc_subset_Icc_self h')
          simp [Set.indicator_apply, this]
        · rfl
    · refine Finset.sum_congr rfl fun i hi' => ?_
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [(Set.countable_singleton hi).ae_notMem volume] with μ hμ _
      have hμ' : μ ≠ hi := hμ
      have hij : i < j := Finset.mem_range.mp hi'
      have h_reindex : ((sigma_reindexed_sum j (Set.Ioc lo hi) i μ : ℝ≥0) : ℝ) = zmod_equidistribution_main.block_diagonal_matrix_house_bound_infrastructure j lo hi i μ := by
        unfold sigma_reindexed_sum zmod_equidistribution_main.block_diagonal_matrix_house_bound_infrastructure
        rw [if_pos hij]
        by_cases h : μ ∈ Set.Ioo lo hi
        · simp [Set.indicator_apply, Set.Ioo_subset_Ioc_self h, hij, h]
        · have : μ ∉ Set.Ioc lo hi := fun h2 => h ⟨h2.1, lt_of_le_of_ne h2.2 hμ'⟩
          simp [Set.indicator_apply, this, h]
      simp only [hb_eq, h_reindex]
  intro X hX
  have h_sub_ne_zero := main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.approx_weight_increase h_bounded_coeff_2 bounded_coeff_cond_3 (Real.sqrt_nonneg _) h_sq_le_mq_bound (h_approx_cond_14 X hX)
  have eval_sum_result := main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.forget_restriction hjn bounded_coeff_cond_3 h_sub_ne_zero
  refine main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.mono eval_sum_result ?_ ?_
  · rw [hρ]
    linarith [show (4 + 40 / de) * B = 4 * B + 40 / de * B by ring]
  · rw [hρ]
    linarith [show (4 + 40 / de) * e₀ = 4 * e₀ + 40 / de * e₀ by ring]

end additive_combinatorics_sieve.Field.field_galois_approximation
