module

public import Proofs.filter_construction_orthogonality
public import Proofs.predicate_height_bounds
import Proofs.scaled_lattice_point
import Proofs.entropy_distance_bounds_4
import Proofs.step_projection_volume
import Proofs.entropy_step_convolution
import Proofs.coprime_matrix_submodule
import Proofs.projection_orth_decomp
import Proofs.sup_convolution_approximation
import Proofs.complete_metric_smul_module
import Proofs.normed_cone_structure
import Proofs.cone_construction_norm
import Proofs.energy_decomposition_bound_2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.height_scaling_covering_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

private theorem height_bound_via_sum {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    norm_from_origin (D.mk_step_function_data.support_pair p) ≤ ∑ v, norm_from_origin (D.z v) := by
  let D' : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k :=
    { g := D.g, det := D.det, reduced_matrix_construction := D.reduced_matrix_construction, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => probabilistic_independence_bounds.lattice_element_bounds_and_evaluations.zero_element_property }
  have h_matrix_eq : D'.total_rank_sum = 0 := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, D']
  have hm : top_val (A.M.Sub Unit) = 1 := probabilistic_independence_bounds.submodule_index_one A
  have h_val_ideal : norm_from_origin (D'.mk_step_function_data.support_pair p).is_rat_of ≤ 0 := by
    have h := euclidean_step_telescoping_bounds.le_R (D'.bound_at_infinity hp)
    rwa [h_matrix_eq, Nat.cast_zero] at h
  have h_sieve_weight_2 : (D'.mk_step_function_data.support_pair p).step_mean = 0 := by
    rw [D'.equals_sum hp]
    simp [D', step_function_structure_entropy_decomposition_determinant.F_map_mean_zero]
  have hsq := step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm (D'.mk_step_function_data.support_pair p)
  have h0 : norm_from_origin (D'.mk_step_function_data.support_pair p) = 0 := by
    have hc0 : norm_from_origin (D'.mk_step_function_data.support_pair p).is_rat_of = 0 := le_antisymm h_val_ideal (norm_nonneg_normed_cone_structure_3 _)
    rw [hc0, h_sieve_weight_2] at hsq
    have h2 : norm_from_origin (D'.mk_step_function_data.support_pair p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances D D' rfl p hp
  calc norm_from_origin (D.mk_step_function_data.support_pair p) ≤ dist (D.mk_step_function_data.support_pair p) (D'.mk_step_function_data.support_pair p) + norm_from_origin (D'.mk_step_function_data.support_pair p) := probabilistic_independence_bounds.iterated_step.norm_le_dist_add_norm _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, norm_from_origin (D.z v) := rfl

private theorem truncation_idempotent_on_truncated {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : step_function_threshold_probabilistic_independence_bounds u (R / t)) : (t • u).is_rat_trunc (R : ℝ≥0) = t • u := by
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply step_function_structure_entropy_decomposition_determinant.ext
  funext a
  rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ height_of_finite_family_nonneg, neg_mul, div_mul_cancel₀ _ height_of_finite_family_nonneg.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) height_of_finite_family_nonneg

private theorem distance_bound_under_scaling {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : step_function_threshold_probabilistic_independence_bounds u (R / t)) (hud : dist u x ≤ o) :
    dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have inverse_complexity_factor : dist ((t • x).is_rat_trunc (R : ℝ≥0)) (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • x)) ≤ 1 := by
    have h1 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (δ := 1) (θ := 0) one_pos ((t • x).is_rat_trunc (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • x).is_rat_trunc (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [truncation_idempotent_on_truncated ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle4 (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • x)) ((t • x).is_rat_trunc (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • x)) ((t • x).is_rat_trunc (R : ℝ≥0)), dist_comm (t • u) (t • x)]

private theorem bound_monotone_encoding_fiber_decomposition {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {u : w.A.M.F} {R R' : ℝ} (hu : step_function_threshold_probabilistic_independence_bounds u R) (h : R ≤ R') :
    step_function_threshold_probabilistic_independence_bounds u R' := by
  obtain ⟨h1, h2⟩ := hu
  refine ⟨top_unique ?_, fun a ha => h2 a (lt_of_le_of_lt h ha)⟩
  rw [← h1]
  exact u.anti (by linarith)

private theorem between_three_and_four (v : option_int_type) : (3 : ℝ) ≤ mk_renaming_perm v ∧ (mk_renaming_perm v : ℝ) ≤ 4 := by
  cases v <;> norm_num [mk_renaming_perm]

private theorem base_case_height_scaling_covering_bounds : good_point_condition_predicate_height_bounds (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
  refine ⟨by norm_num, fun v => ?_⟩
  fin_cases v <;> simp

private theorem bound_on_scaled_D {C₀ ϖ gaussian_sum matrix_valuation_subring M L sign_order_encard_bounds polynomial_automorphism_dynamics h_sum_d_bound polynomial_norm_bound_matrix_norm_nilpotence_and_rational_coeffi : ℝ} (hϖ : 1 ≤ ϖ) (hL : 0 ≤ L)
    (h_sqrt_nonneg_11 : 0 ≤ polynomial_norm_bound_matrix_norm_nilpotence_and_rational_coeffi) (hr_applied : sign_order_encard_bounds * Real.log (6 * sign_order_encard_bounds) = L * ϖ) (h_sum_eq_9 : h_sum_d_bound ≤ ϖ * gaussian_sum + 3 * ϖ * matrix_valuation_subring)
    (h_summable_norm : polynomial_norm_bound_matrix_norm_nilpotence_and_rational_coeffi ≤ 75 * ϖ ^ 2 * M ^ 2)
    (hDF : polynomial_automorphism_dynamics ≤ h_sum_d_bound + C₀ * 3 * Real.log (2 * 2) * polynomial_norm_bound_matrix_norm_nilpotence_and_rational_coeffi + C₀ * 3 * sign_order_encard_bounds * Real.log (2 * 3 * sign_order_encard_bounds)) :
    polynomial_automorphism_dynamics / (3 * ϖ) ≤ gaussian_sum / 3 + matrix_valuation_subring + |C₀| * 225 * (ϖ * M ^ 2) + |C₀| * L := by
  have h_varpi_ne_zero : 0 < ϖ := by linarith
  have valuation_compat_3 : 0 ≤ |C₀| := abs_nonneg C₀
  have h_log_four : Real.log (2 * 2) ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * 2 by norm_num)
    linarith
  have log_pow_four : 0 ≤ Real.log (2 * 2) := Real.log_nonneg (by norm_num)
  have analytic_approx : C₀ * 3 * Real.log (2 * 2) * polynomial_norm_bound_matrix_norm_nilpotence_and_rational_coeffi ≤ |C₀| * 3 * 3 * (75 * ϖ ^ 2 * M ^ 2) := by
    have h1 : C₀ * (3 * Real.log (2 * 2) * polynomial_norm_bound_matrix_norm_nilpotence_and_rational_coeffi) ≤ |C₀| * (3 * Real.log (2 * 2) * polynomial_norm_bound_matrix_norm_nilpotence_and_rational_coeffi) :=
      mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)
    have h2 : 3 * Real.log (2 * 2) * polynomial_norm_bound_matrix_norm_nilpotence_and_rational_coeffi ≤ 3 * 3 * (75 * ϖ ^ 2 * M ^ 2) := by
      have h3 : Real.log (2 * 2) * polynomial_norm_bound_matrix_norm_nilpotence_and_rational_coeffi ≤ 3 * (75 * ϖ ^ 2 * M ^ 2) :=
        mul_le_mul h_log_four h_summable_norm h_sqrt_nonneg_11 (by norm_num)
      linarith
    have h4 : |C₀| * (3 * Real.log (2 * 2) * polynomial_norm_bound_matrix_norm_nilpotence_and_rational_coeffi) ≤ |C₀| * (3 * 3 * (75 * ϖ ^ 2 * M ^ 2)) :=
      mul_le_mul_of_nonneg_left h2 valuation_compat_3
    linarith
  have log_six_eq : Real.log (2 * 3 * sign_order_encard_bounds) = Real.log (6 * sign_order_encard_bounds) := by norm_num
  have iterated_tower_bounds_2 : C₀ * 3 * sign_order_encard_bounds * Real.log (2 * 3 * sign_order_encard_bounds) ≤ |C₀| * 3 * (L * ϖ) := by
    rw [log_six_eq, mul_assoc, hr_applied]
    have : 0 ≤ 3 * (L * ϖ) := by positivity
    calc C₀ * 3 * (L * ϖ) = C₀ * (3 * (L * ϖ)) := by ring
      _ ≤ |C₀| * (3 * (L * ϖ)) := mul_le_mul_of_nonneg_right (le_abs_self C₀) this
      _ = |C₀| * 3 * (L * ϖ) := by ring
  rw [div_le_iff₀ (by positivity)]
  linarith

private theorem derived_inequality_chain {C₀ ϖ weight_param label_set δ gaussian_sum matrix_valuation_subring M L Dc : ℝ} (hϖ : 1 ≤ ϖ) (h_intro_var_24 : 0 ≤ label_set) (hδ : 0 ≤ δ)
    (hsC : 0 ≤ gaussian_sum) (c6_norm_bound : 0 ≤ matrix_valuation_subring) (hL : 0 ≤ L) (hM : 0 ≤ ϖ * M ^ 2)
    (hdc_2 : Dc ≤ gaussian_sum / 3 + matrix_valuation_subring + |C₀| * 225 * (ϖ * M ^ 2) + |C₀| * L) :
    3 * (weight_param + (4 * label_set + δ) + 5 / ϖ) + δ ≤ 3 * weight_param + (700 * |C₀| + 100) * (label_set + δ + 1 / ϖ) ∧
    3 * Dc + matrix_valuation_subring ≤ gaussian_sum + (700 * |C₀| + 100) * (ϖ * M ^ 2 + L + matrix_valuation_subring) ∧
    3 * ((4 * label_set + δ) + 10 / ϖ) + δ ≤ (700 * |C₀| + 100) * (label_set + δ + 1 / ϖ) ∧
    Dc ≤ (700 * |C₀| + 100) * (gaussian_sum + ϖ * M ^ 2 + L + matrix_valuation_subring) := by
  have valuation_compat_3 : 0 ≤ |C₀| := abs_nonneg C₀
  have hu : 0 ≤ 1 / ϖ := by positivity
  have h5 : 5 / ϖ = 5 * (1 / ϖ) := by ring
  have eval_sum_result : 10 / ϖ = 10 * (1 / ϖ) := by ring
  have hp1 : 0 ≤ |C₀| * (label_set + δ + 1 / ϖ) := by positivity
  have hp2 : 0 ≤ |C₀| * (ϖ * M ^ 2) := mul_nonneg valuation_compat_3 hM
  have hp3 : 0 ≤ |C₀| * L := mul_nonneg valuation_compat_3 hL
  have nonneg_eight_m0 : 0 ≤ |C₀| * matrix_valuation_subring := mul_nonneg valuation_compat_3 c6_norm_bound
  have p_ge_five : 0 ≤ |C₀| * gaussian_sum := mul_nonneg valuation_compat_3 hsC
  rw [h5, eval_sum_result]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem exists_uniform_constant_bound : ∃ C₀ : ℝ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (shifted_argument : Fin 3 → w.A.M.F) (sign_order_encard_bounds : ℕ)
    (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (shifted_argument v) sign_order_encard_bounds), (∀ v, w.A.finite_step_range_condition (shifted_argument v)) → 1 ≤ sign_order_encard_bounds →
    w.d.D ((matrix_word_data.mk_configured_data fin3_embedding_injective shifted_argument sign_order_encard_bounds hz).mk_step_function_data.support_pair (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))) ≤
      ∑ v, w.d.D (shifted_argument v) + C₀ * 3 * Real.log (2 * 2) * ∑ v, norm_from_origin (shifted_argument v) ^ 2 +
        C₀ * 3 * sign_order_encard_bounds * Real.log (2 * 3 * sign_order_encard_bounds) := by
  obtain ⟨C₀, hC₀⟩ := spectral_character_approximation.arithmetic_geometry_heights.pullback_submodule_and_distance_bounds.distance_bound_general_radius
  refine ⟨C₀, fun w shifted_argument sign_order_encard_bounds hz hfin h_remaining_23 => ?_⟩
  have h_cond : ∀ v : Fin 3, (matrix_word_data.mk_configured_data fin3_embedding_injective shifted_argument sign_order_encard_bounds hz).g v =
      matrix_map_int_to_ring ℚ (spectral_character_approximation.arithmetic_geometry_heights.foldr_update ((![0, 1, 2] : Fin 3 → ℤ) v)) := fun v => rfl
  have house_one_le_one_house_function_and_theta_polynomials : ∀ v : Fin 3, (spectral_character_approximation.arithmetic_geometry_heights.foldr_update ((![0, 1, 2] : Fin 3 → ℤ) v)).det = 1 := fun v => by
    simp [spectral_character_approximation.arithmetic_geometry_heights.foldr_update, Matrix.det_fin_two]
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ v : Fin 3, matrix_max_abs_entry (spectral_character_approximation.arithmetic_geometry_heights.foldr_update ((![0, 1, 2] : Fin 3 → ℤ) v)) ≤ 2 := by
    intro v
    unfold matrix_max_abs_entry
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    fin_cases v <;> fin_cases i <;> fin_cases l <;> simp [spectral_character_approximation.arithmetic_geometry_heights.foldr_update]
  let E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family w.A 3 := matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family.mk (matrix_word_data.mk_configured_data fin3_embedding_injective shifted_argument sign_order_encard_bounds hz)
    (fun v => spectral_character_approximation.arithmetic_geometry_heights.foldr_update ((![0, 1, 2] : Fin 3 → ℤ) v)) h_cond house_one_le_one_house_function_and_theta_polynomials hfin 2 homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have hsone := hC₀ w.A w.d 3 E ![0, 1, 2] 2 sign_order_encard_bounds (by norm_num) fin3_embedding_injective (by norm_num)
    (fun v => by fin_cases v <;> simp) (fun v => rfl) (fun v => rfl) h_remaining_23
  have hoff : (matrix_word_data.mk_configured_data fin3_embedding_injective shifted_argument sign_order_encard_bounds hz).twisted_all_steps_in_complement ((1 : ℚ), (0 : ℚ)) := by
    refine ⟨by simp, fun v => ?_⟩
    rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, h_cond]
    fin_cases v <;> simp [spectral_character_approximation.arithmetic_geometry_heights.foldr_update]
  have support_pair_eq : (matrix_word_data.mk_configured_data fin3_embedding_injective shifted_argument sign_order_encard_bounds hz).mk_step_function_data.support_pair (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)) = E.support_pair (1, 0) := by
    rw [show (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)) = ((1 : ℚ), (0 : ℚ)) by simp]
    exact matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid _ hoff
  rw [support_pair_eq]
  push_cast at hsone
  exact hsone

private theorem bound_on_smoothed_vector_field {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] (ϖ : ℝ≥0) (hϖ : 1 ≤ ϖ) (sign_order_encard_bounds : ℕ)
    (y : Fin 3 → approximation_data_field_sieve_construction w Γ) (X₀ : product_finite_type → Γ) (h_x_nonneg : uniform_random_variable X₀) {R o b : ℝ} (D : Fin 3 → ℝ)
    (hy : ∀ v, shift_invariance_bounds (y v) R (D v) o) (hR : R ≤ sign_order_encard_bounds / ϖ) (hb : ∀ v, norm_from_origin ((ϖ : ℝ≥0) • (y v).Y X₀) ≤ b) :
    norm_from_origin ((approximation_data_field_sieve_construction.smul 3 (matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ sign_order_encard_bounds y)).Y X₀) ≤ 3 * (2 * (ϖ * o) + 1 + b) / ϖ := by
  have deficiency_eq_one : (1 : ℝ) ≤ ϖ := by exact_mod_cast hϖ
  have h_varpi_ne_zero : (0 : ℝ) < ϖ := by linarith
  have v_positive : (0 : ℝ≥0) < ϖ := by exact_mod_cast h_varpi_ne_zero
  show norm_from_origin ((3 : ℝ≥0) • matrix_word_data.scaled_equidistributed_point fin3_embedding_injective (1, 0) ϖ sign_order_encard_bounds y X₀) ≤ _
  unfold matrix_word_data.scaled_equidistributed_point
  rw [norm_smul_nnreal, norm_smul_nnreal]
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have hp : (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)) ≠ 0 := by simp
  have h_val_ideal := step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm ((matrix_word_data.construct_approximating_family fin3_embedding_injective ϖ sign_order_encard_bounds y X₀).mk_step_function_data.support_pair (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)))
  have h_shifted_norm_bound_2 : norm_from_origin ((matrix_word_data.construct_approximating_family fin3_embedding_injective ϖ sign_order_encard_bounds y X₀).mk_step_function_data.support_pair (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))).is_rat_of ≤
      norm_from_origin ((matrix_word_data.construct_approximating_family fin3_embedding_injective ϖ sign_order_encard_bounds y X₀).mk_step_function_data.support_pair (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))) := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 ?_
    nlinarith [sq_nonneg ((matrix_word_data.construct_approximating_family fin3_embedding_injective ϖ sign_order_encard_bounds y X₀).mk_step_function_data.support_pair (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))).step_mean]
  have hG := height_bound_via_sum (matrix_word_data.construct_approximating_family fin3_embedding_injective ϖ sign_order_encard_bounds y X₀) hp
  have almost_every : ∀ v, norm_from_origin ((matrix_word_data.construct_approximating_family fin3_embedding_injective ϖ sign_order_encard_bounds y X₀).z v) ≤ 2 * (ϖ * o) + 1 + b := by
    intro v
    show norm_from_origin (matrix_step_filtration_foundations.trunc_id_of_bounded sign_order_encard_bounds ((ϖ : ℝ≥0) • (y v).Y X₀)) ≤ _
    obtain ⟨u, hu, hud⟩ := hy v X₀ h_x_nonneg
    have hd := distance_bound_under_scaling v_positive (bound_monotone_encoding_fiber_decomposition hu.range hR) hud
    have h1 := probabilistic_independence_bounds.iterated_step.norm_le_dist_add_norm (matrix_step_filtration_foundations.trunc_id_of_bounded sign_order_encard_bounds ((ϖ : ℝ≥0) • (y v).Y X₀)) ((ϖ : ℝ≥0) • (y v).Y X₀)
    linarith [hb v]
  rw [Fin.sum_univ_three] at hG
  have hsum := add_le_add (add_le_add (almost_every 0) (almost_every 1)) (almost_every 2)
  have key : norm_from_origin ((matrix_word_data.construct_approximating_family fin3_embedding_injective ϖ sign_order_encard_bounds y X₀).mk_step_function_data.support_pair (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))).is_rat_of ≤
      3 * (2 * (ϖ * o) + 1 + b) := by linarith
  simp only [Int.cast_one, Int.cast_zero] at key
  push_cast
  rw [le_div_iff₀ h_varpi_ne_zero]
  have e : (3 : ℝ) * ((3 * (ϖ : ℝ))⁻¹ *
      norm_from_origin ((matrix_word_data.construct_approximating_family fin3_embedding_injective ϖ sign_order_encard_bounds y X₀).mk_step_function_data.support_pair ((1 : ℚ), (0 : ℚ))).is_rat_of) * ϖ =
      norm_from_origin ((matrix_word_data.construct_approximating_family fin3_embedding_injective ϖ sign_order_encard_bounds y X₀).mk_step_function_data.support_pair ((1 : ℚ), (0 : ℚ))).is_rat_of := by
    field_simp
  rw [e]
  exact key

private theorem algebraic_inequality_bound_height_scaling_covering_bounds {C₀ ϖ ν label_set δ : ℝ} (hϖ : 1 ≤ ϖ) (hν : 0 ≤ ν) (h_intro_var_24 : 0 ≤ label_set)
    (hδ1 : δ ≤ 1) : 3 * (2 * (ϖ * (4 * label_set + δ)) + 1 + 4 * ϖ * ν) / ϖ ≤ (700 * |C₀| + 100) * (ν + label_set + 1) := by
  have h_varpi_ne_zero : 0 < ϖ := by linarith
  have valuation_compat_3 : 0 ≤ |C₀| := abs_nonneg C₀
  rw [div_le_iff₀ h_varpi_ne_zero]
  have h1 : 0 ≤ |C₀| * (ν + label_set + 1) * ϖ := by positivity
  have h2 : ϖ * δ ≤ ϖ := by nlinarith
  nlinarith [mul_nonneg h_varpi_ne_zero.le hν, mul_nonneg h_varpi_ne_zero.le h_intro_var_24]

theorem main_covering_existence_height_scaling_covering_bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {Γ : Type} [Fintype Γ] {S S₁ δ : ℝ}, parameter_constraints_predicate_height_bounds S S₁ δ →
    ∀ (ϖ : ℝ≥0), 1 ≤ ϖ → ∀ (sign_order_encard_bounds : ℕ) (z : option_int_type → approximation_data_field_sieve_construction w Γ) (h_structure : option_int_type → ℝ) {monic_poly_invertibility_envelope label_set ν : ℝ},
    0 ≤ monic_poly_invertibility_envelope → 0 ≤ label_set → 0 ≤ ν → (∀ i, 0 ≤ h_structure (example_values i)) →
    (∀ i, shift_invariance_bounds (z (example_values i)) monic_poly_invertibility_envelope (h_structure (example_values i)) label_set) → (∀ i, y_common_value (z (example_values i)) ≤ ν) →
    (ϖ : ℝ) * (4 * monic_poly_invertibility_envelope + 4 * label_set + 2) + 4 ≤ sign_order_encard_bounds → (sign_order_encard_bounds : ℝ) / ϖ + 4 * monic_poly_invertibility_envelope + 4 * label_set + 10 ≤ S₁ →
    C * (∑ i, (mk_renaming_perm (example_values i) : ℝ) * h_structure (example_values i) + ϖ * (ν + label_set + 1) ^ 2 + sign_order_encard_bounds * Real.log (6 * sign_order_encard_bounds) / ϖ +
      S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 9 →
    shift_invariance_bounds (scaled_combination_filter ϖ sign_order_encard_bounds z) (3 * (sign_order_encard_bounds / ϖ) + C * (label_set + δ + 1 / ϖ))
                            (∑ i, (mk_renaming_perm (example_values i) : ℝ) * h_structure (example_values i) +
                              C * (ϖ * (ν + label_set + 1) ^ 2 + sign_order_encard_bounds * Real.log (6 * sign_order_encard_bounds) / ϖ + S₁ ^ 6 * Real.log S))
                            (C * (label_set + δ + 1 / ϖ)) ∧
      y_common_value (scaled_combination_filter ϖ sign_order_encard_bounds z) ≤ C * (ν + label_set + 1) := by
  obtain ⟨C₀, hC₀⟩ := exists_uniform_constant_bound
  refine ⟨700 * |C₀| + 100, by linarith [abs_nonneg C₀], ?_⟩
  intro w Γ _ S S₁ δ hr ϖ hϖ sign_order_encard_bounds z h_structure monic_poly_invertibility_envelope label_set ν h_witness_12 h_intro_var_24 hν hDz hzr h_z_eq_neg_sum h_transform_set hS₁ hS
  have valuation_compat_3 : 0 ≤ |C₀| := abs_nonneg C₀
  have deficiency_eq_one : (1 : ℝ) ≤ ϖ := by exact_mod_cast hϖ
  have h_varpi_ne_zero : (0 : ℝ) < ϖ := by linarith
  have h_field_proj : (10 : ℝ) ^ 9 ≤ S₁ := hr.h_height_lower_bound_2
  have h_height_bound_6 : (100 : ℝ) ≤ S := hr.s_lower_bound_2
  have hδ1 : δ ≤ 1 := hr.delta_le_one_3
  have h_delta_nonneg_3 : 0 ≤ δ := le_trans (by positivity) hr.delta_lower_bound
  have h_sign_order_ge_four : (4 : ℝ) ≤ sign_order_encard_bounds := by nlinarith
  have h_log_le_7 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have c6_norm_bound : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) h_log_le_7
  have h_log_pow_eq : 0 ≤ Real.log (6 * sign_order_encard_bounds) := Real.log_nonneg (by linarith)
  have second_component_4 : 0 ≤ (sign_order_encard_bounds : ℝ) * Real.log (6 * sign_order_encard_bounds) / ϖ := by positivity
  have omega1_relation : 0 ≤ (ϖ : ℝ) * (ν + label_set + 1) ^ 2 := by positivity
  have h_aeval_eq_submodule := fun i : Fin 3 => between_three_and_four (example_values i)
  have sum_abs_nonneg : 0 ≤ ∑ i, (mk_renaming_perm (example_values i) : ℝ) * h_structure (example_values i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [(h_aeval_eq_submodule i).1]) (hDz i)
  have sigma_ne_zero : 0 ≤ ∑ i, (mk_renaming_perm (example_values i) : ℝ) * h_structure (example_values i) + ϖ * (ν + label_set + 1) ^ 2 +
      sign_order_encard_bounds * Real.log (6 * sign_order_encard_bounds) / ϖ + S₁ ^ 6 * Real.log S := by linarith
  have h_det_norm_lower_bound : ∑ i, (mk_renaming_perm (example_values i) : ℝ) * h_structure (example_values i) + ϖ * (ν + label_set + 1) ^ 2 + sign_order_encard_bounds * Real.log (6 * sign_order_encard_bounds) / ϖ +
      S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 :=
    le_trans (le_mul_of_one_le_left sigma_ne_zero (by linarith)) hS
  have h_le_s1 : monic_poly_invertibility_envelope ≤ S₁ := by
    have : 0 ≤ (sign_order_encard_bounds : ℝ) / ϖ := by positivity
    linarith
  have h_structure_bound : ∀ i, h_structure (example_values i) ≤ S / 10 ^ 9 := by
    intro i
    have h1 : h_structure (example_values i) ≤ (mk_renaming_perm (example_values i) : ℝ) * h_structure (example_values i) :=
      le_mul_of_one_le_left (hDz i) (by linarith [(h_aeval_eq_submodule i).1])
    have h2 : (mk_renaming_perm (example_values i) : ℝ) * h_structure (example_values i) ≤ ∑ j, (mk_renaming_perm (example_values j) : ℝ) * h_structure (example_values j) :=
      Finset.single_le_sum (f := fun j => (mk_renaming_perm (example_values j) : ℝ) * h_structure (example_values j))
        (fun j _ => mul_nonneg (by linarith [(h_aeval_eq_submodule j).1]) (hDz j)) (Finset.mem_univ i)
    linarith
  let y : Fin 3 → approximation_data_field_sieve_construction w Γ := fun i => approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (z (example_values i))
  have hyR : ∀ i, shift_invariance_bounds (y i) (4 * monic_poly_invertibility_envelope + δ) ((mk_renaming_perm (example_values i) : ℝ) * h_structure (example_values i) + S₁ ^ 6 * Real.log S)
      (4 * label_set + δ) := by
    intro i
    have h := matrix_word_data.predicate_smul_bound hr (mk_renaming_perm (example_values i)) (by linarith [(h_aeval_eq_submodule i).2]) h_le_s1 (h_structure_bound i) (hzr i)
    have hR' : (mk_renaming_perm (example_values i) : ℝ) * monic_poly_invertibility_envelope ≤ 4 * monic_poly_invertibility_envelope := mul_le_mul_of_nonneg_right (h_aeval_eq_submodule i).2 h_witness_12
    have ho' : (mk_renaming_perm (example_values i) : ℝ) * label_set ≤ 4 * label_set := mul_le_mul_of_nonneg_right (h_aeval_eq_submodule i).2 h_intro_var_24
    exact matrix_word_data.predicate_monotone_upper_predicate_height_bounds h (by linarith) le_rfl (by linarith)
  have h_mul_le_24 : (ϖ : ℝ) * δ ≤ ϖ * 1 := mul_le_mul_of_nonneg_left hδ1 h_varpi_ne_zero.le
  have c_in_r : (ϖ : ℝ) * ((4 * monic_poly_invertibility_envelope + δ) + (4 * label_set + δ)) + 4 ≤ sign_order_encard_bounds := by linarith
  have r_ge_four : 4 * monic_poly_invertibility_envelope + δ ≤ sign_order_encard_bounds / ϖ := by
    rw [le_div_iff₀ h_varpi_ne_zero]
    have : (4 * monic_poly_invertibility_envelope + δ) * ϖ ≤ (4 * monic_poly_invertibility_envelope + 4 * label_set + 2) * ϖ :=
      mul_le_mul_of_nonneg_right (by linarith) h_varpi_ne_zero.le
    linarith
  rcases em (∃ X₀ : product_finite_type → Γ, uniform_random_variable X₀) with ⟨X₀, h_x_nonneg⟩ | hno
  swap
  · refine ⟨fun X hX => absurd ⟨X, hX⟩ hno, ?_⟩
    have h0 : y_common_value (scaled_combination_filter ϖ sign_order_encard_bounds z) = 0 := by simp [matrix_word_data.y_common_value, hno]
    rw [h0]
    positivity
  obtain ⟨shifted_argument, hz, hfin, h_bound_43, hdist, h_separation_2⟩ := scaled_lattice_point.scaled_lattice_point_existence (k := 3) (by norm_num) fin3_embedding_injective hϖ
    (R₀ := sign_order_encard_bounds) (z := y) (fun i => (mk_renaming_perm (example_values i) : ℝ) * h_structure (example_values i) + S₁ ^ 6 * Real.log S) hyR c_in_r X₀ h_x_nonneg
  have hc := h_separation_2 (1, 0) base_case_height_scaling_covering_bounds
  simp only [Nat.cast_ofNat] at hc
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ v, norm_from_origin ((ϖ : ℝ≥0) • (y v).Y X₀) ≤ 4 * ϖ * ν := by
    intro v
    have h2 : norm_from_origin ((ϖ : ℝ≥0) • (y v).Y X₀) = ϖ * (mk_renaming_perm (example_values v) * norm_from_origin ((z (example_values v)).Y X₀)) := by
      show norm_from_origin (ϖ • (mk_renaming_perm (example_values v) • (z (example_values v)).Y X₀)) = _
      rw [norm_smul_nnreal, norm_smul_nnreal]
    have h3 : norm_from_origin ((z (example_values v)).Y X₀) ≤ ν := by rw [← matrix_word_data.y_common_value_witness _ X₀ h_x_nonneg]; exact h_z_eq_neg_sum v
    have h5 : (mk_renaming_perm (example_values v) : ℝ) * norm_from_origin ((z (example_values v)).Y X₀) ≤ 4 * ν :=
      calc (mk_renaming_perm (example_values v) : ℝ) * norm_from_origin ((z (example_values v)).Y X₀) ≤ 4 * norm_from_origin ((z (example_values v)).Y X₀) :=
            mul_le_mul_of_nonneg_right (h_aeval_eq_submodule v).2 (norm_nonneg_normed_cone_structure_3 _)
        _ ≤ 4 * ν := by linarith
    rw [h2]
    calc (ϖ : ℝ) * (mk_renaming_perm (example_values v) * norm_from_origin ((z (example_values v)).Y X₀)) ≤ ϖ * (4 * ν) :=
          mul_le_mul_of_nonneg_left h5 h_varpi_ne_zero.le
      _ = 4 * ϖ * ν := by ring
  have h_nonneg_product_19 : 0 ≤ (ϖ : ℝ) * ν := mul_nonneg h_varpi_ne_zero.le hν
  have h_delta_bound_2 : 0 ≤ (ϖ : ℝ) * label_set := mul_nonneg h_varpi_ne_zero.le h_intro_var_24
  have h_shifted_norm_bound : ∀ v, norm_from_origin (shifted_argument v) ≤ 5 * ϖ * (ν + label_set + 1) := by
    intro v
    have h1 := probabilistic_independence_bounds.iterated_step.norm_le_dist_add_norm (shifted_argument v) ((ϖ : ℝ≥0) • (y v).Y X₀)
    have h4 := hdist v
    have reduction_coordinate_height_dichotomy := aeval_homogeneous_scaling_span_integrality_transcendence v
    linarith
  have h_remaining_23 : 1 ≤ sign_order_encard_bounds := by exact_mod_cast (show (1 : ℝ) ≤ sign_order_encard_bounds by linarith)
  have hF := hC₀ w shifted_argument sign_order_encard_bounds hz hfin h_remaining_23
  have h_sum_eq_9 : ∑ v, w.d.D (shifted_argument v) ≤ ϖ * ∑ i, (mk_renaming_perm (example_values i) : ℝ) * h_structure (example_values i) +
      3 * ϖ * (S₁ ^ 6 * Real.log S) := by
    calc ∑ v, w.d.D (shifted_argument v) ≤ ∑ v, (ϖ : ℝ) * ((mk_renaming_perm (example_values v) : ℝ) * h_structure (example_values v) + S₁ ^ 6 * Real.log S) :=
          Finset.sum_le_sum fun v _ => h_bound_43 v
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          simp
          ring
  have h_summable_norm : ∑ v, norm_from_origin (shifted_argument v) ^ 2 ≤ 75 * ϖ ^ 2 * (ν + label_set + 1) ^ 2 := by
    calc ∑ v, norm_from_origin (shifted_argument v) ^ 2 ≤ ∑ _v : Fin 3, (5 * ϖ * (ν + label_set + 1)) ^ 2 :=
          Finset.sum_le_sum fun v _ => pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) (h_shifted_norm_bound v) 2
      _ = _ := by simp; ring
  have sum_sq_nonneg : 0 ≤ ∑ v, norm_from_origin (shifted_argument v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hr_applied : (sign_order_encard_bounds : ℝ) * Real.log (6 * sign_order_encard_bounds) = (sign_order_encard_bounds * Real.log (6 * sign_order_encard_bounds) / ϖ) * ϖ := by
    field_simp
  have h_algebraic_inequality := bound_on_scaled_D deficiency_eq_one second_component_4 sum_sq_nonneg hr_applied h_sum_eq_9 h_summable_norm hF
  obtain ⟨hA1, hA2, coeff_map_2, homogeneous_ideal_mem⟩ := derived_inequality_chain (weight_param := sign_order_encard_bounds / ϖ) deficiency_eq_one h_intro_var_24 h_delta_nonneg_3 sum_abs_nonneg c6_norm_bound second_component_4 omega1_relation h_algebraic_inequality
  have h5 : 5 / (ϖ : ℝ) ≤ 5 := by
    rw [div_le_iff₀ h_varpi_ne_zero]
    linarith
  have hcR : (sign_order_encard_bounds : ℝ) / ϖ + (4 * label_set + δ) + 5 / ϖ ≤ S₁ := by linarith
  have h3 := matrix_word_data.predicate_smul_bound hr 3 (by norm_num; linarith) hcR (by linarith) hc
  refine ⟨matrix_word_data.predicate_monotone_upper_predicate_height_bounds h3 hA1 hA2 coeff_map_2, ?_⟩
  rw [matrix_word_data.y_common_value_witness _ X₀ h_x_nonneg]
  exact le_trans (bound_on_smoothed_vector_field ϖ hϖ sign_order_encard_bounds y X₀ h_x_nonneg _ hyR r_ge_four aeval_homogeneous_scaling_span_integrality_transcendence) (algebraic_inequality_bound_height_scaling_covering_bounds deficiency_eq_one hν h_intro_var_24 hδ1)

end spectral_character_approximation.sieve_construction_estimates.height_scaling_covering_bounds
