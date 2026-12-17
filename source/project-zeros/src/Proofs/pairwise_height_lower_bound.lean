module

public import Proofs.approximation_map_existence_3
public import Proofs.reduction_norm_bound
public import Proofs.weight_sum_upper_bound
public import Proofs.algebraic_point_distance
public import Proofs.distance_triangle_norm_bounds
public import Proofs.coefficient_exponent_distance
public import Proofs.rational_approx_covering
public import Proofs.modular_lift_bound
public import Proofs.fractional_bound_lt_one

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.height_and_inner_product_lower_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.sieve_data_structure_spectral_character_approximation

theorem analytic_inequality_small {T G e Λ d c : ℝ} (hT : 100 ≤ T) (h_ideal_gen_prop : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T)
    (hΛ : (G / e) ^ 20 ≤ Λ) (hc0 : 0 ≤ c) (hc : c ≤ T) (moller_character_formula : 0 ≤ d) (hd : d ≤ T) :
    1 / 5 + d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) / (e ^ 2 / (8 * (G + 2)) * Λ) < 1 := by
  have valuation_subring_integral : 0 < T := by linarith
  have hG : 100 ≤ G := by linarith
  have h_min_spec : 0 < G := by linarith
  have one_lt_e : e ≤ 1 := le_trans he1 (by rw [div_le_one valuation_subring_integral]; linarith)
  have hS : G + 2 ≤ 2 * G := by linarith
  have d_hyp : d ≤ G := hd.trans h_ideal_gen_prop
  have power_series_homogenized_eval : c ≤ G := hc.trans h_ideal_gen_prop
  have h_root_intro : d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) ≤ 10 * G ^ 4 / e := by
    have hA : 0 ≤ 2 * (G + 2) / e := div_nonneg (by linarith) he.le
    have hB : 2 * (G + 2) / e ≤ 4 * G / e := div_le_div_of_nonneg_right (by linarith) he.le
    have hC : c * (G + 2) ≤ G * (2 * G) := mul_le_mul power_series_homogenized_eval hS (by linarith) h_min_spec.le
    have hD : c * (G + 2) * (2 * (G + 2) / e) ≤ G * (2 * G) * (4 * G / e) :=
      mul_le_mul hC hB hA (mul_nonneg h_min_spec.le (by linarith))
    have hE : 0 ≤ G + G + c * (G + 2) * (2 * (G + 2) / e) :=
      add_nonneg (by linarith) (mul_nonneg (mul_nonneg hc0 (by linarith)) hA)
    have h2 : 2 * G ^ 2 ≤ 2 * G ^ 4 / e := by
      rw [le_div_iff₀ he]
      have h1 : G ^ 2 * e ≤ G ^ 2 * 1 := mul_le_mul_of_nonneg_left one_lt_e (sq_nonneg G)
      have h3 : G ^ 2 ≤ G ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    calc d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) ≤ G * (G + G + G * (2 * G) * (4 * G / e)) :=
          mul_le_mul d_hyp (by linarith) hE h_min_spec.le
      _ = 2 * G ^ 2 + 8 * (G ^ 4 / e) := by ring
      _ ≤ 2 * G ^ 4 / e + 8 * (G ^ 4 / e) := by linarith
      _ = 10 * G ^ 4 / e := by ring
  have house_pow_le_pow_house : e ^ 2 / (16 * G) * (G / e) ^ 20 = G ^ 19 / (16 * e ^ 18) := by
    have he0 : e ≠ 0 := he.ne'
    have h_quat_linear : G ≠ 0 := h_min_spec.ne'
    field_simp
  have hK1 : e ^ 2 / (16 * G) ≤ e ^ 2 / (8 * (G + 2)) :=
    div_le_div_of_nonneg_left (sq_nonneg e) (by linarith) (by linarith)
  have h_aeval_nonzero_2 : G ^ 19 / (16 * e ^ 18) ≤ e ^ 2 / (8 * (G + 2)) * Λ := by
    calc G ^ 19 / (16 * e ^ 18) = e ^ 2 / (16 * G) * (G / e) ^ 20 := house_pow_le_pow_house.symm
      _ ≤ e ^ 2 / (8 * (G + 2)) * (G / e) ^ 20 := mul_le_mul_of_nonneg_right hK1 (by positivity)
      _ ≤ e ^ 2 / (8 * (G + 2)) * Λ := mul_le_mul_of_nonneg_left hΛ (div_nonneg (sq_nonneg e) (by linarith))
  have key : 2 * (10 * G ^ 4 / e) ≤ G ^ 19 / (16 * e ^ 18) := by
    have hq : 2 * (10 * G ^ 4 / e) = 20 * G ^ 4 / e := by ring
    rw [hq, div_le_div_iff₀ he (mul_pos (by norm_num) (pow_pos he 18))]
    have h1 : e ^ 17 ≤ 1 := pow_le_one₀ he.le one_lt_e
    have h2 : (320 : ℝ) ≤ G ^ 15 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 15)
    have h3 : 320 * e ^ 17 ≤ G ^ 15 := by nlinarith [pow_nonneg he.le 17]
    calc 20 * G ^ 4 * (16 * e ^ 18) = (320 * e ^ 17) * (G ^ 4 * e) := by ring
      _ ≤ G ^ 15 * (G ^ 4 * e) := mul_le_mul_of_nonneg_right h3 (mul_nonneg (pow_nonneg h_min_spec.le 4) he.le)
      _ = G ^ 19 * e := by ring
  have discriminant_pos : 0 < e ^ 2 / (8 * (G + 2)) * Λ :=
    lt_of_lt_of_le (div_pos (pow_pos h_min_spec 19) (mul_pos (by norm_num) (pow_pos he 18))) h_aeval_nonzero_2
  have fraction_surj : d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) / (e ^ 2 / (8 * (G + 2)) * Λ) ≤ 1 / 2 := by
    rw [div_le_iff₀ discriminant_pos]
    linarith
  linarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c : ℕ} {B : ℝ}
  (R : sieve_data_structure_spectral_character_approximation w sc c B)

theorem pairwise_height_lower_bound {m m' q q' : ℕ} [NeZero q] [NeZero q'] {a a' : bounded_measurable_function L} (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a)
    (ha' : chain_and_tails_property w sc c B m' a') (hq : is_admissible_packing w sc m q) (hq' : is_admissible_packing w sc m' q') {X : product_finite_type → vec_mod_q w.D q}
    {X' : product_finite_type → vec_mod_q w.D q'} (hX : uniform_random_variable X) (hX' : uniform_random_variable X') :
    -(sc.e * sc.T ^ 2) ≤ inner_product_form (R.sieve_map_definition a q X) (R.sieve_map_definition a' q' X') := by
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have he := sc.chain_edge_lengths_positive
  have he1 := sc.linear_log_cubic_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_sc_le : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ valuation_subring_integral (by norm_num)]; linarith)
  obtain ⟨h_case, hIn, -⟩ := approximation_map_existence.std_consequences ha
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.card_D_le_bound h_case
  have hxa := R.approx X ha hq hX
  have h_x_eq_const := R.approx X' ha' hq' hX'
  have hM := triangle_inequality_distance_bounds.omega_dist_bound_for_R_objects R hc ha ha' hq hq' hX hX'
  have h_log_cubed_eq_2 := analytic_inequality_small hT h_ideal_gen_prop he he1 sc.scale_bound (by linarith [w.card_D_pos.le, w.card_D_le_bound]) h_case
    (by positivity) hd
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 2)) := div_pos (pow_pos he 2) (by linarith)
  have key := w.pairing_lower_bound_via_distance hxa h_x_eq_const he hS1 hS1 hK0 sc.ω hIn hM h_log_cubed_eq_2
  have z_sub_x_ne_zero : √(8 * (sc.G + 2) * (sc.e ^ 2 / (8 * (sc.G + 2)))) = sc.e := by
    have valuation_subring_integrality_6 : 8 * (sc.G + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 2) * (sc.e ^ 2 / (8 * (sc.G + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ valuation_subring_integrality_6]]
    exact Real.sqrt_sq he.le
  rw [z_sub_x_ne_zero] at key
  have hx0 : 0 ≤ norm_from_origin (R.sieve_map_definition a q X) := norm_nonneg_normed_cone_structure_3 _
  have h_nonempty_3 : 0 ≤ norm_from_origin (R.sieve_map_definition a' q' X') := norm_nonneg_normed_cone_structure_3 _
  have h_prod_ne_zero : norm_from_origin (R.sieve_map_definition a q X) ≤ sc.T := reduction_norm_bound_2.reduction_bound_le_T R hc ha hq hX
  have h_torsion_transfer : norm_from_origin (R.sieve_map_definition a' q' X') ≤ sc.T := reduction_norm_bound_2.reduction_bound_le_T R hc ha' hq' hX'
  have hu0 : 0 ≤ sc.e / sc.T ^ 2 := div_nonneg he.le (sq_nonneg _)
  have hu : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  set r := √((norm_from_origin (R.sieve_map_definition a q X) + sc.e) ^ 2 + (norm_from_origin (R.sieve_map_definition a' q' X') + sc.e) ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have norm_inv_two_real_le_one : r ^ 2 = (norm_from_origin (R.sieve_map_definition a q X) + sc.e) ^ 2 + (norm_from_origin (R.sieve_map_definition a' q' X') + sc.e) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have two_r_t_eq_rho : r ≤ 2 * sc.T := by
    rw [hr, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : (norm_from_origin (R.sieve_map_definition a q X) + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : (norm_from_origin (R.sieve_map_definition a' q' X') + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  have hD : (2 * sc.e + r + 2 * (sc.e / sc.T ^ 2 + sc.e / sc.T ^ 2 + 4 * sc.e) + sc.e) ^ 2 ≤
      (r + 15 * sc.e) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have exp_nilpotent_intertiner : (r + 15 * sc.e) ^ 2 = r ^ 2 + 30 * (r * sc.e) + 225 * (sc.e * sc.e) := by ring
  have discriminant_eq : r ^ 2 = norm_from_origin (R.sieve_map_definition a q X) ^ 2 + 2 * (norm_from_origin (R.sieve_map_definition a q X) * sc.e) + norm_from_origin (R.sieve_map_definition a' q' X') ^ 2 +
      2 * (norm_from_origin (R.sieve_map_definition a' q' X') * sc.e) + 2 * (sc.e * sc.e) := by rw [norm_inv_two_real_le_one]; ring
  have h1 : norm_from_origin (R.sieve_map_definition a q X) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right h_prod_ne_zero he.le
  have h_coeff_eq_5 : norm_from_origin (R.sieve_map_definition a' q' X') * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right h_torsion_transfer he.le
  have h2 : r * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right two_r_t_eq_rho he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_sc_le he.le
  have h4 : 100 * (sc.T * sc.e) ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 100 * sc.T ≤ sc.T ^ 2 by nlinarith) he.le
    linarith
  have h5 : sc.e ≤ sc.T * sc.e := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ sc.T by linarith) he.le
    linarith
  linarith only [key, hD, exp_nilpotent_intertiner, discriminant_eq, h1, h_coeff_eq_5, h2, h3, h4, h5, he]

theorem lower_bound_y_x_z {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a) (hq : is_admissible_packing w sc m q)
    {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) {Δ : Type} [Fintype Δ] {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    (hH : H Z ≤ sc.T ^ 2) :
    -(sc.e * sc.T ^ 2) ≤ inner_product_form (R.sieve_map_definition a q X) (kernel_quotient_path_construction w.W Z) := by
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have he := sc.chain_edge_lengths_positive
  have he1 := sc.linear_log_cubic_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_sc_le : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ valuation_subring_integral (by norm_num)]; linarith)
  have one_lt_e : sc.e ≤ 1 := by linarith
  obtain ⟨h_case, hIn, -⟩ := approximation_map_existence.std_consequences ha
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.card_D_le_bound h_case
  have hxa := R.approx X ha hq hX
  have hFa := additive_combinatorics_sieve.Field.field_galois_approximation.local_field_predicate_bound w one_point_weighted_sum_probabilistic_independence_bounds analytic_approx he one_lt_e hH
  have hM := algebraic_point_distance_bound.distance_bound_under_section R hc ha hq hX one_point_weighted_sum_probabilistic_independence_bounds
  have h_r_ne_zero : 0 ≤ 10 * sc.T ^ 2 / sc.e := by positivity
  have h_log_cubed_eq_2 := additive_combinatorics_sieve.Field.field_galois_approximation.fractional_and_quadratic_lower_bounds.fractional_bound_lt_one (S := sc.G + 10 * sc.T ^ 2 / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) hT h_ideal_gen_prop he he1 sc.scale_bound h_r_ne_zero le_rfl
    valuation_subring_integral.le le_rfl (by linarith [w.card_D_pos.le, w.card_D_le_bound]) h_case (by positivity) hd rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T ^ 2 / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) := div_pos (pow_pos he 2) (by linarith)
  have key := w.pairing_lower_bound_via_distance hxa hFa he hS1 hS2 hK0 sc.ω hIn hM h_log_cubed_eq_2
  have z_sub_x_ne_zero : √(8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)))) =
      sc.e := by
    have valuation_subring_integrality_6 : 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) =
      sc.e ^ 2 by rw [← mul_div_assoc, mul_div_cancel_left₀ _ valuation_subring_integrality_6]]
    exact Real.sqrt_sq he.le
  have zmod_two_2 : norm_from_origin (kernel_quotient_path_construction w.W Z) ^ 2 = H Z := norm_sq_W_eq_H one_point_weighted_sum_probabilistic_independence_bounds
  rw [z_sub_x_ne_zero, zmod_two_2] at key
  have h_alg_indep_apply : 0 ≤ H Z := by rw [← zmod_two_2]; positivity
  have hx0 : 0 ≤ norm_from_origin (R.sieve_map_definition a q X) := norm_nonneg_normed_cone_structure_3 _
  have h_prod_ne_zero : norm_from_origin (R.sieve_map_definition a q X) ≤ sc.T := reduction_norm_bound_2.reduction_bound_le_T R hc ha hq hX
  have hu0 : 0 ≤ sc.e / sc.T ^ 2 := div_nonneg he.le (sq_nonneg _)
  have hu : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  set r := √((norm_from_origin (R.sieve_map_definition a q X) + sc.e) ^ 2 + H Z) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have norm_inv_two_real_le_one : r ^ 2 = (norm_from_origin (R.sieve_map_definition a q X) + sc.e) ^ 2 + H Z := Real.sq_sqrt (by positivity)
  have two_r_t_eq_rho : r ≤ 2 * sc.T := by
    rw [hr, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : (norm_from_origin (R.sieve_map_definition a q X) + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  have hD : (sc.e + r + 2 * (sc.e / sc.T ^ 2 + sc.e + 4 * sc.e) + sc.e) ^ 2 ≤ (r + 14 * sc.e) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have exp_nilpotent_intertiner : (r + 14 * sc.e) ^ 2 = r ^ 2 + 28 * (r * sc.e) + 196 * (sc.e * sc.e) := by ring
  have discriminant_eq : r ^ 2 = norm_from_origin (R.sieve_map_definition a q X) ^ 2 + 2 * (norm_from_origin (R.sieve_map_definition a q X) * sc.e) + sc.e * sc.e + H Z := by
    rw [norm_inv_two_real_le_one]; ring
  have h1 : norm_from_origin (R.sieve_map_definition a q X) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right h_prod_ne_zero he.le
  have h2 : r * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right two_r_t_eq_rho he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_sc_le he.le
  have h4 : 100 * (sc.T * sc.e) ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 100 * sc.T ≤ sc.T ^ 2 by nlinarith) he.le
    linarith
  have h5 : sc.e ≤ sc.T * sc.e := by
    have := mul_le_mul_of_nonneg_right analytic_approx he.le
    linarith
  linarith only [key, hD, exp_nilpotent_intertiner, discriminant_eq, h1, h2, h3, h4, h5, he]

theorem lower_bound_y_x_b {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a) (hq : is_admissible_packing w sc m q)
    {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) (matrix_block_diagonal_support : partition_block) (hB : norm_from_origin (matrix_block_diagonal_support.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -automorphism_family_weight m a - sc.e * sc.T ^ 2 ≤ inner_product_form (R.sieve_map_definition a q X) (matrix_block_diagonal_support.tag_negate w.W) := by
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have he := sc.chain_edge_lengths_positive
  have he1 := sc.linear_log_cubic_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_sc_le : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ valuation_subring_integral (by norm_num)]; linarith)
  have one_lt_e : sc.e ≤ 1 := by linarith
  obtain ⟨h_case, hIn, -⟩ := approximation_map_existence.std_consequences ha
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.card_D_le_bound h_case
  have hnn : norm_from_origin (matrix_block_diagonal_support.tag_negate w.W) = norm_from_origin (matrix_block_diagonal_support.top w.W) := (antipodal_properties (partition_block.top_relation (W := w.W) matrix_block_diagonal_support)).1
  have valuation_bound_submodule_2 : 0 ≤ norm_from_origin (matrix_block_diagonal_support.tag_negate w.W) := norm_nonneg_normed_cone_structure_3 _
  have hN : norm_from_origin (matrix_block_diagonal_support.tag_negate w.W) ≤ sc.T := by
    rw [hnn]
    have h0 := norm_nonneg_normed_cone_structure_3 (matrix_block_diagonal_support.top w.W)
    nlinarith
  have hxa := R.approx X ha hq hX
  have hFa := additive_combinatorics_sieve.Field.field_galois_approximation.bracket_predicate_bound w matrix_block_diagonal_support analytic_approx he one_lt_e hN
  have hM := coefficient_exponent_and_energy_distance.distance_bound_via_energy R hc ha hq hX matrix_block_diagonal_support
  have h_r_ne_zero : 0 ≤ 10 * sc.T ^ 2 / sc.e := by positivity
  have h_log_cubed_eq_2 := additive_combinatorics_sieve.Field.field_galois_approximation.fractional_and_quadratic_lower_bounds.fractional_bound_lt_one (S := sc.G + 10 * sc.T ^ 2 / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) hT h_ideal_gen_prop he he1 sc.scale_bound h_r_ne_zero le_rfl
    valuation_subring_integral.le le_rfl (by linarith [w.card_D_pos.le, w.card_D_le_bound]) h_case (by positivity) hd rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T ^ 2 / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) := div_pos (pow_pos he 2) (by linarith)
  have key := w.pairing_lower_bound_via_distance hxa hFa he hS1 hS2 hK0 sc.ω hIn hM h_log_cubed_eq_2
  have z_sub_x_ne_zero : √(8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)))) =
      sc.e := by
    have valuation_subring_integrality_6 : 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) =
      sc.e ^ 2 by rw [← mul_div_assoc, mul_div_cancel_left₀ _ valuation_subring_integrality_6]]
    exact Real.sqrt_sq he.le
  rw [z_sub_x_ne_zero] at key
  have omega1_relation : 0 ≤ automorphism_family_weight m a := by
    unfold automorphism_family_weight single_weight_integral_sum
    refine Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun k _ =>
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  have nonempty_set : sc.ω.S.Nonempty := by
    obtain ⟨P, hP, -⟩ := prime_weight_structure.weight_exception_sum_bound.exists sc.ω hM (by norm_num)
    exact ⟨P, hP⟩
  have place_log_norm_bound : automorphism_family_weight m a ≤ sc.T ^ 2 / 4 := weight_sum_upper_bound.weight_sum_bound_weight_sum_upper_bound ha nonempty_set
  have hx0 : 0 ≤ norm_from_origin (R.sieve_map_definition a q X) := norm_nonneg_normed_cone_structure_3 _
  have h_prod_ne_zero : norm_from_origin (R.sieve_map_definition a q X) ≤ sc.T := reduction_norm_bound_2.reduction_bound_le_T R hc ha hq hX
  have hu0 : 0 ≤ sc.e / sc.T ^ 2 := div_nonneg he.le (sq_nonneg _)
  have hu : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  set s := √((norm_from_origin (R.sieve_map_definition a q X) + sc.e) ^ 2 + norm_from_origin (matrix_block_diagonal_support.tag_negate w.W) ^ 2 + 2 * automorphism_family_weight m a) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have pfaffian_as_determinant_of_submatrix : s ^ 2 = (norm_from_origin (R.sieve_map_definition a q X) + sc.e) ^ 2 + norm_from_origin (matrix_block_diagonal_support.tag_negate w.W) ^ 2 + 2 * automorphism_family_weight m a :=
    Real.sq_sqrt (by positivity)
  have h_mul_le_26 : s ≤ 2 * sc.T := by
    rw [hs, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : (norm_from_origin (R.sieve_map_definition a q X) + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : norm_from_origin (matrix_block_diagonal_support.tag_negate w.W) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ valuation_bound_submodule_2 hN 2
    nlinarith
  have hD : (sc.e + s + 2 * (sc.e / sc.T ^ 2 + sc.e + 4 * sc.e) + sc.e) ^ 2 ≤ (s + 14 * sc.e) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have exp_nilpotent_intertiner : (s + 14 * sc.e) ^ 2 = s ^ 2 + 28 * (s * sc.e) + 196 * (sc.e * sc.e) := by ring
  have h_respects_complexes : s ^ 2 = norm_from_origin (R.sieve_map_definition a q X) ^ 2 + 2 * (norm_from_origin (R.sieve_map_definition a q X) * sc.e) + sc.e * sc.e +
      norm_from_origin (matrix_block_diagonal_support.tag_negate w.W) ^ 2 + 2 * automorphism_family_weight m a := by rw [pfaffian_as_determinant_of_submatrix]; ring
  have h1 : norm_from_origin (R.sieve_map_definition a q X) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right h_prod_ne_zero he.le
  have h2 : s * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right h_mul_le_26 he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_sc_le he.le
  have h4 : 100 * (sc.T * sc.e) ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 100 * sc.T ≤ sc.T ^ 2 by nlinarith) he.le
    linarith
  have h5 : sc.e ≤ sc.T * sc.e := by
    have := mul_le_mul_of_nonneg_right analytic_approx he.le
    linarith
  linarith only [key, hD, exp_nilpotent_intertiner, h_respects_complexes, h1, h2, h3, h4, h5, he]

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.height_and_inner_product_lower_bounds
