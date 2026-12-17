module

public import Proofs.sieve_weighted_bounds
public import Proofs.large_param_existence_2
public import Proofs.threshold_existence_inequality
public import Proofs.joint_error_bounds
public import Proofs.equidistribution_approximation_bounds
public import Proofs.index_restriction_decomposition
public import Proofs.projection_orth_decomp
public import Proofs.bilinear_form_lipschitz_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.section_distance_inequality_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem section_lipschitz_bound {h : masking_structure L} {c : ext_group_action_structure h.toExt} {p : place_type_measure_minkowski_constructions L} (S : dense_embedding_data h c p) (y y' : h.W.M.F) {n : S.X}
    (hn : S.lub_value n = 0) : |S.b y n - S.b y' n| ≤ dist y y' * dist n filtration_data_field_galois_approximation.o := by
  have top_val_eq : entropy_decomposition_determinant.top_val (h.W.M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact h.W.mass
  have key := (S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound y y').2.2.2.2 n filtration_data_field_galois_approximation.o hn S.pair_equiv_fin_mul.rank_zero_eq_zero
  rw [S.pair_equiv_fin_mul.b_at_origin_is_zero, S.pair_equiv_fin_mul.b_at_origin_is_zero, sub_zero, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist top_val_eq y y') dist_nonneg)

theorem section_image_distance_bound {h : masking_structure L} {c : ext_group_action_structure h.toExt} {p : place_type_measure_minkowski_constructions L} (S : dense_embedding_data h c p) (y : h.W.M.F) :
    dist (S.base_point y) filtration_data_field_galois_approximation.o ≤ norm_from_origin y := by
  have top_val_eq : entropy_decomposition_determinant.top_val (h.W.M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact h.W.mass
  exact le_trans (le_of_eq (S.pair_equiv_fin_mul.dist_projection_to_origin_eq_norm y)) (entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.le_R top_val_eq y)

theorem pow_120_le_pow_linear {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) : x ^ (120 : ℕ) ≤ x ^ (4 * (a + 30)) := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)

theorem ceil_log_sq_bound {x : ℝ} (hx : 16 ≤ x) :
    ⌈x⌉₊ ≤ ⌈x * Real.log x ^ 2⌉₊ ∧ ((⌈x * Real.log x ^ 2⌉₊ : ℕ) : ℝ) ≤ 2 * x ^ 3 := by
  have hx0 : 0 < x := by linarith
  have l_ne_one : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ x)
    rwa [Real.log_exp] at h
  have rank_subset_le : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have hsq : 1 ≤ Real.log x ^ 2 := by nlinarith
  have hsq_sum : Real.log x ^ 2 ≤ x ^ 2 := by nlinarith
  refine ⟨Nat.ceil_mono (by nlinarith), ?_⟩
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ x * Real.log x ^ 2)
  have hx3 : x * Real.log x ^ 2 ≤ x ^ 3 := by nlinarith
  have h1 : 1 ≤ x ^ 3 := one_le_pow₀ (by linarith)
  linarith

theorem dr_inequality_bound {x I d r s : ℝ} (hx : 16 ≤ x) (hI : 0 ≤ I) (hr0 : 0 ≤ r) (hs : 0 ≤ s)
    (modular_difference_expression_derivative : d ^ 2 ≤ I * x ^ (-25 : ℝ)) (hr : r ≤ s * Real.sqrt I * x ^ 2) :
    d * r ≤ I * s * x ^ (-8 : ℝ) / 8 := by
  have hx0 : 0 < x := by linarith
  have hu : x ^ (-25 : ℝ) = (x ^ (-(25 : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have h0 : 0 ≤ Real.sqrt I * x ^ (-(25 : ℝ) / 2) := by positivity
  have h_moller_cond : d ≤ Real.sqrt I * x ^ (-(25 : ℝ) / 2) := by
    have h2 : d ^ 2 ≤ (Real.sqrt I * x ^ (-(25 : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hI, ← hu]; exact modular_difference_expression_derivative
    nlinarith
  have v_le_bound_expr : x ^ (-(25 : ℝ) / 2) * x ^ 2 ≤ x ^ (-8 : ℝ) / 8 := by
    have h2 : x ^ 2 = x ^ (2 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
    have independent_on_Z : 16 ≤ x ^ ((5 : ℝ) / 2) := by
      calc (16 : ℝ) ≤ x := hx
        _ = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ ((5 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h_mul_le_22 : x ^ (-(25 : ℝ) / 2) * x ^ (2 : ℝ) = x ^ (-8 : ℝ) * (x ^ ((5 : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_add hx0, ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]; norm_num
    have hinv : (x ^ ((5 : ℝ) / 2))⁻¹ ≤ 1 / 8 := by
      rw [inv_eq_one_div]
      exact (one_div_le_one_div_of_le (by norm_num) independent_on_Z).trans (by norm_num)
    have z_sub_x_ne_zero : 0 ≤ x ^ (-8 : ℝ) := by positivity
    rw [h2, h_mul_le_22]
    nlinarith
  have h_sym_in_implies : Real.sqrt I * Real.sqrt I = I := Real.mul_self_sqrt hI
  calc d * r ≤ (Real.sqrt I * x ^ (-(25 : ℝ) / 2)) * (s * Real.sqrt I * x ^ 2) :=
        mul_le_mul h_moller_cond hr hr0 h0
    _ = (Real.sqrt I * Real.sqrt I) * s * (x ^ (-(25 : ℝ) / 2) * x ^ 2) := by ring
    _ = (I * s) * (x ^ (-(25 : ℝ) / 2) * x ^ 2) := by rw [h_sym_in_implies]
    _ ≤ (I * s) * (x ^ (-8 : ℝ) / 8) := mul_le_mul_of_nonneg_left v_le_bound_expr (by positivity)
    _ = I * s * x ^ (-8 : ℝ) / 8 := by ring

theorem beta_Z_inverse_bound {x Z q₀ P I log_sq_ceiling h β : ℝ} (hx : 16 ≤ x) (one_point_weighted_sum_probabilistic_independence_bounds : x ^ (120 : ℕ) ≤ Z) (hq₀ : 1 ≤ q₀)
    (hP : P ≤ q₀ ^ 2) (hP0 : 0 < P) (hI : 1 ≤ I) (integrality_iff_real_cast : 1 ≤ log_sq_ceiling) (hh : 0 < h) (hβ : β = h * x / q₀ ^ 3) :
    β * Z * (Z ^ 2)⁻¹ ≤ I * (log_sq_ceiling * (h * x) / P) * x ^ (-8 : ℝ) / 8 := by
  have hx0 : 0 < x := by linarith
  have h_x_le_pow8 : 0 < x ^ 8 := by positivity
  have h_z_pow_bound_3 : 8 * x ^ 8 ≤ Z := by
    have hsplit : x ^ (120 : ℕ) = x ^ 8 * x ^ 112 := by rw [← pow_add]
    have h_pow_lower_3 : 8 ≤ x ^ 112 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ x) (by norm_num))
    nlinarith
  have h_z_nonneg : 0 < Z := by linarith
  have zero_character_bounded_denominator : 0 < q₀ := by linarith
  have hneg : x ^ (-8 : ℝ) = (x ^ 8)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have hq3 : q₀ ^ 2 ≤ q₀ ^ 3 := pow_le_pow_right₀ hq₀ (by norm_num)
  have hlhs : β * Z * (Z ^ 2)⁻¹ = h * x / (q₀ ^ 3 * Z) := by rw [hβ]; field_simp
  rw [hlhs, hneg]
  have hc : P * (8 * x ^ 8) ≤ q₀ ^ 3 * Z := mul_le_mul (hP.trans hq3) h_z_pow_bound_3 (by positivity) (by positivity)
  calc h * x / (q₀ ^ 3 * Z) ≤ h * x / (P * (8 * x ^ 8)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hc
    _ ≤ (I * log_sq_ceiling) * (h * x / (P * (8 * x ^ 8))) := le_mul_of_one_le_left (by positivity) (by nlinarith)
    _ = I * (log_sq_ceiling * (h * x) / P) * (x ^ 8)⁻¹ / 8 := by field_simp

theorem sqrt_I_x2_bound {x Z T q₀ P I log_sq_ceiling h a : ℝ} (hx : 16 ≤ x) (ha : 0 ≤ a)
    (one_point_weighted_sum_probabilistic_independence_bounds : q₀ ^ 3 * x ^ (4 * (a + 30)) ≤ Z) (hT : Z ≤ T) (hq₀ : 1 ≤ q₀) (hP : 1 ≤ P) (hI1 : 1 ≤ I)
    (hI : I ≤ x ^ a) (q_minus_n_nonneg : 0 ≤ log_sq_ceiling) (integrality_iff_real_cast : log_sq_ceiling ≤ 2 * x ^ 3) (hh : 0 < h) :
    log_sq_ceiling * (h * x) / P * Real.sqrt I * x ^ 2 ≤ h * x / q₀ ^ 3 * Z * T := by
  have hx0 : 0 < x := by linarith
  have zero_character_bounded_denominator : 0 < q₀ := by linarith
  have hq3 : 0 < q₀ ^ 3 := by positivity
  have hhx : 0 < h * x := by positivity
  have h_sym_in_implies : Real.sqrt I ≤ I := by
    nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ I), Real.sqrt_nonneg I]
  have hxa : 0 < x ^ a := Real.rpow_pos_of_pos hx0 a
  have h_det_norm_lower_bound : x ^ (4 * (a + 30)) = x ^ a * x ^ (3 * a + 120) := by
    rw [← Real.rpow_add hx0]; ring_nf
  have h120 : x ^ (120 : ℕ) ≤ x ^ (3 * a + 120) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have h5 : 2 * x ^ 5 ≤ x ^ (120 : ℕ) := by
    have hsplit : x ^ (120 : ℕ) = x ^ 5 * x ^ 115 := by rw [← pow_add]
    have h_x_pow_ge_two : 2 ≤ x ^ 115 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ x) (by norm_num))
    have : 0 < x ^ 5 := by positivity
    nlinarith
  have jac_det_field : x ^ (4 * (a + 30)) ≤ Z / q₀ ^ 3 := by rw [le_div_iff₀ hq3]; linarith
  have analytic_approx : 1 ≤ T := by
    have : 1 ≤ q₀ ^ 3 * x ^ (4 * (a + 30)) := by
      have h1 : 1 ≤ q₀ ^ 3 := one_le_pow₀ hq₀
      have h2 : 1 ≤ x ^ (4 * (a + 30)) := Real.one_le_rpow (by linarith) (by linarith)
      nlinarith
    linarith
  have hs0 : 0 ≤ Real.sqrt I := Real.sqrt_nonneg I
  have h_z_nonneg_3 : 0 ≤ Z := (mul_nonneg hq3.le (Real.rpow_nonneg hx0.le _)).trans one_point_weighted_sum_probabilistic_independence_bounds
  calc log_sq_ceiling * (h * x) / P * Real.sqrt I * x ^ 2 ≤ log_sq_ceiling * (h * x) * I * x ^ 2 := by
        have : log_sq_ceiling * (h * x) / P ≤ log_sq_ceiling * (h * x) := div_le_self (by positivity) hP
        gcongr
    _ ≤ 2 * x ^ 3 * (h * x) * x ^ a * x ^ 2 := by gcongr
    _ = (h * x) * (x ^ a * (2 * x ^ 5)) := by ring
    _ ≤ (h * x) * (x ^ a * x ^ (3 * a + 120)) := by gcongr; linarith
    _ = (h * x) * x ^ (4 * (a + 30)) := by rw [h_det_norm_lower_bound]
    _ ≤ (h * x) * (Z / q₀ ^ 3) := by gcongr
    _ ≤ (h * x) * (Z / q₀ ^ 3) * T :=
        le_mul_of_one_le_right (mul_nonneg hhx.le (div_nonneg h_z_nonneg_3 hq3.le)) analytic_approx
    _ = h * x / q₀ ^ 3 * Z * T := by ring

theorem field_existence_bound (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ p ∈ R.min_as_double_indicator_sum, ∀ v : Fin tendsto_to_zero_transverse_tendsto.I → main_structure_spectral_character_approximation.weight_function_type L, (∀ b, (R.L' p).good_vector_condition_spectral_character_approximation tendsto_to_zero_transverse_tendsto.log_sq_ceiling (tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1) (v b)) →
    ∀ (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'), R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle →
      haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
      ∑ k, (R.dense_embedding p.1).b (R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q (X k))
          ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 v X full_theorem_hypotheses_bundle)) - tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) / 4 ≤
        (R.dense_embedding p.1).b (R.construct_height_function X) ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 v X full_theorem_hypotheses_bundle)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cS, hS⟩ := spectral_character_approximation.equidistribution_approximation_bounds.pointwise_lower_bound_on_sum (L := L) 1 2
  obtain ⟨cF, hF⟩ := spectral_character_approximation.full_sieve_construction.std_consequences (L := L) β₀ A a K₀ Q cH
  obtain ⟨sigma_embedding_s_component, hD⟩ := spectral_character_approximation.threshold_existence_2.existence_of_threshold_c (L := L) β₀ A a K₀ Q cH
  obtain ⟨conditional_weight_function, hP⟩ := spectral_character_approximation.asymptotic_error_bounds.first_error_bound (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max cS cF) (max (max sigma_embedding_s_component conditional_weight_function) 1), fun threshold_n h_cubic_bound_9 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  have comap_witness : cS ≤ threshold_n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_cubic_bound_9
  have h_homog : cF ≤ threshold_n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_cubic_bound_9
  have closed_under_d : sigma_embedding_s_component ≤ threshold_n :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) h_cubic_bound_9
  have h_prime_ideal : conditional_weight_function ≤ threshold_n :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) h_cubic_bound_9
  have d1_vanishes : 1 ≤ threshold_n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h_cubic_bound_9
  obtain ⟨j_invariant_formula_sigma_embedding_derivations, hxF⟩ := hF threshold_n h_homog scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨scaled_witt_vector_evaluation, hxD⟩ := hD threshold_n closed_under_d scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨fin_prefix, hxP⟩ := hP threshold_n h_prime_ideal scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  refine ⟨max (max j_invariant_formula_sigma_embedding_derivations scaled_witt_vector_evaluation) (max fin_prefix 16), ?_⟩
  intro tendsto_to_zero_transverse_tendsto R hx p hp v boolean_component_weight X full_theorem_hypotheses_bundle h_encard_le
  have := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  have h_exists_f : j_invariant_formula_sigma_embedding_derivations ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have x_in_support : scaled_witt_vector_evaluation ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h_valuation_lt_one_3 : fin_prefix ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have h_lower_bound_43 : 16 ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx0 : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  obtain ⟨homogeneous_lift_valuation_coefficient_matrix_encoding, -, -, -, h_sieve_bound_4, -, -, -, -, -, hcard, -⟩ := hxF tendsto_to_zero_transverse_tendsto R h_exists_f
  have hp' := hp
  simp only [full_sieve_construction.min_as_double_indicator_sum, Finset.mem_filter, Finset.mem_attach, true_and] at hp'
  have h_pow_bound_8 : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by
    rcases (R.mem_supp p.1).1 p.2 with h | h
    · exact_mod_cast h.2
    · exfalso; have := R.q_le_k0; omega
  have h5 : 5 ≤ (p.1.1.P : ℕ) := (R.L' p).lower_bound_on_M
  have hP1 : (1 : ℝ) ≤ ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (p.1.1.P : ℕ))
  have h_q0_ge_one : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.q0_prime.one_lt.le
  have hI1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I := by exact_mod_cast R.I_pos
  have h_z_nonneg : (0 : ℝ) < R.Z := by linarith [R.lower_bound_z]
  have hh : 0 < tendsto_to_zero_transverse_tendsto.h := lt_of_lt_of_le (pow_pos h_z_nonneg _) R.sieve_height_bound
  have card_sum_bound_3 : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_quadratic_eq : (R.q₀ : ℝ) ^ 3 * tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h1 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      pow_le_pow_right₀ h_q0_ge_one (by omega)
    have h2 : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := by positivity
    exact (mul_le_mul_of_nonneg_right h1 h2).trans R.z_upper_bound
  have hq3 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ h_q0_ge_one
  have hypothesis_15 : tendsto_to_zero_transverse_tendsto.x ^ (120 : ℕ) ≤ R.Z := by
    have h1 := pow_120_le_pow_linear (by linarith : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x) R.a_nonneg
    exact h1.trans ((le_mul_of_one_le_left (by positivity) hq3).trans h_quadratic_eq)
  obtain ⟨h_ceil_log_bound, h_ceil_log_bound_2⟩ := ceil_log_sq_bound h_lower_bound_43
  have nat_ceil_bound_2 : ⌈tendsto_to_zero_transverse_tendsto.x⌉₊ ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := h_ceil_log_bound
  have h_poly_bound_9 : (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ 3 := h_ceil_log_bound_2
  have h_map_poly_ge_one : 1 ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := lt_of_lt_of_le (Nat.ceil_pos.2 hx0) nat_ceil_bound_2
  have h3 : 2 * tendsto_to_zero_transverse_tendsto.x ^ 3 ≤ tendsto_to_zero_transverse_tendsto.x ^ (120 : ℕ) := by
    have hsplit : tendsto_to_zero_transverse_tendsto.x ^ (120 : ℕ) = tendsto_to_zero_transverse_tendsto.x ^ 3 * tendsto_to_zero_transverse_tendsto.x ^ 117 := by rw [← pow_add]
    have h_pow_lower_bound_7 : 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ 117 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x) (by norm_num))
    have : 0 < tendsto_to_zero_transverse_tendsto.x ^ 3 := by positivity
    nlinarith
  have term_awhyvo : (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) ≤ R.Z := (h_poly_bound_9.trans h3).trans hypothesis_15
  have unit_factorization_2 : ∀ k, (R.L' p).parameter_size_constraints_complexity_degree_bounds tendsto_to_zero_transverse_tendsto.log_sq_ceiling ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q := by
    intro k
    unfold main_structure_spectral_character_approximation.parameter_size_constraints_complexity_degree_bounds
    refine ⟨h_map_poly_ge_one, ?_, term_awhyvo, ?_, h_sieve_bound_4⟩
    · have : (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) ≤ (R.sc'.n : ℝ) := term_awhyvo.trans R.z_le_sc_n
      exact_mod_cast this
    · refine spectral_character_approximation.main_structure_spectral_character_approximation.approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds _ (fun τ j => ?_)
      have h := spectral_character_approximation.main_structure_spectral_character_approximation.flat_bounded_by_n (homogeneous_lift_valuation_coefficient_matrix_encoding p (R.index_to_component k)) ⟨k, rfl⟩ τ j
      have hn : tendsto_to_zero_transverse_tendsto.sc.n ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := by rw [tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.n_eq]; exact nat_ceil_bound_2
      exact h.trans hn
  have alias_2 := h_encard_le
  unfold full_sieve_construction.independence_condition_independence_sieve_construction at alias_2
  have family_independence_2 : (R.L' p).family_independence (q := fun _ => tendsto_to_zero_transverse_tendsto.q) X := by
    unfold main_structure_spectral_character_approximation.family_independence
    first
      | exact entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_fst alias_2
      | exact entropy_decomposition_determinant.probabilistic_independence_bounds.indep_fst alias_2
      | exact entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.fst_2 alias_2
  have intro_hypothesis : (R.L' p).valid_encoding_structure_conditional_midpoint_protocol cS := main_structure_spectral_character_approximation.valid_encoding_structure_conditional_midpoint_protocol.mono comap_witness (R.valid_encoding_conditional p.1 p.2)
  have card_eq_formula : (Fintype.card R.irreducible_complex_representation_data : ℝ) ≤ (R.L' p).Z ^ 1 := by rw [pow_one]; exact hcard
  have hvol : (R.dense_embedding p.1).lub_value ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 v X full_theorem_hypotheses_bundle)) = 0 :=
    ((R.dense_embedding p.1).pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound (R.convolution_like_def p.1 p.2 v X full_theorem_hypotheses_bundle) 0).2.1
  have hr : dist ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 v X full_theorem_hypotheses_bundle)) filtration_data_field_galois_approximation.o ≤
      tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * Real.sqrt tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 2 :=
    (section_image_distance_bound _ _).trans (hxP tendsto_to_zero_transverse_tendsto R h_valuation_lt_one_3 p hp v boolean_component_weight X full_theorem_hypotheses_bundle h_encard_le)
  have prime_factor_result : 0 < R.β := by
    rw [R.β_eq]; exact div_pos (mul_pos hh hx0) (pow_pos (by linarith) 3)
  have h_a_2 : ((R.L' p).A : ℝ) = R.β * R.Z := by
    unfold main_structure_spectral_character_approximation.A
    have hg : (R.L' p).g.β = R.β := R.beta_preserved p.1 p.2
    rw [hg]
    exact Real.coe_toNNReal _ (mul_pos prime_factor_result h_z_nonneg).le
  have h_torus : R.Z ≤ R.sc'.T := by
    have h_nat_matrix_bound : threshold_n ≤ (R.L' p).nat_matrix_to_real ∧ R.Z ^ threshold_n ≤ R.sc'.T ∧ _ := R.valid_encoding_conditional p.1 p.2
    exact (le_self_pow₀ (by linarith [R.lower_bound_z]) (by omega)).trans h_nat_matrix_bound.2.1
  have h_frac_simplify : tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 = tendsto_to_zero_transverse_tendsto.log_sq_ceiling * (tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x) / ((p.1.1.P : ℕ) : ℝ) := rfl
  have hT : dist ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 v X full_theorem_hypotheses_bundle)) filtration_data_field_galois_approximation.o ≤
      ((R.L' p).A : ℝ) * (R.L' p).sc.T := by
    rw [h_a_2]
    refine hr.trans ?_
    rw [h_frac_simplify, R.β_eq]
    exact sqrt_I_x2_bound h_lower_bound_43 R.a_nonneg h_quadratic_eq h_torus h_q0_ge_one hP1 hI1 tendsto_to_zero_transverse_tendsto.principal_ideal_in_integral_closure (Nat.cast_nonneg _) h_poly_bound_9 hh
  have h1 : ∑ k, (R.dense_embedding p.1).b (R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q (X k))
        ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 v X full_theorem_hypotheses_bundle)) - ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤
      (R.dense_embedding p.1).b (span_of_finset_pairwise Finset.univ fun k =>
          R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q (X k))
        ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 v X full_theorem_hypotheses_bundle)) :=
    hS (R.L' p) intro_hypothesis tendsto_to_zero_transverse_tendsto.log_sq_ceiling (fun k => (R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) (fun _ => tendsto_to_zero_transverse_tendsto.q) X
      card_eq_formula unit_factorization_2 family_independence_2 _ hvol hT
  have h2 := section_lipschitz_bound (R.dense_embedding p.1) (R.construct_height_function X) (span_of_finset_pairwise Finset.univ fun k =>
      R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q (X k)) hvol
  have h2' := (abs_le.1 h2).1
  have modular_difference_expression_derivative := hxD tendsto_to_zero_transverse_tendsto R x_in_support p X full_theorem_hypotheses_bundle h_encard_le
  have scaled_var_nonneg : 0 ≤ tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 := by
    rw [h_frac_simplify]; exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_pos hh hx0).le) (Nat.cast_nonneg _)
  have H_product_rule := dr_inequality_bound h_lower_bound_43 (by linarith) dist_nonneg scaled_var_nonneg modular_difference_expression_derivative hr
  have hbase : ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) / 8 := by
    rw [h_a_2]
    exact beta_Z_inverse_bound h_lower_bound_43 hypothesis_15 h_q0_ge_one h_pow_bound_8 (by linarith) hI1 (by exact_mod_cast h_map_poly_ge_one) hh R.β_eq
  linarith

end spectral_character_approximation.section_distance_inequality_bounds

end
