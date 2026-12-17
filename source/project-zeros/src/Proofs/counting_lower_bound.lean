module
public import Proofs.sqrt_height_distance_bounds
public import Proofs.rational_approx_sum
public import Proofs.rational_approximation_bounds_5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

variable (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context}

theorem nonneg_additive_combinatorics_sieve_2 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ weighted_integral_sum_additive_combinatorics_sieve n a b :=
  Finset.sum_nonneg fun m _ => setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
    div_nonneg (mul_nonneg (a m μ).2 (b m μ).2) (le_of_lt hμ)

theorem ratio_bound_quarter {e r Λ N : ℝ} (he : 0 < e) (hr : 10 ^ 4 ≤ r) (positive_definite_lattice_reduction_holds : 1 ≤ e * r) (hΛ : r ^ 20 ≤ Λ)
    (hN : N ≤ 10 ^ 5 * r ^ 5) : N / (e ^ 2 / (24 * r ^ 2) * Λ) ≤ 1 / 4 := by
  have hr0 : 0 < r := by linarith
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  rw [div_le_iff₀ (by positivity)]
  have hd_one_one : (10 : ℝ) ^ 44 ≤ r ^ 11 := by
    calc (10 : ℝ) ^ 44 = (10 ^ 4) ^ 11 := by norm_num
      _ ≤ r ^ 11 := pow_le_pow_left₀ (by norm_num) hr _
  have hK : r ^ 16 / 96 ≤ 1 / 4 * (e ^ 2 / (24 * r ^ 2) * Λ) := by
    have h1 : 1 / 4 * (e ^ 2 / (24 * r ^ 2) * Λ) = (e * r) ^ 2 * Λ / (96 * r ^ 4) := by
      field_simp
      ring
    rw [h1, div_le_div_iff₀ (by norm_num) (by positivity)]
    have h_coeff_eq_5 : 1 ≤ (e * r) ^ 2 := one_le_pow₀ positive_definite_lattice_reduction_holds
    have h2 : r ^ 20 ≤ (e * r) ^ 2 * Λ :=
      calc r ^ 20 ≤ 1 * Λ := by linarith
        _ ≤ (e * r) ^ 2 * Λ := mul_le_mul_of_nonneg_right h_coeff_eq_5 h_norm_nonzero.le
    have h3 : r ^ 16 * (96 * r ^ 4) = 96 * r ^ 20 := by ring
    nlinarith only [h2, h3]
  have h3 : 10 ^ 5 * r ^ 5 ≤ r ^ 16 / 96 := by
    rw [le_div_iff₀ (by norm_num)]
    have : r ^ 16 = r ^ 5 * r ^ 11 := by ring
    rw [this]
    nlinarith [pow_pos hr0 5]
  linarith

theorem parameter_inequalities_bundle {G e : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) :
    10 ^ 4 ≤ G / e ∧ 1 ≤ e * (G / e) ∧ G ≤ (G / e) ^ 2 ∧ 20 * G * (1 + Real.log (G / e)) ≤ (G / e) ^ 2 ∧
      2000 * (G + 1) ≤ (G / e) ^ 2 ∧ 1 / (G / e) ^ 2 ≤ e ∧ 100 ≤ (G / e) ^ 2 := by
  have positive_definite_lattice_reduction_holds : e * (G / e) = G := by field_simp
  set r := G / e
  have hr : 10 ^ 4 ≤ r := by
    have : 10 ^ 4 * e ≤ G := by linarith
    calc (10 : ℝ) ^ 4 = 10 ^ 4 * e / e := by field_simp
      _ ≤ G / e := div_le_div_of_nonneg_right this he.le
  have hr0 : 0 < r := by linarith
  have h_extra_36 : G ≤ r / 100 := by
    have := mul_le_mul_of_nonneg_right he1 hr0.le
    linarith
  have h_r_le_r_prime : r ≤ r ^ 2 / 10 ^ 4 := by nlinarith only [hr, hr0]
  have h_log_neg : Real.log r ≤ r := (Real.log_le_sub_one_of_pos hr0).trans (by linarith)
  have log_r_nonneg : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have hR : 20 * G * (1 + Real.log r) ≤ 20 * (r / 100) * (2 * r) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨hr, by rw [positive_definite_lattice_reduction_holds]; linarith, by nlinarith only [h_extra_36, h_r_le_r_prime, hr], by nlinarith only [hR, hr], ?_, ?_,
    by nlinarith only [hr]⟩
  · nlinarith only [h_extra_36, h_r_le_r_prime, hr]
  · rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ e * r := by rw [positive_definite_lattice_reduction_holds]; linarith
    nlinarith only [this, hr]

theorem main_construction_data_additive_combinatorics_sieve.main_counting_lower_bound {q exponent_bound : ℕ} [NeZero q] [NeZero exponent_bound] {b a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q b)
    (torsion_character_quotient_representation : w.field_sieve_data sc exponent_bound a) {Z X : product_finite_type → ZMod q} {U₀ : product_finite_type → ZMod exponent_bound} (hZU : uniform_random_variable (shifted_pair Z U₀)) (hX : uniform_random_variable X)
    {τ₀ : ℝ} (h_tau0_nonneg : τ₀ ≤ 1 / 4) (twist_diff_prob : probability_x (fun ω => lift_vec_to_O X ω ≠ lift_vec_to_O Z ω + lift_vec_to_O U₀ ω) ≤ τ₀) :
    weighted_integral_sum_additive_combinatorics_sieve sc.n b a - 1000 * √sc.T * (sc.e + entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      inner_product_form (J.Y X) (torsion_character_quotient_representation.Y U₀ ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) := by
  obtain ⟨h_mem_z, map_cast_mul, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hZU
  have one_point_weighted_sum_probabilistic_independence_bounds : Loc Z := h_mem_z.1
  have h_tau_nonneg : 0 ≤ τ₀ := (modular_update_probability.nonneg_modular_update_probability _).trans twist_diff_prob
  have he := sc.chain_edge_lengths_positive
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have hτ := sc.tau_positive_2
  have he1 : sc.e ≤ 1 / 100 := sc.linear_log_cubic_bound.trans (one_div_le_one_div_of_le (by norm_num) sc.sc_T_lower_bound)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have := sc.tau_le_bound_2
    have h_coeff_eq_5 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2' : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h_coeff_eq_5 (by norm_num)
    have h_g3_fixed : sc.e / sc.T ≤ sc.e := div_le_self he.le (by linarith)
    linarith
  set subspace_family_trivial := √sc.T with h_sqrt_sc
  have sqrt_sq_eq : subspace_family_trivial ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have h_mul_le_26 : 10 ≤ subspace_family_trivial := by
    rw [h_sqrt_sc, show (10 : ℝ) = √(10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  set φ := entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T with phi_def_2
  have phi_bound : 0 ≤ φ := Real.sqrt_nonneg _
  have h_phi_zero : φ ≤ 2 * subspace_family_trivial := by
    have hb := Real.binEntropy_le_log_two (p := 2 * τ₀ + 2 * sc.τ)
    have hl := Real.log_two_lt_d9
    have h4 : Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T ≤ (2 * subspace_family_trivial) ^ 2 := by
      have : (2 * τ₀ + 2 * sc.τ) * sc.T ≤ 1 * sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      nlinarith
    rw [phi_def_2, entropy_growth_bound]
    calc √(Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T) ≤ √((2 * subspace_family_trivial) ^ 2) :=
          Real.sqrt_le_sqrt h4
      _ = 2 * subspace_family_trivial := Real.sqrt_sq (by linarith)
  set x := J.Y X with h_def_x
  set z := torsion_character_quotient_representation.Y U₀ ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z with z_def_2
  have hx2 : norm_from_origin x ≤ 2 * subspace_family_trivial := J.ball_bounds w hX
  have main_implication_one_holds_number_theoretic_transfer : norm_from_origin (torsion_character_quotient_representation.Y U₀) ≤ 2 * subspace_family_trivial := torsion_character_quotient_representation.ball_bounds w map_cast_mul
  have h_intro_var_19 : H Z ≤ sc.T := by
    rw [uniform_random_variable.H h_mem_z, ZMod.card]
    exact J.log_q_le_t
  have hf : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) ≤ subspace_family_trivial := by
    rw [← Real.sqrt_sq (show 0 ≤ norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) from dist_nonneg), norm_sq_W_eq_H one_point_weighted_sum_probabilistic_independence_bounds]
    exact Real.sqrt_le_sqrt h_intro_var_19
  have hz3 : norm_from_origin z ≤ 3 * subspace_family_trivial := by
    have h := inner_product_identities.op_lipschitz (torsion_character_quotient_representation.Y U₀) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) 0 0
    rw [inner_product_identities.op_zero_right] at h
    show dist z 0 ≤ _
    unfold norm_from_origin at main_implication_one_holds_number_theoretic_transfer hf
    linarith
  have hx0 : 0 ≤ norm_from_origin x := dist_nonneg
  have norm_nonneg_z : 0 ≤ norm_from_origin z := dist_nonneg
  obtain ⟨hr, h_param_ineq, param_ineq_result_2, h_mem_span_4, hBf, hδ, lam_ge_hundred⟩ := parameter_inequalities_bundle (by linarith : 100 ≤ sc.G) he he1
  have hHG : H Z ≤ sc.G ^ 2 := by nlinarith only [h_intro_var_19, h_ideal_gen_prop, hT]
  obtain ⟨height_bound_from_derivations_weight_support_and_adic_conditions, hyf, bilinear_form_action_on_basis, submatrix_red_nonzero⟩ := rational_approximation_of_family w.f_prime_additive one_point_weighted_sum_probabilistic_independence_bounds (σ := sc.G) (δ := sc.e) (by linarith) he
    (by linarith) hHG
  obtain ⟨def_delta_applied_term, hya, hda⟩ := torsion_character_quotient_representation.approx U₀ map_cast_mul
  have hΛ : ((sc.G / sc.e) ^ 2) ^ 10 ≤ sc.ω.Λ := by rw [← pow_mul]; exact sc.scale_bound
  obtain ⟨wz, hwz, approx_witness, h_ae_nonsingular⟩ := rational_approximation_sum_existence w.f_prime_additive sc.ω (S := (sc.G / sc.e) ^ 2) (δ := sc.e) lam_ge_hundred hδ
    (by linarith) param_ineq_result_2 h_mem_span_4 param_ineq_result_2 hBf hΛ hya hyf
  have h_dist_bound_5 : dist wz z ≤ 3 * sc.e := by
    have h := inner_product_identities.op_lipschitz def_delta_applied_term height_bound_from_derivations_weight_support_and_adic_conditions (torsion_character_quotient_representation.Y U₀) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z)
    linarith [dist_triangle wz (def_delta_applied_term ⊞₂ height_bound_from_derivations_weight_support_and_adic_conditions) z]
  have h_z_in_analytic : w.approximation_sequence z (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + sc.e)
      (sc.G + 2000 * (sc.G + 1) + 10 ^ 4 * (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + 1) *
        Real.log ((sc.G / sc.e) ^ 2)) (3 * sc.e) := ⟨wz, hwz, h_dist_bound_5⟩
  set ρ := sc.e * norm_from_origin z + (7 * sc.e + 4 * φ) * (norm_from_origin x + sc.e) with rho_def
  set Q := norm_from_origin x ^ 2 + norm_from_origin z ^ 2 - 2 * weighted_integral_sum_additive_combinatorics_sieve sc.n b a + 2 * ρ with def_q
  have hN := prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (J.names X hX) (torsion_character_quotient_representation.names U₀ map_cast_mul)) h_ae_nonsingular
  have reduce_polynomial_identity_to_S : ∀ P ∈ sc.ω.S, ((∀ E : product_finite_type → ZMod ((P : ℕ) ^ sc.n), exceptional_set_density_prop sc.τ E (lift_vec_to_O X) →
      dist (w.A.field_map P x) (w.parallel_set P sc.n b E) ≤ sc.e) ∧ (∀ E : product_finite_type → ZMod ((P : ℕ) ^ sc.n), exceptional_set_density_prop sc.τ E (lift_vec_to_O U₀) →
      dist (w.A.field_map P (torsion_character_quotient_representation.Y U₀)) (w.parallel_set P sc.n a E) ≤ sc.e)) ∧
      (dist (w.A.field_map P wz) (w.A.field_map P def_delta_applied_term ⊞₂ w.A.field_map P height_bound_from_derivations_weight_support_and_adic_conditions) ≤ sc.e ∧
        dist def_delta_applied_term height_bound_from_derivations_weight_support_and_adic_conditions ≤ dist (w.A.field_map P def_delta_applied_term) (w.A.field_map P height_bound_from_derivations_weight_support_and_adic_conditions) + sc.e) →
      dist (w.A.field_map P x) (w.A.field_map P z) ^ 2 ≤ Q := fun P hP h =>
    w.main_distance_squared_inequality J torsion_character_quotient_representation hZU hX h_tau_nonneg h_tau0_nonneg twist_diff_prob hda h_dist_bound_5 hP h.1.1 h.1.2 h.2.1 (submatrix_red_nonzero P)
  have hN' : sc.ω.weight_exception_sum_bound (sc.e + sc.e + sc.e) fun P => dist (w.A.field_map P x) (w.A.field_map P z) ≤ √Q :=
    prime_weight_structure.weight_exception_sum_bound.mono sc.ω hN le_rfl fun P hP h => Real.le_sqrt_of_sq_le (reduce_polynomial_identity_to_S P hP h)
  have h_log_height_nonneg_2 : 0 ≤ Q := by
    obtain ⟨P, hP, hPQ⟩ := prime_weight_structure.weight_exception_sum_bound.exists sc.ω hN (by linarith)
    have := reduce_polynomial_identity_to_S P hP hPQ
    nlinarith [sq_nonneg (dist (w.A.field_map P x) (w.A.field_map P z))]
  set r := sc.G / sc.e with h_r_def
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r ^ 2 := by nlinarith only [hr]
  have h_log_neg : Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos hr0
    push_cast
    linarith
  have log_r_nonneg : 0 ≤ Real.log (r ^ 2) := Real.log_nonneg hr1
  set elementary_transform_set := 20 * sc.G * (1 + Real.log (sc.G / sc.e)) with h_eq_transform_set
  have hS : sc.G + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hS' : sc.G + elementary_transform_set + sc.e + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hK : 0 < sc.e ^ 2 / (24 * r ^ 2) := by positivity
  have hinv : 1 / sc.e ≤ r := by rw [div_le_iff₀ he]; linarith
  have prime_ideal_div_tools : sc.G + (sc.G + 2000 * (sc.G + 1) + 10 ^ 4 * (sc.G + elementary_transform_set + 1) * Real.log (r ^ 2)) +
      2000 * (3 * r ^ 2) * (2 * (3 * r ^ 2) / sc.e) ≤ 10 ^ 5 * r ^ 5 := by
    have h1 : 10 ^ 4 * (sc.G + elementary_transform_set + 1) * Real.log (r ^ 2) ≤ 10 ^ 4 * (3 * r ^ 2) * (2 * r) :=
      mul_le_mul (by linarith) h_log_neg log_r_nonneg (by positivity)
    have h2 : 2000 * (3 * r ^ 2) * (2 * (3 * r ^ 2) / sc.e) = 36000 * r ^ 4 * (1 / sc.e) := by
      field_simp
      ring
    have h3 : r ^ 4 * (1 / sc.e) ≤ r ^ 4 * r := mul_le_mul_of_nonneg_left hinv (by positivity)
    have h4 : r ^ 2 ≤ r ^ 5 / 10 ^ 12 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (10 : ℝ) ^ 12 ≤ r ^ 3 := by
        calc (10 : ℝ) ^ 12 = (10 ^ 4) ^ 3 := by norm_num
          _ ≤ r ^ 3 := pow_le_pow_left₀ (by norm_num) hr _
      nlinarith only [this, hr1]
    have h5 : r ^ 3 ≤ r ^ 5 / 10 ^ 8 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (10 : ℝ) ^ 8 ≤ r ^ 2 := by
        calc (10 : ℝ) ^ 8 = (10 ^ 4) ^ 2 := by norm_num
          _ ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hr _
      nlinarith only [this, pow_pos hr0 3]
    have reduction_coordinate_height_dichotomy : 10 ^ 4 * (3 * r ^ 2) * (2 * r) = 60000 * r ^ 3 := by ring
    have h7 : r ^ 4 * r = r ^ 5 := by ring
    linarith
  have lambda_eq_p_pow : r ^ 20 ≤ sc.ω.Λ := sc.scale_bound
  have h_extra := ratio_bound_quarter he hr h_param_ineq lambda_eq_p_pow prime_ideal_div_tools
  have hd := w.dist_bound_via_covering (J.approx X hX) h_z_in_analytic he hS hS' hK sc.ω hN' (by linarith)
  have z_sub_x_ne_zero : √(8 * (3 * r ^ 2) * (sc.e ^ 2 / (24 * r ^ 2))) = sc.e := by
    rw [show 8 * (3 * r ^ 2) * (sc.e ^ 2 / (24 * r ^ 2)) = sc.e ^ 2 by field_simp; ring]
    exact Real.sqrt_sq he.le
  rw [z_sub_x_ne_zero] at hd
  have hd' : dist x z ≤ √Q + 17 * sc.e := by linarith
  have h_min_spec := nonneg_additive_combinatorics_sieve_2 sc.n b a
  have rho_cont_diff : sc.e * norm_from_origin z ≤ sc.e * (3 * subspace_family_trivial) := mul_le_mul_of_nonneg_left hz3 he.le
  have h_pow_bound_13 : (7 * sc.e + 4 * φ) * (norm_from_origin x + sc.e) ≤ (7 * sc.e + 4 * φ) * (2 * subspace_family_trivial + sc.e) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hρ : ρ ≤ 17 * (sc.e * subspace_family_trivial) + 7 * sc.e ^ 2 + 8 * (φ * subspace_family_trivial) + 4 * (sc.e * φ) := by
    have : (7 * sc.e + 4 * φ) * (2 * subspace_family_trivial + sc.e) =
        14 * (sc.e * subspace_family_trivial) + 7 * sc.e ^ 2 + 8 * (φ * subspace_family_trivial) + 4 * (sc.e * φ) := by ring
    linarith
  have h_ramification_tower : sc.e * subspace_family_trivial ≤ subspace_family_trivial / 100 := by nlinarith only [he1, h_mul_le_26]
  have e2_intertwining : sc.e ^ 2 ≤ sc.e * subspace_family_trivial := by nlinarith only [he, he1, h_mul_le_26]
  have adelic_eval_one : sc.e * φ ≤ φ * subspace_family_trivial := by nlinarith only [he1, h_mul_le_26, phi_bound]
  have phi_comp_i_eq_s : φ * subspace_family_trivial ≤ 2 * subspace_family_trivial ^ 2 := by nlinarith only [h_phi_zero, h_mul_le_26]
  have one_le_st : subspace_family_trivial ≤ subspace_family_trivial ^ 2 / 10 := by nlinarith only [h_mul_le_26]
  have h_x_le_shift : norm_from_origin x ^ 2 ≤ 4 * subspace_family_trivial ^ 2 := by nlinarith only [hx2, hx0]
  have norm_sq_bound_2 : norm_from_origin z ^ 2 ≤ 9 * subspace_family_trivial ^ 2 := by nlinarith only [hz3, norm_nonneg_z]
  have q_bound_sq : Q ≤ (7 * subspace_family_trivial) ^ 2 := by
    rw [def_q]
    nlinarith only [h_x_le_shift, norm_sq_bound_2, hρ, h_min_spec, h_ramification_tower, e2_intertwining, adelic_eval_one, phi_comp_i_eq_s, one_le_st, h_mul_le_26]
  have hsq : √Q ≤ 7 * subspace_family_trivial := (Real.sqrt_le_sqrt q_bound_sq).trans_eq (Real.sqrt_sq (by linarith))
  have h_sq_le_mq_bound : dist x z ^ 2 ≤ (√Q + 17 * sc.e) ^ 2 := pow_le_pow_left₀ dist_nonneg hd' 2
  have exp_nilpotent_intertiner : (√Q + 17 * sc.e) ^ 2 = Q + 34 * (sc.e * √Q) + 289 * sc.e ^ 2 := by
    have := Real.sq_sqrt h_log_height_nonneg_2
    nlinarith only [this]
  have h_deriv_eq_sum : sc.e * √Q ≤ 7 * (sc.e * subspace_family_trivial) := by nlinarith only [hsq, he]
  have hip : inner_product_form x z = (norm_from_origin x ^ 2 + norm_from_origin z ^ 2 - dist x z ^ 2) / 2 := rfl
  rw [hip]
  have hgoal : 1000 * subspace_family_trivial * (sc.e + φ) = 1000 * (sc.e * subspace_family_trivial) + 1000 * (φ * subspace_family_trivial) := by ring
  rw [hgoal]
  have unique_derivation_extension_instance_derivation_algebraicity : 0 ≤ sc.e * subspace_family_trivial := by positivity
  have phi_nonneg_2 : 0 ≤ φ * subspace_family_trivial := mul_nonneg phi_bound (by linarith)
  linarith [def_q, h_sq_le_mq_bound, exp_nilpotent_intertiner, h_deriv_eq_sum, hρ, e2_intertwining, adelic_eval_one]

end additive_combinatorics_sieve
