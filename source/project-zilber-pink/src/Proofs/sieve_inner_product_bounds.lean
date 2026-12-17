module
public import Proofs.distance_squared_bound
public import Proofs.weighted_integral_bounds
public import Proofs.house_bound_representation
public import Proofs.projection_module_properties
public import Proofs.rational_approximation_sum
public import Proofs.rational_approx_height
public import Proofs.additive_combinatorics_sieve_5

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} {β : L ≃ₐ[ℚ] L}

private theorem normalized_count_bound {e r Λ N : ℝ} (he : 0 < e) (hr : 10 ^ 4 ≤ r) (positive_definite_lattice_reduction_holds : 1 ≤ e * r)
    (hΛ : r ^ 20 ≤ Λ) (hN : N ≤ 10 ^ 5 * r ^ 7) : N / (e ^ 2 / (24 * r ^ 2) * Λ) ≤ 1 / 4 := by
  have hr0 : 0 < r := by linarith
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  rw [div_le_iff₀ (by positivity)]
  have hK : r ^ 16 / 96 ≤ 1 / 4 * (e ^ 2 / (24 * r ^ 2) * Λ) := by
    have h1 : 1 / 4 * (e ^ 2 / (24 * r ^ 2) * Λ) = (e * r) ^ 2 * Λ / (96 * r ^ 4) := by
      field_simp
      ring
    rw [h1, div_le_div_iff₀ (by norm_num) (by positivity)]
    have h_coeff_eq_15 : 1 ≤ (e * r) ^ 2 := one_le_pow₀ positive_definite_lattice_reduction_holds
    have h2 : r ^ 20 ≤ (e * r) ^ 2 * Λ :=
      calc r ^ 20 ≤ 1 * Λ := by linarith
        _ ≤ (e * r) ^ 2 * Λ := mul_le_mul_of_nonneg_right h_coeff_eq_15 h_norm_nonzero.le
    have h3 : r ^ 16 * (96 * r ^ 4) = 96 * r ^ 20 := by ring
    nlinarith only [h2, h3]
  have h3 : 10 ^ 5 * r ^ 7 ≤ r ^ 16 / 96 := by
    rw [le_div_iff₀ (by norm_num)]
    have h_sub_ne_zero : (10 : ℝ) ^ 36 ≤ r ^ 9 := by
      calc (10 : ℝ) ^ 36 = (10 ^ 4) ^ 9 := by norm_num
        _ ≤ r ^ 9 := pow_le_pow_left₀ (by norm_num) hr _
    have : r ^ 16 = r ^ 7 * r ^ 9 := by ring
    rw [this]
    nlinarith [pow_pos hr0 7]
  linarith

private theorem polynomial_log_expression_bound_field_galois_approximation {d c G elementary_transform_set e r : ℝ} (hr : 10 ^ 4 ≤ r) (he : 0 < e) (hinv : 1 / e ≤ r)
    (hdr : d ≤ r) (hc0 : 0 ≤ c) (h_basis_ext : c ≤ r) (h_min_spec : 0 ≤ G) (h_extra_48 : G ≤ r) (param_ineq_result_2 : G ≤ r ^ 2)
    (h_set_nonneg : 0 ≤ elementary_transform_set) (h_mem_span_4 : elementary_transform_set ≤ r ^ 2) :
    d * (G + (G + c * (G + 1) + 10 * c * (G + elementary_transform_set + 1) * Real.log (r ^ 2)) +
      c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e)) ≤ 10 ^ 5 * r ^ 7 := by
  have hr0 : 0 < r := by linarith
  have h1r : 1 ≤ r := by linarith
  have hr1 : 1 ≤ r ^ 2 := by nlinarith only [hr]
  have h_log_neg : Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos hr0
    push_cast
    linarith
  have log_r_nonneg : 0 ≤ Real.log (r ^ 2) := Real.log_nonneg hr1
  have hA1 : c * (G + 1) ≤ r * (r + 1) := mul_le_mul h_basis_ext (by linarith) (by linarith) hr0.le
  have h_mul_bound_3 : c * (G + elementary_transform_set + 1) ≤ r * (3 * r ^ 2) := mul_le_mul h_basis_ext (by linarith) (by linarith) hr0.le
  have hA2 : 10 * c * (G + elementary_transform_set + 1) * Real.log (r ^ 2) ≤ 60 * r ^ 4 := by
    have h1 := mul_le_mul h_mul_bound_3 h_log_neg log_r_nonneg (by positivity)
    have e1 : 10 * c * (G + elementary_transform_set + 1) * Real.log (r ^ 2) = 10 * (c * (G + elementary_transform_set + 1) * Real.log (r ^ 2)) := by ring
    have e2 : r * (3 * r ^ 2) * (2 * r) = 6 * r ^ 4 := by ring
    linarith
  have coeff_map_3 : c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) ≤ 18 * r ^ 6 := by
    have g_inverse_lipschitz : c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) = 18 * r ^ 4 * (c * (1 / e)) := by
      field_simp
      ring
    have h1 : c * (1 / e) ≤ r * r := mul_le_mul h_basis_ext hinv (by positivity) hr0.le
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 18 * r ^ 4)
    have eventually_property_c_at_top : 18 * r ^ 4 * (r * r) = 18 * r ^ 6 := by ring
    linarith
  have hp1 : r ≤ r ^ 6 := by
    calc r = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ 6 := pow_le_pow_right₀ h1r (by norm_num)
  have hp2 : r ^ 2 ≤ r ^ 6 := pow_le_pow_right₀ h1r (by norm_num)
  have nonneg_eight_m0 : r ^ 4 ≤ r ^ 6 := pow_le_pow_right₀ h1r (by norm_num)
  have t1 : 0 ≤ c * (G + 1) := mul_nonneg hc0 (by linarith)
  have t2 : 0 ≤ 10 * c * (G + elementary_transform_set + 1) * Real.log (r ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc0) (by linarith)) log_r_nonneg
  have sum_bounded_by_next_growth : 0 ≤ c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) :=
    mul_nonneg (mul_nonneg hc0 (by positivity)) (by positivity)
  have h_poly_coeff_nonneg : 0 ≤ G + (G + c * (G + 1) + 10 * c * (G + elementary_transform_set + 1) * Real.log (r ^ 2)) +
      c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) := by linarith
  have hA : G + (G + c * (G + 1) + 10 * c * (G + elementary_transform_set + 1) * Real.log (r ^ 2)) +
      c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) ≤ 100 * r ^ 6 := by
    have bounded_height_and_index_main_implication : r * (r + 1) = r ^ 2 + r := by ring
    linarith
  calc _ ≤ r * (G + (G + c * (G + 1) + 10 * c * (G + elementary_transform_set + 1) * Real.log (r ^ 2)) +
        c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e)) := mul_le_mul_of_nonneg_right hdr h_poly_coeff_nonneg
    _ ≤ r * (100 * r ^ 6) := mul_le_mul_of_nonneg_left hA hr0.le
    _ = 100 * r ^ 7 := by ring
    _ ≤ 10 ^ 5 * r ^ 7 := by have := pow_pos hr0 7; linarith

set_option maxHeartbeats 800000 in
private theorem main_construction_data_additive_combinatorics_sieve.inner_product_approximate_lower_bound {q exponent_bound : ℕ} [NeZero q] [NeZero exponent_bound] {b a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc β q b)
    (hc : w.supported_by_K_only ≤ sc.T) (torsion_character_quotient_representation : w.field_sieve_data sc β exponent_bound a) {Z X : saturation_set → uniform_ball w.D q} {U₀ : saturation_set → uniform_ball w.D exponent_bound}
    (hZU : proper_analytic_action_data (pair_height_add Z U₀)) (hX : proper_analytic_action_data X) {τ₀ : ℝ} (h_tau0_nonneg : τ₀ ≤ 1 / 4)
    (twist_diff_prob : probability_x (fun o => w.twisted_module_map β X o ≠ w.twisted_module_map β Z o + w.twisted_module_map β U₀ o) ≤ τ₀)
    (reduce_polynomial_identity_to_S : ∀ {def_delta_applied_term height_bound_from_derivations_weight_support_and_adic_conditions wz : w.W.M.F}, dist def_delta_applied_term (torsion_character_quotient_representation.Y U₀) ≤ sc.e →
      dist wz (torsion_character_quotient_representation.Y U₀ ⊞₂ gamma_condition w.W Z) ≤ 3 * sc.e → ∀ {P : Nat.Primes}, P ∈ sc.ω.S →
      (∀ E : saturation_set → ZMod ((P : ℕ) ^ sc.n), w.good_reduction_condition_field_sieve_construction P sc.n sc.τ E (w.twisted_module_map β X) →
        dist (w.truncated_composition_in_kernel P (J.Y X)) (w.omega_is_good.span_membership_set P sc.n b E) ≤ sc.e) →
      (∀ E : saturation_set → ZMod ((P : ℕ) ^ sc.n), w.good_reduction_condition_field_sieve_construction P sc.n sc.τ E (w.twisted_module_map β U₀) →
        dist (w.truncated_composition_in_kernel P (torsion_character_quotient_representation.Y U₀)) (w.omega_is_good.span_membership_set P sc.n a E) ≤ sc.e) →
      dist (w.truncated_composition_in_kernel P wz) (w.truncated_composition_in_kernel P def_delta_applied_term ⊞₂ w.truncated_composition_in_kernel P height_bound_from_derivations_weight_support_and_adic_conditions) ≤ sc.e →
      dist (w.truncated_composition_in_kernel P height_bound_from_derivations_weight_support_and_adic_conditions) (gamma_condition (w.A.res P) Z) ≤ sc.e →
      dist (w.truncated_composition_in_kernel P (J.Y X)) (w.truncated_composition_in_kernel P (torsion_character_quotient_representation.Y U₀ ⊞₂ gamma_condition w.W Z)) ^ 2 ≤
        p_adic_norm_formula (J.Y X) ^ 2 + p_adic_norm_formula (torsion_character_quotient_representation.Y U₀ ⊞₂ gamma_condition w.W Z) ^ 2 - 2 * weighted_integral_sum_additive_combinatorics_sieve sc.n b a +
          2 * (sc.e * p_adic_norm_formula (torsion_character_quotient_representation.Y U₀ ⊞₂ gamma_condition w.W Z) +
            (7 * sc.e + 4 * mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T) * (p_adic_norm_formula (J.Y X) + sc.e))) :
    weighted_integral_sum_additive_combinatorics_sieve sc.n b a - 1000 * √sc.T * (sc.e + mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      fin_sum_inclusion (J.Y X) (torsion_character_quotient_representation.Y U₀ ⊞₂ gamma_condition w.W Z) := by
  obtain ⟨h_mem_z_2, map_cast_mul, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hZU
  have one_point_weighted_sum_probabilistic_independence_bounds : Loc Z := h_mem_z_2.1
  have hω : w.monotone_predicate_le sc.ω := J.omega_is_valid
  have he := sc.chain_edge_lengths_positive
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have hτ := sc.tau_positive
  have he1 : sc.e ≤ 1 / 100 := sc.degree_bound_under_map_over_morphism.trans (one_div_le_one_div_of_le (by norm_num) sc.sc_T_lower_bound)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have := sc.tau_le_bound_2
    have h_coeff_eq_15 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2' : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h_coeff_eq_15 (by norm_num)
    have h_g3_fixed : sc.e / sc.T ≤ sc.e := div_le_self he.le (by linarith)
    linarith
  have h_tau_nonneg : 0 ≤ τ₀ := (modular_update_probability.density_nonneg_equidistribution_zeta_properties_3 _).trans twist_diff_prob
  set subspace_family_trivial := √sc.T with h_sqrt_sc
  have sqrt_sq_eq : subspace_family_trivial ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have h_mul_le_16 : 10 ≤ subspace_family_trivial := by
    rw [h_sqrt_sc, show (10 : ℝ) = √(10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  set φ := mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T with phi_def_2
  have phi_bound : 0 ≤ φ := Real.sqrt_nonneg _
  have h_phi_zero : φ ≤ 2 * subspace_family_trivial := by
    have hb := Real.binEntropy_le_log_two (p := 2 * τ₀ + 2 * sc.τ)
    have hl := Real.log_two_lt_d9
    have h4 : Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T ≤ (2 * subspace_family_trivial) ^ 2 := by
      have : (2 * τ₀ + 2 * sc.τ) * sc.T ≤ 1 * sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      nlinarith
    rw [phi_def_2, mutual_info_fano_fintype]
    calc √(Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T) ≤ √((2 * subspace_family_trivial) ^ 2) :=
          Real.sqrt_le_sqrt h4
      _ = 2 * subspace_family_trivial := Real.sqrt_sq (by linarith)
  set x := J.Y X with h_def_x
  set z := torsion_character_quotient_representation.Y U₀ ⊞₂ gamma_condition w.W Z with z_def_2
  have hx2 : p_adic_norm_formula x ≤ 2 * subspace_family_trivial := J.ball_bounds w hX
  have main_implication_one_holds_number_theoretic_transfer : p_adic_norm_formula (torsion_character_quotient_representation.Y U₀) ≤ 2 * subspace_family_trivial := torsion_character_quotient_representation.ball_bounds w map_cast_mul
  have h_intro_var_36 : H Z ≤ sc.T := by
    rw [proper_analytic_action_data.H h_mem_z_2, w.card_finite_type_eq_q_pow, Nat.cast_pow, Real.log_pow]
    exact J.log_q_le_t
  have hf : p_adic_norm_formula (gamma_condition w.W Z) ≤ subspace_family_trivial := by
    rw [← Real.sqrt_sq (show 0 ≤ p_adic_norm_formula (gamma_condition w.W Z) from dist_nonneg), norm_sq_W_eq_H one_point_weighted_sum_probabilistic_independence_bounds]
    exact Real.sqrt_le_sqrt h_intro_var_36
  have hz3 : p_adic_norm_formula z ≤ 3 * subspace_family_trivial := by
    have h := inner_product_identities.shift_preserves_distance_orthogonal_shift_algebra (torsion_character_quotient_representation.Y U₀) (gamma_condition w.W Z) 0 0
    rw [inner_product_identities.op_zero_right] at h
    show dist z 0 ≤ _
    unfold p_adic_norm_formula at main_implication_one_holds_number_theoretic_transfer hf
    linarith
  have hx0 : 0 ≤ p_adic_norm_formula x := dist_nonneg
  have norm_nonneg_z : 0 ≤ p_adic_norm_formula z := dist_nonneg
  obtain ⟨hr, h_param_ineq, param_ineq_result_2, h_mem_span_4, hBf, hδ, lam_ge_hundred⟩ := parameter_inequalities_bundle (by linarith : 100 ≤ sc.G) he he1
  have hHG : H Z ≤ sc.G ^ 2 := by nlinarith only [h_intro_var_36, h_ideal_gen_prop, hT]
  have sc_g_le_div : sc.G ≤ sc.G / sc.e / 100 := by
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ he]
    nlinarith only [he1, h_ideal_gen_prop, hT]
  have h_support_ge_100 : w.supported_by_K_only ≤ sc.G / sc.e / 100 := hc.trans (h_ideal_gen_prop.trans sc_g_le_div)
  have spec_map_comp_eq : 0 ≤ w.supported_by_K_only := le_trans (Nat.cast_nonneg _) w.card_D_le_bound
  have h_aeval_transfer : w.supported_by_K_only * (sc.G + 1) ≤ (sc.G / sc.e) ^ 2 := by
    have h1 : w.supported_by_K_only * (sc.G + 1) ≤ sc.G / sc.e / 100 * (sc.G / sc.e / 100 + 1) :=
      mul_le_mul h_support_ge_100 (by linarith) (by linarith) (by linarith)
    nlinarith only [h1, hr]
  have imag_lower_bound : w.supported_by_K_only ≤ (sc.G / sc.e) ^ 2 := by nlinarith only [h_support_ge_100, hr]
  obtain ⟨height_bound_from_derivations_weight_support_and_adic_conditions, hyf, bilinear_form_action_on_basis, submatrix_red_nonzero⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.rational_approximation_of_family w one_point_weighted_sum_probabilistic_independence_bounds (σ := sc.G) (δ := sc.e) (by linarith) he
    (by linarith) hHG
  obtain ⟨def_delta_applied_term, hya, hda⟩ := torsion_character_quotient_representation.approx U₀ map_cast_mul
  have hΛ : ((sc.G / sc.e) ^ 2) ^ 10 ≤ sc.ω.Λ := by rw [← pow_mul]; exact sc.scale_bound
  obtain ⟨wz, hwz, approx_witness, h_ae_nonsingular⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.rational_approximation_sum_existence w sc.ω hω (S := (sc.G / sc.e) ^ 2) (δ := sc.e) lam_ge_hundred imag_lower_bound
    hδ (by linarith) param_ineq_result_2 h_mem_span_4 param_ineq_result_2 h_aeval_transfer hΛ hya hyf
  have h_dist_bound_4 : dist wz z ≤ 3 * sc.e := by
    have h := inner_product_identities.shift_preserves_distance_orthogonal_shift_algebra def_delta_applied_term height_bound_from_derivations_weight_support_and_adic_conditions (torsion_character_quotient_representation.Y U₀) (gamma_condition w.W Z)
    linarith [dist_triangle wz (def_delta_applied_term ⊞₂ height_bound_from_derivations_weight_support_and_adic_conditions) z]
  have h_z_in_analytic : w.approximation_sequence z (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + sc.e)
      (sc.G + w.supported_by_K_only * (sc.G + 1) + 10 * w.supported_by_K_only * (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + 1) *
        Real.log ((sc.G / sc.e) ^ 2)) (3 * sc.e) := ⟨wz, hwz, h_dist_bound_4⟩
  set ρ := sc.e * p_adic_norm_formula z + (7 * sc.e + 4 * φ) * (p_adic_norm_formula x + sc.e) with rho_def_2
  set Q := p_adic_norm_formula x ^ 2 + p_adic_norm_formula z ^ 2 - 2 * weighted_integral_sum_additive_combinatorics_sieve sc.n b a + 2 * ρ with def_q
  have hN := prime_weight_structure.weight_exception_sum_bound.tower_le_prod sc.ω (prime_weight_structure.weight_exception_sum_bound.tower_le_prod sc.ω (J.names X hX) (torsion_character_quotient_representation.names U₀ map_cast_mul)) h_ae_nonsingular
  have h_index_bound_2 : ∀ P ∈ sc.ω.S, ((∀ E : saturation_set → ZMod ((P : ℕ) ^ sc.n), w.good_reduction_condition_field_sieve_construction P sc.n sc.τ E (w.twisted_module_map β X) →
      dist (w.truncated_composition_in_kernel P x) (w.omega_is_good.span_membership_set P sc.n b E) ≤ sc.e) ∧ (∀ E : saturation_set → ZMod ((P : ℕ) ^ sc.n),
      w.good_reduction_condition_field_sieve_construction P sc.n sc.τ E (w.twisted_module_map β U₀) → dist (w.truncated_composition_in_kernel P (torsion_character_quotient_representation.Y U₀)) (w.omega_is_good.span_membership_set P sc.n a E) ≤ sc.e)) ∧
      (dist (w.truncated_composition_in_kernel P wz) (w.truncated_composition_in_kernel P def_delta_applied_term ⊞₂ w.truncated_composition_in_kernel P height_bound_from_derivations_weight_support_and_adic_conditions) ≤ sc.e ∧
        dist def_delta_applied_term height_bound_from_derivations_weight_support_and_adic_conditions ≤ dist (w.truncated_composition_in_kernel P def_delta_applied_term) (w.truncated_composition_in_kernel P height_bound_from_derivations_weight_support_and_adic_conditions) + sc.e) →
      dist (w.truncated_composition_in_kernel P x) (w.truncated_composition_in_kernel P z) ^ 2 ≤ Q := fun P hP h =>
    reduce_polynomial_identity_to_S hda h_dist_bound_4 hP h.1.1 h.1.2 h.2.1 (submatrix_red_nonzero P (hω hP))
  have hN' : sc.ω.weight_exception_sum_bound (sc.e + sc.e + sc.e) fun P => dist (w.truncated_composition_in_kernel P x) (w.truncated_composition_in_kernel P z) ≤ √Q :=
    prime_weight_structure.weight_exception_sum_bound.mono sc.ω hN le_rfl fun P hP h => Real.le_sqrt_of_sq_le (h_index_bound_2 P hP h)
  have h_log_height_nonneg_2 : 0 ≤ Q := by
    obtain ⟨P, hP, hPQ⟩ := prime_weight_structure.weight_exception_sum_bound.exists sc.ω hN (by linarith)
    have := h_index_bound_2 P hP hPQ
    nlinarith [sq_nonneg (dist (w.truncated_composition_in_kernel P x) (w.truncated_composition_in_kernel P z))]
  set r := sc.G / sc.e with h_r_def
  have hr0 : 0 < r := by linarith
  have h1r : 1 ≤ r := by linarith
  have hr1 : 1 ≤ r ^ 2 := by nlinarith only [hr]
  have h_log_neg : Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos hr0
    push_cast
    linarith
  have log_r_nonneg : 0 ≤ Real.log (r ^ 2) := Real.log_nonneg hr1
  set elementary_transform_set := 20 * sc.G * (1 + Real.log (sc.G / sc.e)) with h_eq_transform_set
  have h_set_nonneg : 0 ≤ elementary_transform_set := by
    have : 0 ≤ Real.log r := Real.log_nonneg h1r
    rw [h_eq_transform_set]
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hS : sc.G + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hS' : sc.G + elementary_transform_set + sc.e + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hK : 0 < sc.e ^ 2 / (24 * r ^ 2) := by positivity
  have hinv : 1 / sc.e ≤ r := by rw [div_le_iff₀ he]; linarith
  have h_extra_48 : sc.G ≤ r := by linarith
  have supported_by_rank : w.supported_by_K_only ≤ r := by linarith
  have hdr : (Fintype.card w.D : ℝ) ≤ r := w.card_D_le_bound.trans supported_by_rank
  have field_extension_transfer := polynomial_log_expression_bound_field_galois_approximation hr he hinv hdr spec_map_comp_eq supported_by_rank (by linarith) h_extra_48 param_ineq_result_2 h_set_nonneg h_mem_span_4
  have lambda_eq_p_pow : r ^ 20 ≤ sc.ω.Λ := sc.scale_bound
  have h_extra_2 := normalized_count_bound he hr h_param_ineq lambda_eq_p_pow field_extension_transfer
  have hd := w.dist_bound_via_covering (J.approx X hX) h_z_in_analytic he hS hS' hK sc.ω hω hN' (by linarith)
  have z_sub_x_ne_zero : √(8 * (3 * r ^ 2) * (sc.e ^ 2 / (24 * r ^ 2))) = sc.e := by
    rw [show 8 * (3 * r ^ 2) * (sc.e ^ 2 / (24 * r ^ 2)) = sc.e ^ 2 by field_simp; ring]
    exact Real.sqrt_sq he.le
  rw [z_sub_x_ne_zero] at hd
  have hd' : dist x z ≤ √Q + 17 * sc.e := by linarith
  have h_min_spec := nonneg_additive_combinatorics_sieve_2 sc.n b a
  have rho_cont_diff : sc.e * p_adic_norm_formula z ≤ sc.e * (3 * subspace_family_trivial) := mul_le_mul_of_nonneg_left hz3 he.le
  have h_pow_bound_5 : (7 * sc.e + 4 * φ) * (p_adic_norm_formula x + sc.e) ≤ (7 * sc.e + 4 * φ) * (2 * subspace_family_trivial + sc.e) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hρ : ρ ≤ 17 * (sc.e * subspace_family_trivial) + 7 * sc.e ^ 2 + 8 * (φ * subspace_family_trivial) + 4 * (sc.e * φ) := by
    have : (7 * sc.e + 4 * φ) * (2 * subspace_family_trivial + sc.e) =
        14 * (sc.e * subspace_family_trivial) + 7 * sc.e ^ 2 + 8 * (φ * subspace_family_trivial) + 4 * (sc.e * φ) := by ring
    linarith
  have h_ramification_tower : sc.e * subspace_family_trivial ≤ subspace_family_trivial / 100 := by nlinarith only [he1, h_mul_le_16]
  have e2_intertwining : sc.e ^ 2 ≤ sc.e * subspace_family_trivial := by nlinarith only [he, he1, h_mul_le_16]
  have adelic_eval_one : sc.e * φ ≤ φ * subspace_family_trivial := by nlinarith only [he1, h_mul_le_16, phi_bound]
  have phi_comp_i_eq_s : φ * subspace_family_trivial ≤ 2 * subspace_family_trivial ^ 2 := by nlinarith only [h_phi_zero, h_mul_le_16]
  have one_le_st : subspace_family_trivial ≤ subspace_family_trivial ^ 2 / 10 := by nlinarith only [h_mul_le_16]
  have h_x_le_shift : p_adic_norm_formula x ^ 2 ≤ 4 * subspace_family_trivial ^ 2 := by nlinarith only [hx2, hx0]
  have norm_sq_bound_2 : p_adic_norm_formula z ^ 2 ≤ 9 * subspace_family_trivial ^ 2 := by nlinarith only [hz3, norm_nonneg_z]
  have q_bound_sq : Q ≤ (7 * subspace_family_trivial) ^ 2 := by
    rw [def_q]
    nlinarith only [h_x_le_shift, norm_sq_bound_2, hρ, h_min_spec, h_ramification_tower, e2_intertwining, adelic_eval_one, phi_comp_i_eq_s, one_le_st, h_mul_le_16]
  have hsq : √Q ≤ 7 * subspace_family_trivial := (Real.sqrt_le_sqrt q_bound_sq).trans_eq (Real.sqrt_sq (by linarith))
  have h_sq_le_mq_bound : dist x z ^ 2 ≤ (√Q + 17 * sc.e) ^ 2 := pow_le_pow_left₀ dist_nonneg hd' 2
  have exp_nilpotent_intertiner : (√Q + 17 * sc.e) ^ 2 = Q + 34 * (sc.e * √Q) + 289 * sc.e ^ 2 := by
    have := Real.sq_sqrt h_log_height_nonneg_2
    nlinarith only [this]
  have h_deriv_eq_sum : sc.e * √Q ≤ 7 * (sc.e * subspace_family_trivial) := by nlinarith only [hsq, he]
  have hip : fin_sum_inclusion x z = (p_adic_norm_formula x ^ 2 + p_adic_norm_formula z ^ 2 - dist x z ^ 2) / 2 := rfl
  rw [hip]
  have hgoal : 1000 * subspace_family_trivial * (sc.e + φ) = 1000 * (sc.e * subspace_family_trivial) + 1000 * (φ * subspace_family_trivial) := by ring
  rw [hgoal]
  have unique_derivation_extension_instance_derivation_algebraicity : 0 ≤ sc.e * subspace_family_trivial := by positivity
  have phi_nonneg_2 : 0 ≤ φ * subspace_family_trivial := mul_nonneg phi_bound (by linarith)
  linarith only [def_q, h_sq_le_mq_bound, exp_nilpotent_intertiner, h_deriv_eq_sum, hρ, e2_intertwining, adelic_eval_one, unique_derivation_extension_instance_derivation_algebraicity, phi_nonneg_2]

theorem main_construction_data_additive_combinatorics_sieve.main_counting_lower_bound {q exponent_bound : ℕ} [NeZero q] [NeZero exponent_bound] {b a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc β q b)
    (hc : w.supported_by_K_only ≤ sc.T) (torsion_character_quotient_representation : w.field_sieve_data sc β exponent_bound a) {Z X : saturation_set → uniform_ball w.D q} {U₀ : saturation_set → uniform_ball w.D exponent_bound}
    (hZU : proper_analytic_action_data (pair_height_add Z U₀)) (hX : proper_analytic_action_data X) {τ₀ : ℝ} (h_tau0_nonneg : τ₀ ≤ 1 / 4)
    (twist_diff_prob : probability_x (fun o => w.twisted_module_map β X o ≠ w.twisted_module_map β Z o + w.twisted_module_map β U₀ o) ≤ τ₀) :
    weighted_integral_sum_additive_combinatorics_sieve sc.n b a - 1000 * √sc.T * (sc.e + mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      fin_sum_inclusion (J.Y X) (torsion_character_quotient_representation.Y U₀ ⊞₂ gamma_condition w.W Z) := by
  exact w.inner_product_approximate_lower_bound J hc torsion_character_quotient_representation hZU hX h_tau0_nonneg twist_diff_prob @fun _ _ _ hda approx_witness _ hP h1 h2 h3 h4 =>
    w.main_distance_squared_inequality J torsion_character_quotient_representation hZU hX ((modular_update_probability.density_nonneg_equidistribution_zeta_properties_3 _).trans twist_diff_prob) h_tau0_nonneg twist_diff_prob hda approx_witness hP h1 h2 h3 h4

end additive_combinatorics_sieve.Field.field_galois_approximation
