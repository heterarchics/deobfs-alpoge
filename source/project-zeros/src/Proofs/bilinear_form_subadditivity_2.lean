module

public import Proofs.spectral_approximation_main
public import Proofs.bilinear_distance_bounds
public import Proofs.equivariant_lattice_pairing
public import Proofs.reduction_map_commutes
public import Proofs.bilinear_form_lipschitz_bounds
public import Proofs.lattice_step_functions
public import Proofs.normed_cone_structure
public import Proofs.inner_product_identities

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.main_structure_spectral_character_approximation.bilinear_form_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem Z_pow_le_beta {E : main_structure_spectral_character_approximation L} {c : ℕ} (hE : E.valid_encoding_structure_conditional_midpoint_protocol c) : E.Z ^ c ≤ E.g.β := by
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have hT : E.Z ^ c ≤ E.sc.T := hE.2.1
  have analytic_approx : 1 ≤ E.sc.T := (one_le_pow₀ jac_det_field).trans hT
  have h_bound_122 : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := E.beta_T_bounds.1.2.2.2.1
  rcases Nat.eq_zero_or_pos E.nat_matrix_to_real with h0 | h0
  · have hc : c = 0 := by have := hE.1; omega
    subst hc
    rw [h0, pow_zero] at h_bound_122
    rw [pow_zero]
    exact h_bound_122
  · exact hT.trans ((le_self_pow₀ analytic_approx (by omega)).trans h_bound_122)

theorem norm_eq_on_zero_vector (E : main_structure_spectral_character_approximation L) {y : E.w.W.M.F} (hy : y.step_mean = 0) : (E.S.residual_map y).is_rat_of = E.S.residual_map y := by
  show (E.S.res.field_map y).is_rat_of = E.S.res.field_map y
  rw [← additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois.lift_proj_commutes, additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve hy]

theorem bilinear_form_inequality (E : main_structure_spectral_character_approximation L) {y z : E.w.W.M.F} (hy : y.step_mean = 0) (hz : z.step_mean = 0) (t : ℝ≥0) :
    additive_combinatorics_sieve.negative_inner_sum E.S.pair_equiv_fin_mul ((2 * t) • y) ((2 * t) • z) ≤
      (2 * (t : ℝ)) ^ 2 * (inner_product_form (E.S.residual_map y) (E.S.residual_map z) - inner_product_form y z) + 2 * (2 * (t : ℝ)) * norm_from_origin y := by
  have hb := spectral_character_approximation.dense_embedding_data.b_scaled_bound E.S ((2 * t) • y) z (2 * t)
  have h_main_bound_3 : (E.S.residual_map ((2 * t) • y)).is_rat_of = (2 * t) • E.S.residual_map y := by
    show (E.S.res.field_map ((2 * t) • y)).is_rat_of = (2 * t) • E.S.res.field_map y
    rw [additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois.commutes_with_smul, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, ← additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois.lift_proj_commutes, additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve hy]
  have hyc : norm_from_origin ((2 * t) • y).is_rat_of = ((2 * t : ℝ≥0) : ℝ) * norm_from_origin y := by
    rw [step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve hy, norm_smul_nnreal]
  rw [h_main_bound_3, norm_eq_on_zero_vector E hz, inner_smul_left_nnreal, hyc] at hb
  have e : additive_combinatorics_sieve.negative_inner_sum E.S.pair_equiv_fin_mul ((2 * t) • y) ((2 * t) • z) =
      E.S.b ((2 * t) • y) (E.S.base_point ((2 * t) • z)) - ((2 * t : ℝ≥0) : ℝ) * ((2 * t : ℝ≥0) : ℝ) * inner_product_form y z := by
    unfold additive_combinatorics_sieve.negative_inner_sum
    rw [smul_invariant_dist]
    try rfl
  rw [e]
  push_cast at hb ⊢
  nlinarith [hb]

set_option maxHeartbeats 800000 in
theorem combined_bound_le_Q {Z P Q ε d ny nz poincare_series_poincare_series_automorphic_2 Δ : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ Z) (hP1 : 1 ≤ P) (hQ : P ^ 3 * Z ^ 30 ≤ Q)
    (hε : ε ≤ 2 / (P ^ 4 * Z ^ 24)) (moller_character_formula : 0 ≤ d) (hd : d ≤ Q * P * Z * Z ^ 2) (hny : ny ≤ Z) (hnz : nz ≤ Z)
    (noetherian_inst : 0 ≤ poincare_series_poincare_series_automorphic_2) (hns : poincare_series_poincare_series_automorphic_2 ≤ 2 * Z) (h_ne_zero_right : 0 ≤ Δ)
    (hΔ : Δ ≤ (2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * ny +
      ((2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * nz)) :
    d ^ 2 / (2 * (Q * P * (P * Z ^ 7))) + Δ / (4 * (Q * P * (P * Z ^ 7))) + poincare_series_poincare_series_automorphic_2 * √(Δ / 2) ≤ Q := by
  have h_z_nonneg : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have hZ' : Z ≠ 0 := h_z_nonneg.ne'
  have hP' : P ≠ 0 := hP0.ne'
  have h_log_height_nonneg_2 : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos h_z_nonneg 30)) hQ
  have h_div : ∀ n : ℕ, (100 : ℝ) ^ n ≤ Z ^ n := fun n => pow_le_pow_left₀ (by norm_num) one_point_weighted_sum_probabilistic_independence_bounds n
  have h_z_pow_bound_3 : 40000 ≤ Z ^ 8 := by have := h_div 8; norm_num at this; linarith
  have z_lower_bound : 1600 ≤ Z ^ 10 := by have := h_div 10; norm_num at this; linarith
  have h_z_pow_lower_bound : 20000 ≤ Z ^ 20 := by have := h_div 20; norm_num at this; linarith
  have z_pow_lower : 200 ≤ Z ^ 29 := by have := h_div 29; norm_num at this; linarith
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have h_theta : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
  have h_z_pow_le_sc : 1 ≤ Z ^ 7 := one_le_pow₀ (by linarith)
  set t := Q * P * (P * Z ^ 7) with ht
  have height_of_finite_family_nonneg : 0 < t := mul_pos (mul_pos h_log_height_nonneg_2 hP0) (mul_pos hP0 (pow_pos h_z_nonneg 7))
  have e1 : 8 * t ^ 2 * (2 / (P ^ 4 * Z ^ 24)) = 16 * Q ^ 2 / Z ^ 10 := by
    rw [ht]; field_simp; try ring
  have e2 : t * Z = Q * P ^ 2 * Z ^ 8 := by rw [ht]; ring
  have eval_rename_sum_inr_eq_aeval_map : Q * t = Q ^ 2 * P ^ 2 * Z ^ 7 := by rw [ht]; ring
  have delta_ne_zero : Δ ≤ 8 * t ^ 2 * (2 / (P ^ 4 * Z ^ 24)) + 8 * (t * Z) := by
    have h1 : (2 * t) ^ 2 * ε ≤ (2 * t) ^ 2 * (2 / (P ^ 4 * Z ^ 24)) :=
      mul_le_mul_of_nonneg_left hε (by positivity)
    have h2 : 2 * (2 * t) * ny ≤ 2 * (2 * t) * Z := mul_le_mul_of_nonneg_left hny (by linarith)
    have h3 : 2 * (2 * t) * nz ≤ 2 * (2 * t) * Z := mul_le_mul_of_nonneg_left hnz (by linarith)
    nlinarith [h1, h2, h3, hΔ]
  rw [e1] at delta_ne_zero
  have h_weighted_eq_2 : 200 * Z ≤ Q := by
    have : P ^ 3 * Z ^ 30 = P ^ 3 * (Z * Z ^ 29) := by ring
    nlinarith [mul_le_mul_of_nonneg_left z_pow_lower h_z_nonneg.le, mul_le_mul_of_nonneg_right (hP2.trans h_theta) (pow_nonneg h_z_nonneg.le 30)]
  have card_lower_bound_5 : 20000 * P ^ 2 * Z ^ 10 ≤ Q := by
    have : P ^ 3 * Z ^ 30 = P ^ 3 * (Z ^ 10 * Z ^ 20) := by ring
    have hA : 0 ≤ P ^ 2 * Z ^ 10 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h_z_pow_lower_bound hA, mul_le_mul_of_nonneg_right h_theta (pow_nonneg h_z_nonneg.le 30)]
  have T1 : d ^ 2 / (2 * t) ≤ Q / 100 := by
    rw [div_le_iff₀ (by linarith)]
    have modular_difference_expression_derivative : d ^ 2 ≤ (Q * P * Z * Z ^ 2) ^ 2 := pow_le_pow_left₀ moller_character_formula hd 2
    have hh : 0 ≤ Q ^ 2 * P ^ 2 * Z ^ 6 * (Z / 50 - 1) := mul_nonneg (by positivity) (by linarith)
    rw [ht]
    nlinarith [modular_difference_expression_derivative, hh]
  have iterated_tower_bounds : Δ / (4 * t) ≤ Q / 50 := by
    rw [div_le_iff₀ (by linarith)]
    have pow_k_eq_16 : 16 * Q ^ 2 / Z ^ 10 ≤ Q ^ 2 / 100 := by
      rw [div_le_div_iff₀ (pow_pos h_z_nonneg 10) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left z_lower_bound (sq_nonneg Q)]
    have hA : Q ^ 2 / 100 ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
      have : 1 ≤ P ^ 2 * Z ^ 7 := one_le_mul_of_one_le_of_one_le hP2 h_z_pow_le_sc
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg Q)]
    have hB : 8 * (Q * P ^ 2 * Z ^ 8) ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
      have h0 : 0 ≤ Q * P ^ 2 * Z ^ 7 := by positivity
      linarith [mul_nonneg h0 (sub_nonneg.2 h_weighted_eq_2)]
    linarith [delta_ne_zero, e2, eval_rename_sum_inr_eq_aeval_map, pow_k_eq_16, hA, hB]
  have hsq : √(Δ / 2) ≤ Q / (50 * Z) := by
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg h_log_height_nonneg_2.le (by linarith), ?_⟩
    have z_sub_x_ne_zero : 8 * Q ^ 2 / Z ^ 10 ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      rw [div_le_div_iff₀ (pow_pos h_z_nonneg 10) (by positivity)]
      have hh : 0 ≤ Q ^ 2 * Z ^ 2 * (Z ^ 8 - 40000) := mul_nonneg (by positivity) (by linarith)
      nlinarith [hh]
    have h4 : 4 * (Q * P ^ 2 * Z ^ 8) ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hh : 0 ≤ Q * (Q - 20000 * P ^ 2 * Z ^ 10) := mul_nonneg h_log_height_nonneg_2.le (by linarith)
      nlinarith [hh]
    have bounded_rational_projection_from_linear_map : (Q / (50 * Z)) ^ 2 = 2 * (Q ^ 2 / (5000 * Z ^ 2)) := by field_simp; try ring
    rw [bounded_rational_projection_from_linear_map]
    have bounded_height_and_index_main_implication : 16 * Q ^ 2 / Z ^ 10 = 2 * (8 * Q ^ 2 / Z ^ 10) := by ring
    rw [bounded_height_and_index_main_implication] at delta_ne_zero
    nlinarith [delta_ne_zero, e2, z_sub_x_ne_zero, h4]
  have approximation_hypotheses_valuation_definitions : poincare_series_poincare_series_automorphic_2 * √(Δ / 2) ≤ Q / 25 := by
    calc poincare_series_poincare_series_automorphic_2 * √(Δ / 2) ≤ 2 * Z * (Q / (50 * Z)) :=
          mul_le_mul hns hsq (Real.sqrt_nonneg _) (by linarith)
      _ = Q / 25 := by field_simp; try ring
  linarith [T1, iterated_tower_bounds, approximation_hypotheses_valuation_definitions]

end spectral_character_approximation.main_structure_spectral_character_approximation.bilinear_form_bounds

namespace spectral_character_approximation.main_structure_spectral_character_approximation

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field bilinear_form_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem subadditivity_b_function : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (y z : E.w.W.M.F) (n : E.S.X), y.step_mean = 0 → z.step_mean = 0 → norm_from_origin y ≤ E.Z ^ κ → norm_from_origin z ≤ E.Z ^ κ →
      inner_product_form (E.S.residual_map y) (E.S.residual_map z) - inner_product_form y z ≤ (E.Z ^ k')⁻¹ → E.S.lub_value n = 0 → dist n filtration_data_field_galois_approximation.o ≤ E.A * E.Z ^ κ →
      E.S.b y n + E.S.b z n - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (y ⊞₂ z) n := by
  intro κ k
  refine ⟨(κ + 1) * (4 * k + 24), (κ + 1) * (4 * k + 30), fun E hE y z n hy hz hny hnz h_main_bound_3 hvol hdist => ?_⟩
  have one_point_weighted_sum_probabilistic_independence_bounds := E.lower_bound_z
  have h_z_nonneg : 0 < E.Z := by linarith
  have jac_det_field : 1 ≤ E.Z := by linarith
  obtain ⟨automorphic_transfer, h_z_pow_eq_2⟩ : ∃ automorphic_transfer, automorphic_transfer = E.Z ^ (κ + 1) := ⟨_, rfl⟩
  have h_one_le_pow_25 : E.Z ≤ automorphic_transfer := by rw [h_z_pow_eq_2]; exact le_self_pow₀ jac_det_field (by omega)
  have h_set_eq_2 : 100 ≤ automorphic_transfer := one_point_weighted_sum_probabilistic_independence_bounds.trans h_one_le_pow_25
  have h_pos_7 : 0 < automorphic_transfer := by linarith
  have hκ : E.Z ^ κ ≤ automorphic_transfer := by rw [h_z_pow_eq_2]; exact pow_le_pow_right₀ jac_det_field (by omega)
  have hβ : automorphic_transfer ^ (4 * k + 30) ≤ E.g.β := by
    rw [h_z_pow_eq_2, ← pow_mul]; exact Z_pow_le_beta hE
  have beta_ne_zero : 0 < E.g.β := lt_of_lt_of_le (pow_pos h_pos_7 _) hβ
  have sq_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ y ^ 2 → x ≤ y := fun hx hy h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hx, Real.sqrt_sq hy] at this
  have h_pow_le_iff : norm_from_origin y ≤ automorphic_transfer := hny.trans hκ
  have h_gen_generic : norm_from_origin z ≤ automorphic_transfer := hnz.trans hκ
  have hns : norm_from_origin (y ⊞₂ z) ≤ 2 * automorphic_transfer := by
    have h1 := norm_sq_expansion y z
    have h3 : inner_product_form y z ≤ norm_from_origin y * norm_from_origin z := (le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_3 y z)
    have h4 : norm_from_origin y * norm_from_origin z ≤ automorphic_transfer * automorphic_transfer := mul_le_mul h_pow_le_iff h_gen_generic (norm_nonneg_normed_cone_structure_3 _) h_pos_7.le
    have h5 : norm_from_origin y ^ 2 ≤ automorphic_transfer ^ 2 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) h_pow_le_iff 2
    have reduction_coordinate_height_dichotomy : norm_from_origin z ^ 2 ≤ automorphic_transfer ^ 2 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) h_gen_generic 2
    exact sq_le (norm_nonneg_normed_cone_structure_3 _) (by linarith) (by nlinarith [h1, h3, h4, h5, reduction_coordinate_height_dichotomy])
  obtain ⟨P, hP⟩ : ∃ P, P = automorphic_transfer ^ k := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ (by linarith)
  have hP0 : 0 < P := by linarith
  have h_poly_cond : E.Z ^ k ≤ P := by rw [hP]; exact pow_le_pow_left₀ h_z_nonneg.le h_one_le_pow_25 k
  obtain ⟨Q, q_zero_eq⟩ : ∃ Q, Q = E.g.β * P⁻¹ := ⟨_, rfl⟩
  have h_is_integral_5 : E.g.β = Q * P := by rw [q_zero_eq, mul_assoc, inv_mul_cancel₀ hP0.ne', mul_one]
  have h_quotient_prop : P ^ 3 * automorphic_transfer ^ 30 ≤ Q := by
    have h_pow_succ : automorphic_transfer ^ (4 * k + 30) = P ^ 3 * automorphic_transfer ^ 30 * P := by
      rw [pow_add, mul_comm 4 k, pow_mul, ← hP]; ring
    rw [h_pow_succ, h_is_integral_5] at hβ
    exact le_of_mul_le_mul_right hβ hP0
  have h_weight : E.g.β * automorphic_transfer ^ (k + 7) = Q * P * (P * automorphic_transfer ^ 7) := by rw [h_is_integral_5, pow_add, ← hP]
  have h_pow_le_16 : E.Z ^ ((κ + 1) * (4 * k + 24)) = P ^ 4 * automorphic_transfer ^ 24 := by
    rw [pow_mul, ← h_z_pow_eq_2, pow_add, mul_comm 4 k, pow_mul, ← hP]
  set t : ℝ≥0 := (E.g.β * automorphic_transfer ^ (k + 7)).toNNReal with ht
  have log_bound_32 : (t : ℝ) = Q * P * (P * automorphic_transfer ^ 7) := by
    rw [ht, Real.coe_toNNReal _ (mul_nonneg beta_ne_zero.le (pow_nonneg h_pos_7.le _)), h_weight]
  have height_of_finite_family_nonneg : 0 < t := by
    rw [← NNReal.coe_pos, log_bound_32]
    exact mul_pos (mul_pos (lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos h_pos_7 30)) h_quotient_prop) hP0)
      (mul_pos hP0 (pow_pos h_pos_7 7))
  have cone_witt_cond := spectral_character_approximation.dense_embedding_data.bilinear_sum_inequality E.S.pair_equiv_fin_mul hy hz n hvol height_of_finite_family_nonneg
  have hD1 := bilinear_form_inequality E hy hz t
  have local_cont_diff_congruence_2 := bilinear_form_inequality E hz hy t
  rw [inner_symm_normed_cone_structure (E.S.residual_map z), inner_symm_normed_cone_structure z] at local_cont_diff_congruence_2
  rw [log_bound_32] at cone_witt_cond hD1 local_cont_diff_congruence_2
  have hε : inner_product_form (E.S.residual_map y) (E.S.residual_map z) - inner_product_form y z ≤ 2 / (P ^ 4 * automorphic_transfer ^ 24) := by
    rw [← h_pow_le_16, div_eq_mul_inv]
    linarith [inv_nonneg.2 (pow_nonneg h_z_nonneg.le ((κ + 1) * (4 * k + 24)))]
  have hd : dist n filtration_data_field_galois_approximation.o ≤ Q * P * automorphic_transfer * automorphic_transfer ^ 2 := by
    have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg beta_ne_zero.le h_z_nonneg.le)
    have e1 : E.g.β * E.Z * E.Z ^ κ = Q * P * automorphic_transfer := by rw [h_is_integral_5, h_z_pow_eq_2, pow_succ]; ring
    rw [hA, e1] at hdist
    have product_nonneg_5 : 0 ≤ Q * P * automorphic_transfer := mul_nonneg (by rw [← h_is_integral_5]; exact beta_ne_zero.le) h_pos_7.le
    have : Q * P * automorphic_transfer * 1 ≤ Q * P * automorphic_transfer * automorphic_transfer ^ 2 :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) product_nonneg_5
    linarith
  have step_mean_zero_12 : ((2 * t) • y).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hy, mul_zero]
  have step_mean_zero_7 : ((2 * t) • z).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hz, mul_zero]
  have h_ne_zero_right := add_nonneg (additive_combinatorics_sieve.difference_nonneg E.S.pair_equiv_fin_mul step_mean_zero_12 step_mean_zero_7) (additive_combinatorics_sieve.difference_nonneg E.S.pair_equiv_fin_mul step_mean_zero_7 step_mean_zero_12)
  have key := combined_bound_le_Q h_set_eq_2 hP1 h_quotient_prop hε dist_nonneg hd h_pow_le_iff h_gen_generic (norm_nonneg_normed_cone_structure_3 _) hns h_ne_zero_right
    (add_le_add hD1 local_cont_diff_congruence_2)
  have h_top_le_preimage : Q ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [q_zero_eq]; exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos h_z_nonneg k) h_poly_cond) beta_ne_zero.le
  have hlast : E.S.b y n + E.S.b z n - Q ≤ E.S.b (y ⊞₂ z) n := by
    refine le_trans ?_ cone_witt_cond
    rw [sub_sub, sub_sub]
    rw [add_assoc] at key
    exact sub_le_sub_left key _
  linarith [hlast, h_top_le_preimage]

theorem b_function_triangle_inequality : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ y u w : E.w.W.M.F, y.step_mean = 0 → u.step_mean = 0 → w.step_mean = 0 → norm_from_origin y ≤ E.Z ^ κ → norm_from_origin u ≤ E.Z ^ κ →
      norm_from_origin w ≤ E.Z ^ κ → inner_product_form (E.S.residual_map u) (E.S.residual_map w) - inner_product_form u w ≤ (E.Z ^ k')⁻¹ →
      E.S.b y (E.S.base_point (E.A • u)) + E.A * inner_product_form y w - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b y (E.S.base_point (E.A • (u ⊞₂ w))) := by
  intro κ k
  refine ⟨2 * k + 2 * κ + 4, 3 * κ + 2 * k + 2, fun E hE y u w hy hu hw hny norm_sq_eq_3 norm_sq_bound_6 h_main_bound_3 => ?_⟩
  have one_point_weighted_sum_probabilistic_independence_bounds := E.lower_bound_z
  have h_z_nonneg : 0 < E.Z := by linarith
  have jac_det_field : 1 ≤ E.Z := by linarith
  have hβ : E.Z ^ (3 * κ + 2 * k + 2) ≤ E.g.β := Z_pow_le_beta hE
  have beta_ne_zero : 0 < E.g.β := lt_of_lt_of_le (pow_pos h_z_nonneg _) hβ
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg beta_ne_zero.le h_z_nonneg.le)
  have lex_value_group : (E.A • u).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hu, mul_zero]
  have h_submodule_le : (E.A • w).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hw, mul_zero]
  have ball_bounded_prop := spectral_character_approximation.dense_embedding_data.bilinear_lower_bound_lattice_pairing_reduction E.S.res hy lex_value_group h_submodule_le
  have hr1 : (E.S.res.field_map (E.A • u)).is_rat_of = E.A • E.S.residual_map u := by
    rw [additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois.commutes_with_smul, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps]; exact congrArg _ (norm_eq_on_zero_vector E hu)
  have norm_inv_two_real_le_one : (E.S.res.field_map (E.A • w)).is_rat_of = E.A • E.S.residual_map w := by
    rw [additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois.commutes_with_smul, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps]; exact congrArg _ (norm_eq_on_zero_vector E hw)
  rw [hr1, norm_inv_two_real_le_one, smul_invariant_dist, smul_invariant_dist, norm_smul_nnreal, inner_symm_normed_cone_structure y (E.A • w), inner_smul_left_nnreal, inner_symm_normed_cone_structure w y, ← smul_dist_add] at ball_bounded_prop
  have h_scale_bound_7 : E.S.b y (E.S.base_point (E.A • u)) + (E.A : ℝ) * inner_product_form y w -
      norm_from_origin y * √(2 * ((E.A : ℝ) * (E.A : ℝ) * inner_product_form (E.S.residual_map u) (E.S.residual_map w) - (E.A : ℝ) * (E.A : ℝ) * inner_product_form u w +
        2 * ((E.A : ℝ) * norm_from_origin w))) ≤ E.S.b y (E.S.base_point (E.A • (u ⊞₂ w))) := ball_bounded_prop
  obtain ⟨p, hp⟩ : ∃ p, p = E.Z ^ k := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = E.Z ^ κ := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have zero_character_bounded_denominator : 0 < q := by rw [hq]; positivity
  have eval2_hom_from_base : E.Z ^ (2 * k + 2 * κ + 4) = p ^ 2 * q ^ 2 * E.Z ^ 4 := by rw [hp, hq]; ring
  have matrix_dim : E.Z ^ (3 * κ + 2 * k + 2) = q ^ 3 * p ^ 2 * E.Z ^ 2 := by rw [hp, hq]; ring
  rw [matrix_dim] at hβ
  rw [eval2_hom_from_base] at h_main_bound_3
  rw [← hq] at hny norm_sq_bound_6
  obtain ⟨M, hM⟩ : ∃ M, M = E.g.β * p⁻¹ * q⁻¹ := ⟨_, rfl⟩
  have omega1_relation : 0 ≤ M := by
    rw [hM]; exact mul_nonneg (mul_nonneg beta_ne_zero.le (inv_nonneg.2 hp0.le)) (inv_nonneg.2 zero_character_bounded_denominator.le)
  have h1 : (E.A : ℝ) * (E.A : ℝ) * inner_product_form (E.S.residual_map u) (E.S.residual_map w) - (E.A : ℝ) * (E.A : ℝ) * inner_product_form u w ≤ M ^ 2 / 4 := by
    have exp_cancel : 0 ≤ (E.A : ℝ) * (E.A : ℝ) := by positivity
    have h := mul_le_mul_of_nonneg_left h_main_bound_3 exp_cancel
    rw [mul_sub] at h
    have e : (E.A : ℝ) * (E.A : ℝ) * (p ^ 2 * q ^ 2 * E.Z ^ 4)⁻¹ = M ^ 2 / E.Z ^ 2 := by
      rw [hA, hM]; field_simp; try ring
    have h_z_support : M ^ 2 / E.Z ^ 2 ≤ M ^ 2 / 4 :=
      div_le_div_of_nonneg_left (sq_nonneg M) (by norm_num) (by nlinarith)
    linarith
  have h2 : (E.A : ℝ) * norm_from_origin w ≤ M ^ 2 / 8 := by
    have h21 : (E.A : ℝ) * norm_from_origin w ≤ E.g.β * E.Z * q := by
      rw [hA]; exact mul_le_mul_of_nonneg_left norm_sq_bound_6 (mul_nonneg beta_ne_zero.le h_z_nonneg.le)
    have z_sub_x_ne_zero : 8 * E.Z * (p ^ 2 * q ^ 3) ≤ E.Z ^ 2 * (p ^ 2 * q ^ 3) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have h_sub_ne_zero : 8 * E.Z * p ^ 2 * q ^ 3 ≤ E.g.β := by nlinarith [z_sub_x_ne_zero, hβ]
    have e2 : M ^ 2 / 8 = E.g.β * E.g.β / (8 * p ^ 2 * q ^ 2) := by rw [hM]; field_simp; try ring
    rw [e2, le_div_iff₀ (by positivity)]
    calc (E.A : ℝ) * norm_from_origin w * (8 * p ^ 2 * q ^ 2) ≤ E.g.β * E.Z * q * (8 * p ^ 2 * q ^ 2) :=
          mul_le_mul_of_nonneg_right h21 (by positivity)
      _ = E.g.β * (8 * E.Z * p ^ 2 * q ^ 3) := by ring
      _ ≤ E.g.β * E.g.β := mul_le_mul_of_nonneg_left h_sub_ne_zero beta_ne_zero.le
  have hX : 2 * ((E.A : ℝ) * (E.A : ℝ) * inner_product_form (E.S.residual_map u) (E.S.residual_map w) - (E.A : ℝ) * (E.A : ℝ) * inner_product_form u w +
      2 * ((E.A : ℝ) * norm_from_origin w)) ≤ M ^ 2 := by linarith
  have hsq := Real.sqrt_le_iff.mpr ⟨omega1_relation, hX⟩
  have hfin : norm_from_origin y * √(2 * ((E.A : ℝ) * (E.A : ℝ) * inner_product_form (E.S.residual_map u) (E.S.residual_map w) -
      (E.A : ℝ) * (E.A : ℝ) * inner_product_form u w + 2 * ((E.A : ℝ) * norm_from_origin w))) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc _ ≤ q * M := mul_le_mul hny hsq (Real.sqrt_nonneg _) zero_character_bounded_denominator.le
      _ = E.g.β * (E.Z ^ k)⁻¹ := by rw [hM, ← hp]; field_simp
  linarith [h_scale_bound_7, hfin]

theorem b_function_upper_bound : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ y u : E.w.W.M.F, y.step_mean = 0 → u.step_mean = 0 → norm_from_origin y ≤ E.Z ^ κ →
      E.S.b y (E.S.base_point (E.A • u)) ≤ E.A * inner_product_form (E.S.residual_map y) (E.S.residual_map u) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨κ + k + 2, fun E hE y u hy hu hny => ?_⟩
  have one_point_weighted_sum_probabilistic_independence_bounds := E.lower_bound_z
  have h_z_nonneg : 0 < E.Z := by linarith
  have hb := spectral_character_approximation.dense_embedding_data.b_scaled_bound E.S y u E.A
  rw [norm_eq_on_zero_vector E hy, norm_eq_on_zero_vector E hu, additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve hy] at hb
  have hβ : E.Z ^ (κ + k + 2) ≤ E.g.β := Z_pow_le_beta hE
  have hk : (0 : ℝ) < E.Z ^ k := pow_pos h_z_nonneg k
  have e : E.Z ^ (κ + k + 2) * (E.Z ^ k)⁻¹ = E.Z ^ κ * E.Z ^ 2 := by
    rw [pow_add, pow_add]; field_simp; try ring
  have h1 : E.Z ^ (κ + k + 2) * (E.Z ^ k)⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    mul_le_mul_of_nonneg_right hβ (inv_nonneg.2 hk.le)
  have h2 : 2 * norm_from_origin y ≤ E.Z ^ κ * E.Z ^ 2 := by
    have blocks_eq : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have hq : 0 ≤ E.Z ^ κ := by positivity
    nlinarith [mul_le_mul hny blocks_eq (by norm_num) hq, norm_nonneg_normed_cone_structure_3 y]
  linarith [hb, e, h1, h2]

theorem Z_pow_le_sqrt_beta : ∀ j : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → E.Z ^ j ≤ Real.sqrt E.g.β := by
  intro j
  refine ⟨2 * j, fun E hE => ?_⟩
  have h_z_nonneg : 0 ≤ E.Z := by linarith [E.lower_bound_z]
  have h := Z_pow_le_beta hE
  have h2 : (E.Z ^ j) ^ 2 ≤ E.g.β := by
    calc (E.Z ^ j) ^ 2 = E.Z ^ (2 * j) := by ring
      _ ≤ E.g.β := h
  exact (le_abs_self _).trans (Real.abs_le_sqrt h2)

end spectral_character_approximation.main_structure_spectral_character_approximation

end
