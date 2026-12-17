module

public import Proofs.spectral_approximation_main
public import Proofs.energy_residual_bounds
public import Proofs.bilinear_distance_bounds
public import Proofs.equivariant_lattice_pairing
public import Proofs.reduction_distance_bounds
public import Proofs.reduction_map_commutes
public import Proofs.bilinear_form_lipschitz_bounds
public import Proofs.lattice_step_functions
public import Proofs.normed_cone_structure
public import Proofs.inner_product_identities

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_existence_and_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem bilinear_form_inequality (E : main_structure_spectral_character_approximation L) {y z : E.w.W.M.F} (hy : y.step_mean = 0) (hz : z.step_mean = 0) (t : ℝ≥0) :
    additive_combinatorics_sieve.negative_inner_sum E.S.pair_equiv_fin_mul ((2 * t) • y) ((2 * t) • z) ≤
      (2 * (t : ℝ)) ^ 2 * (inner_product_form (E.S.residual_map y) (E.S.residual_map z) - inner_product_form y z) + 2 * (2 * (t : ℝ)) * norm_from_origin y := by
  have hb := spectral_character_approximation.dense_embedding_data.b_scaled_bound E.S ((2 * t) • y) z (2 * t)
  have h_main_bound_3 : (E.S.residual_map ((2 * t) • y)).is_rat_of = (2 * t) • E.S.residual_map y := by
    show (E.S.res.field_map ((2 * t) • y)).is_rat_of = (2 * t) • E.S.res.field_map y
    rw [additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois.commutes_with_smul, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, ← additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois.lift_proj_commutes, additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve hy]
  have coeff_complex_height_bound : (E.S.residual_map z).is_rat_of = E.S.residual_map z := by
    show (E.S.res.field_map z).is_rat_of = E.S.res.field_map z
    rw [← additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois.lift_proj_commutes, additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve hz]
  have hyc : norm_from_origin ((2 * t) • y).is_rat_of = ((2 * t : ℝ≥0) : ℝ) * norm_from_origin y := by
    rw [step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve hy, norm_smul_nnreal]
  rw [h_main_bound_3, coeff_complex_height_bound, inner_smul_left_nnreal, hyc] at hb
  have e : additive_combinatorics_sieve.negative_inner_sum E.S.pair_equiv_fin_mul ((2 * t) • y) ((2 * t) • z) =
      E.S.b ((2 * t) • y) (E.S.base_point ((2 * t) • z)) - ((2 * t : ℝ≥0) : ℝ) * ((2 * t : ℝ≥0) : ℝ) * inner_product_form y z := by
    unfold additive_combinatorics_sieve.negative_inner_sum
    rw [smul_invariant_dist]
    try rfl
  rw [e]
  push_cast at hb ⊢
  nlinarith [hb]

theorem ratio_bound_d_over_qpZ {Z P Q d : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ Z) (hP1 : 1 ≤ P) (h_log_height_nonneg_2 : 0 < Q) (moller_character_formula : 0 ≤ d)
    (hd : d ≤ Q * P * Z * Z ^ 2) : d ^ 2 / (2 * (Q * P * (P * Z ^ 7))) ≤ Q / 100 := by
  have h_z_nonneg : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have height_of_finite_family_nonneg : 0 < Q * P * (P * Z ^ 7) := mul_pos (mul_pos h_log_height_nonneg_2 hP0) (mul_pos hP0 (pow_pos h_z_nonneg 7))
  rw [div_le_iff₀ (by linarith)]
  have modular_difference_expression_derivative : d ^ 2 ≤ (Q * P * Z * Z ^ 2) ^ 2 := pow_le_pow_left₀ moller_character_formula hd 2
  have hh : 0 ≤ Q ^ 2 * P ^ 2 * Z ^ 6 * (Z / 50 - 1) := mul_nonneg (by positivity) (by linarith)
  linarith [modular_difference_expression_derivative, hh]

theorem delta_upper_bound_approximation_existence_and_bounds {Z P Q ε ny nz Δ : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ Z) (hP1 : 1 ≤ P) (h_log_height_nonneg_2 : 0 < Q)
    (hε : ε ≤ 2 / (P ^ 4 * Z ^ 24)) (hny : ny ≤ Z) (hnz : nz ≤ Z)
    (hΔ : Δ ≤ (2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * ny +
      ((2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε + 2 * (2 * (Q * P * (P * Z ^ 7))) * nz)) :
    Δ ≤ 16 * (Q ^ 2 / Z ^ 10) + 8 * (Q * P ^ 2 * Z ^ 8) := by
  have h_z_nonneg : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have hZ' : Z ≠ 0 := h_z_nonneg.ne'
  have hP' : P ≠ 0 := hP0.ne'
  have height_of_finite_family_nonneg : 0 < Q * P * (P * Z ^ 7) := mul_pos (mul_pos h_log_height_nonneg_2 hP0) (mul_pos hP0 (pow_pos h_z_nonneg 7))
  have h1 : (2 * (Q * P * (P * Z ^ 7))) ^ 2 * ε ≤ (2 * (Q * P * (P * Z ^ 7))) ^ 2 * (2 / (P ^ 4 * Z ^ 24)) :=
    mul_le_mul_of_nonneg_left hε (by positivity)
  have h2 : 2 * (2 * (Q * P * (P * Z ^ 7))) * ny ≤ 2 * (2 * (Q * P * (P * Z ^ 7))) * Z :=
    mul_le_mul_of_nonneg_left hny (by linarith)
  have h3 : 2 * (2 * (Q * P * (P * Z ^ 7))) * nz ≤ 2 * (2 * (Q * P * (P * Z ^ 7))) * Z :=
    mul_le_mul_of_nonneg_left hnz (by linarith)
  have e1 : (2 * (Q * P * (P * Z ^ 7))) ^ 2 * (2 / (P ^ 4 * Z ^ 24)) = 8 * (Q ^ 2 / Z ^ 10) := by
    field_simp; ring
  have e2 : 2 * (2 * (Q * P * (P * Z ^ 7))) * Z = 4 * (Q * P ^ 2 * Z ^ 8) := by ring
  rw [e1] at h1
  rw [e2] at h2 h3
  linarith [h1, h2, h3, hΔ]

theorem delta_over_qpZ7_bound {Z P Q Δ : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ Z) (hP1 : 1 ≤ P) (hQ : P ^ 3 * Z ^ 30 ≤ Q)
    (hΔ : Δ ≤ 16 * (Q ^ 2 / Z ^ 10) + 8 * (Q * P ^ 2 * Z ^ 8)) : Δ / (4 * (Q * P * (P * Z ^ 7))) ≤ Q / 50 := by
  have h_z_nonneg : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have h_log_height_nonneg_2 : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos h_z_nonneg 30)) hQ
  have height_of_finite_family_nonneg : 0 < Q * P * (P * Z ^ 7) := mul_pos (mul_pos h_log_height_nonneg_2 hP0) (mul_pos hP0 (pow_pos h_z_nonneg 7))
  have z_lower_bound : 1600 ≤ Z ^ 10 := by
    have := pow_le_pow_left₀ (by norm_num) one_point_weighted_sum_probabilistic_independence_bounds 10; norm_num at this; linarith
  have z_pow_lower : 200 ≤ Z ^ 29 := by
    have := pow_le_pow_left₀ (by norm_num) one_point_weighted_sum_probabilistic_independence_bounds 29; norm_num at this; linarith
  have h_theta : 1 ≤ P ^ 3 := one_le_pow₀ hP1
  have h_poly_cond : 1 ≤ P ^ 2 * Z ^ 7 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) (one_le_pow₀ (by linarith))
  have h_weighted_eq_2 : 200 * Z ≤ Q := by
    have ha : 1 * Z ^ 30 ≤ P ^ 3 * Z ^ 30 := mul_le_mul_of_nonneg_right h_theta (pow_nonneg h_z_nonneg.le 30)
    have hb : Z * 200 ≤ Z * Z ^ 29 := mul_le_mul_of_nonneg_left z_pow_lower h_z_nonneg.le
    have e : Z * Z ^ 29 = Z ^ 30 := by ring
    linarith
  rw [div_le_iff₀ (by linarith)]
  have pow_k_eq_16 : 16 * (Q ^ 2 / Z ^ 10) ≤ Q ^ 2 / 100 := by
    have := div_le_div_of_nonneg_left (sq_nonneg Q) (by norm_num : (0 : ℝ) < 1600) z_lower_bound
    linarith
  have hA : Q ^ 2 / 100 ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
    have h := mul_le_mul_of_nonneg_left h_poly_cond (sq_nonneg Q)
    have := sq_nonneg Q
    have e : Q ^ 2 * (P ^ 2 * Z ^ 7) = Q ^ 2 * P ^ 2 * Z ^ 7 := by ring
    linarith
  have hB : 8 * (Q * P ^ 2 * Z ^ 8) ≤ 2 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by
    have h0 : 0 ≤ Q * P ^ 2 * Z ^ 7 := by positivity
    have h := mul_nonneg h0 (sub_nonneg.2 h_weighted_eq_2)
    have e : Q * P ^ 2 * Z ^ 7 * (Q - 200 * Z) = Q ^ 2 * P ^ 2 * Z ^ 7 - 200 * (Q * P ^ 2 * Z ^ 8) := by ring
    linarith
  have eval_rename_sum_inr_eq_aeval_map : Q / 50 * (4 * (Q * P * (P * Z ^ 7))) = 4 / 50 * (Q ^ 2 * P ^ 2 * Z ^ 7) := by ring
  rw [eval_rename_sum_inr_eq_aeval_map]
  linarith

theorem sqrt_delta_times_n_bound {Z P Q Δ poincare_series_poincare_series_automorphic_2 : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ Z) (hP1 : 1 ≤ P) (hQ : P ^ 3 * Z ^ 30 ≤ Q)
    (hΔ : Δ ≤ 16 * (Q ^ 2 / Z ^ 10) + 8 * (Q * P ^ 2 * Z ^ 8)) (hns : poincare_series_poincare_series_automorphic_2 ≤ 2 * Z) :
    poincare_series_poincare_series_automorphic_2 * √(Δ / 2) ≤ Q / 25 := by
  have h_z_nonneg : 0 < Z := by linarith
  have hP0 : 0 < P := by linarith
  have hZ' : Z ≠ 0 := h_z_nonneg.ne'
  have h_log_height_nonneg_2 : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos h_z_nonneg 30)) hQ
  have h_z_pow_bound_3 : 40000 ≤ Z ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num) one_point_weighted_sum_probabilistic_independence_bounds 8; norm_num at this; linarith
  have h_z_pow_lower_bound : 20000 ≤ Z ^ 20 := by
    have := pow_le_pow_left₀ (by norm_num) one_point_weighted_sum_probabilistic_independence_bounds 20; norm_num at this; linarith
  have h_theta : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
  have card_lower_bound_5 : 20000 * P ^ 2 * Z ^ 10 ≤ Q := by
    have ha : P ^ 2 * Z ^ 30 ≤ P ^ 3 * Z ^ 30 := mul_le_mul_of_nonneg_right h_theta (pow_nonneg h_z_nonneg.le 30)
    have hb : P ^ 2 * Z ^ 10 * 20000 ≤ P ^ 2 * Z ^ 10 * Z ^ 20 :=
      mul_le_mul_of_nonneg_left h_z_pow_lower_bound (by positivity)
    have e : P ^ 2 * Z ^ 10 * Z ^ 20 = P ^ 2 * Z ^ 30 := by ring
    linarith
  have hsq : √(Δ / 2) ≤ Q / (50 * Z) := by
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg h_log_height_nonneg_2.le (by linarith), ?_⟩
    have z_sub_x_ne_zero : 8 * (Q ^ 2 / Z ^ 10) ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      have hz : 40000 * Z ^ 2 ≤ Z ^ 10 := by
        have := mul_le_mul_of_nonneg_left h_z_pow_bound_3 (sq_nonneg Z)
        have e : Z ^ 2 * Z ^ 8 = Z ^ 10 := by ring
        linarith
      have := div_le_div_of_nonneg_left (sq_nonneg Q) (by positivity : (0 : ℝ) < 40000 * Z ^ 2) hz
      have e : 8 * (Q ^ 2 / (40000 * Z ^ 2)) = Q ^ 2 / (5000 * Z ^ 2) := by ring
      linarith
    have h4 : 4 * (Q * P ^ 2 * Z ^ 8) ≤ Q ^ 2 / (5000 * Z ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hh : 0 ≤ Q * (Q - 20000 * P ^ 2 * Z ^ 10) := mul_nonneg h_log_height_nonneg_2.le (by linarith)
      have e : Q * (Q - 20000 * P ^ 2 * Z ^ 10) = Q ^ 2 - 20000 * (Q * P ^ 2 * Z ^ 10) := by ring
      have e' : 4 * (Q * P ^ 2 * Z ^ 8) * (5000 * Z ^ 2) = 20000 * (Q * P ^ 2 * Z ^ 10) := by ring
      linarith
    have bounded_rational_projection_from_linear_map : (Q / (50 * Z)) ^ 2 = 2 * (Q ^ 2 / (5000 * Z ^ 2)) := by field_simp; ring
    rw [bounded_rational_projection_from_linear_map]
    linarith
  calc poincare_series_poincare_series_automorphic_2 * √(Δ / 2) ≤ 2 * Z * (Q / (50 * Z)) :=
        mul_le_mul hns hsq (Real.sqrt_nonneg _) (by linarith)
    _ = Q / 25 := by field_simp; ring

theorem subadditivity_of_bilinear_form_approximation_existence_and_bounds : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m q : ℕ) [NeZero q] (a b : bounded_measurable_function L) (X : product_finite_type → vec_mod_q E.w.D q) (n : E.S.X), E.parameter_size_constraints_complexity_degree_bounds m a q → E.parameter_size_constraints_complexity_degree_bounds m b q →
      uniform_random_variable X → automorphism_family_distance m a b = 0 → inner_product_form (E.eval_S a q X) (E.eval_S b q X) ≤ (E.Z ^ k')⁻¹ → E.S.lub_value n = 0 →
      dist n filtration_data_field_galois_approximation.o ≤ E.A * E.Z ^ 2 →
      E.S.b (E.ℛ.sieve_map_definition a q X) n + E.S.b (E.ℛ.sieve_map_definition b q X) n - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.sieve_map_definition a q X ⊞₂ E.ℛ.sieve_map_definition b q X) n := by
  intro k
  obtain ⟨c₀, hc₀⟩ := exists_uniform_residual_bound (L := L)
  refine ⟨4 * k + 24, max c₀ (4 * k + 30), fun E hE m q _ a b X n ha hb hX gram_det_result h_main_bound_3 hvol hdist => ?_⟩
  have h_disjoint_surj_4 : E.valid_encoding_structure_conditional_midpoint_protocol c₀ := hE.mono (le_max_left _ _)
  have hcR : 4 * k + 30 ≤ E.nat_matrix_to_real := (le_max_right _ _).trans hE.1
  have one_point_weighted_sum_probabilistic_independence_bounds := E.lower_bound_z
  have h_z_nonneg : 0 < E.Z := by linarith
  have jac_det_field : 1 ≤ E.Z := by linarith
  have hZT : E.Z ^ (4 * k + 30) ≤ E.sc.T :=
    (pow_le_pow_right₀ jac_det_field (le_max_right c₀ (4 * k + 30))).trans hE.2.1
  have analytic_approx : 1 ≤ E.sc.T := (one_le_pow₀ jac_det_field).trans hZT
  have valuation_subring_integral : 0 < E.sc.T := by linarith
  have h_bound_122 : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := E.beta_T_bounds.1.2.2.2.1
  have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
  have hβ : E.Z ^ (4 * k + 30) ≤ E.g.β := hZT.trans ((le_self_pow₀ analytic_approx (by omega)).trans h_bound_122)
  have beta_ne_zero : 0 < E.g.β := lt_of_lt_of_le (pow_pos h_z_nonneg _) hβ
  have hmem : ∀ {a' : bounded_measurable_function L}, E.parameter_size_constraints_complexity_degree_bounds m a' q → (E.ℛ.sieve_map_definition a' q X, E.ℛ.sieve_map_definition a' q X) ∈ pair_set_spectral_character_approximation E.ℛ E.g :=
    fun hF => ⟨m, q, inferInstance, _, _, X, hF.1, hF.2.1, hF.2.2.2.1, hF.2.2.2.1, hF.2.2.2.2, hX, rfl⟩
  have integrality_result : (E.ℛ.sieve_map_definition a q X).step_mean = 0 := (E.indep.size _ _ (hmem ha)).1.1
  have obtain_decomp : (E.ℛ.sieve_map_definition b q X).step_mean = 0 := (E.indep.size _ _ (hmem hb)).1.1
  have sq_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ y ^ 2 → x ≤ y := fun hx hy h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hx, Real.sqrt_sq hy] at this
  have h_red : ∀ {a' : bounded_measurable_function L}, E.parameter_size_constraints_complexity_degree_bounds m a' q → norm_from_origin (E.ℛ.sieve_map_definition a' q X) ≤ E.Z := fun hF =>
    sq_le (norm_nonneg_normed_cone_structure_3 _) h_z_nonneg.le (hc₀ E h_disjoint_surj_4 m q _ X hF hX)
  have hypotheses_imply_all_satisfying : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a := ⟨ha.1, ha.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, ha.2.2.2.1⟩
  have product_valuation_bound_relation_valuation_construction : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m b := ⟨hb.1, hb.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, hb.2.2.2.1⟩
  have hip := sieve_data_structure_spectral_character_approximation.resultant_difference_bound E.ℛ (by omega) (by omega) hypotheses_imply_all_satisfying product_valuation_bound_relation_valuation_construction ha.2.2.2.2 hX
  rw [gram_det_result, sub_zero] at hip
  have h_ramification_tower : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (4 * k + 24))⁻¹ := by
    have hT' : E.sc.T ≠ 0 := valuation_subring_integral.ne'
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (pow_nonneg valuation_subring_integral.le 2)
      _ ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos valuation_subring_integral 3) (pow_le_pow_right₀ analytic_approx (by omega)))
            (pow_nonneg valuation_subring_integral.le 2)
      _ = E.sc.T⁻¹ := by field_simp; try ring
      _ ≤ (E.Z ^ (4 * k + 30))⁻¹ := inv_anti₀ (pow_pos h_z_nonneg _) hZT
      _ ≤ (E.Z ^ (4 * k + 24))⁻¹ := inv_anti₀ (pow_pos h_z_nonneg _) (pow_le_pow_right₀ jac_det_field (by omega))
  have h_diag_product : (E.Z ^ (4 * k + 24))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ jac_det_field)
  have inner_product_bound_4 : |inner_product_form (E.ℛ.sieve_map_definition a q X) (E.ℛ.sieve_map_definition b q X)| ≤ (E.Z ^ (4 * k + 24))⁻¹ := hip.trans h_ramification_tower
  have hny := h_red ha
  have hnz := h_red hb
  have hns : norm_from_origin (E.ℛ.sieve_map_definition a q X ⊞₂ E.ℛ.sieve_map_definition b q X) ≤ 2 * E.Z := by
    have h1 := norm_sq_expansion (E.ℛ.sieve_map_definition a q X) (E.ℛ.sieve_map_definition b q X)
    have h0 := norm_nonneg_normed_cone_structure_3 (E.ℛ.sieve_map_definition a q X ⊞₂ E.ℛ.sieve_map_definition b q X)
    have h2 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) hny 2
    have h3 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) hnz 2
    have h4 := (le_abs_self _).trans (inner_product_bound_4.trans h_diag_product)
    exact sq_le h0 (by linarith) (by nlinarith)
  obtain ⟨P, hP⟩ : ∃ P, P = E.Z ^ k := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hP]; exact one_le_pow₀ jac_det_field
  have hP0 : 0 < P := by linarith
  obtain ⟨Q, q_zero_eq⟩ : ∃ Q, Q = E.g.β * P⁻¹ := ⟨_, rfl⟩
  have h_is_integral_5 : E.g.β = Q * P := by rw [q_zero_eq, mul_assoc, inv_mul_cancel₀ hP0.ne', mul_one]
  have h_quotient_prop : P ^ 3 * E.Z ^ 30 ≤ Q := by
    have h_pow_succ : E.Z ^ (4 * k + 30) = P ^ 3 * E.Z ^ 30 * P := by
      rw [pow_add, mul_comm 4 k, pow_mul, ← hP]; ring
    rw [h_pow_succ, h_is_integral_5] at hβ
    exact le_of_mul_le_mul_right hβ hP0
  have h_weight : E.g.β * E.Z ^ (k + 7) = Q * P * (P * E.Z ^ 7) := by rw [h_is_integral_5, pow_add, ← hP]
  have h_pow_le_16 : E.Z ^ (4 * k + 24) = P ^ 4 * E.Z ^ 24 := by rw [pow_add, mul_comm 4 k, pow_mul, ← hP]
  set t : ℝ≥0 := (E.g.β * E.Z ^ (k + 7)).toNNReal with ht
  have log_bound_32 : (t : ℝ) = Q * P * (P * E.Z ^ 7) := by
    rw [ht, Real.coe_toNNReal _ (mul_nonneg beta_ne_zero.le (pow_nonneg h_z_nonneg.le _)), h_weight]
  have height_of_finite_family_nonneg : 0 < t := by
    rw [← NNReal.coe_pos, log_bound_32]
    exact mul_pos (mul_pos (lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos h_z_nonneg 30)) h_quotient_prop) hP0)
      (mul_pos hP0 (pow_pos h_z_nonneg 7))
  have cone_witt_cond := spectral_character_approximation.dense_embedding_data.bilinear_sum_inequality E.S.pair_equiv_fin_mul integrality_result obtain_decomp n hvol height_of_finite_family_nonneg
  have hD1 := bilinear_form_inequality E integrality_result obtain_decomp t
  have local_cont_diff_congruence_2 := bilinear_form_inequality E obtain_decomp integrality_result t
  rw [inner_symm_normed_cone_structure (E.S.residual_map (E.ℛ.sieve_map_definition b q X)), inner_symm_normed_cone_structure (E.ℛ.sieve_map_definition b q X)] at local_cont_diff_congruence_2
  try push_cast at cone_witt_cond
  rw [log_bound_32] at cone_witt_cond hD1 local_cont_diff_congruence_2
  have inner_prod_bound_4 : inner_product_form (E.S.residual_map (E.ℛ.sieve_map_definition a q X)) (E.S.residual_map (E.ℛ.sieve_map_definition b q X)) ≤ (E.Z ^ (4 * k + 24))⁻¹ := h_main_bound_3
  have hε : inner_product_form (E.S.residual_map (E.ℛ.sieve_map_definition a q X)) (E.S.residual_map (E.ℛ.sieve_map_definition b q X)) - inner_product_form (E.ℛ.sieve_map_definition a q X) (E.ℛ.sieve_map_definition b q X) ≤
      2 / (P ^ 4 * E.Z ^ 24) := by
    rw [← h_pow_le_16, div_eq_mul_inv]
    linarith [neg_abs_le (inner_product_form (E.ℛ.sieve_map_definition a q X) (E.ℛ.sieve_map_definition b q X))]
  have hd : dist n filtration_data_field_galois_approximation.o ≤ Q * P * E.Z * E.Z ^ 2 := by
    have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg beta_ne_zero.le h_z_nonneg.le)
    rw [hA, h_is_integral_5] at hdist
    exact hdist
  have step_mean_zero_12 : ((2 * t) • E.ℛ.sieve_map_definition a q X).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, integrality_result, mul_zero]
  have step_mean_zero_7 : ((2 * t) • E.ℛ.sieve_map_definition b q X).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, obtain_decomp, mul_zero]
  have h_ne_zero_right := add_nonneg (additive_combinatorics_sieve.difference_nonneg E.S.pair_equiv_fin_mul step_mean_zero_12 step_mean_zero_7) (additive_combinatorics_sieve.difference_nonneg E.S.pair_equiv_fin_mul step_mean_zero_7 step_mean_zero_12)
  have h_log_height_nonneg_2 : 0 < Q := lt_of_lt_of_le (mul_pos (pow_pos hP0 3) (pow_pos h_z_nonneg 30)) h_quotient_prop
  have h_deg_le_s := delta_upper_bound_approximation_existence_and_bounds one_point_weighted_sum_probabilistic_independence_bounds hP1 h_log_height_nonneg_2 hε hny hnz (add_le_add hD1 local_cont_diff_congruence_2)
  have ceiling_quotient_formula := ratio_bound_d_over_qpZ one_point_weighted_sum_probabilistic_independence_bounds hP1 h_log_height_nonneg_2 dist_nonneg hd
  have degree_formula_local_embedding_approximation := delta_over_qpZ7_bound one_point_weighted_sum_probabilistic_independence_bounds hP1 h_quotient_prop h_deg_le_s
  have unit_shift_lemma := sqrt_delta_times_n_bound one_point_weighted_sum_probabilistic_independence_bounds hP1 h_quotient_prop h_deg_le_s hns
  rw [← hP, ← q_zero_eq]
  have h_height_bound_24 : E.S.b (E.ℛ.sieve_map_definition a q X) n + E.S.b (E.ℛ.sieve_map_definition b q X) n -
      dist n filtration_data_field_galois_approximation.o ^ 2 / (2 * (Q * P * (P * E.Z ^ 7))) -
      (additive_combinatorics_sieve.negative_inner_sum E.S.pair_equiv_fin_mul ((2 * t) • E.ℛ.sieve_map_definition a q X) ((2 * t) • E.ℛ.sieve_map_definition b q X) +
        additive_combinatorics_sieve.negative_inner_sum E.S.pair_equiv_fin_mul ((2 * t) • E.ℛ.sieve_map_definition b q X) ((2 * t) • E.ℛ.sieve_map_definition a q X)) / (4 * (Q * P * (P * E.Z ^ 7))) -
      norm_from_origin (E.ℛ.sieve_map_definition a q X ⊞₂ E.ℛ.sieve_map_definition b q X) *
        √((additive_combinatorics_sieve.negative_inner_sum E.S.pair_equiv_fin_mul ((2 * t) • E.ℛ.sieve_map_definition a q X) ((2 * t) • E.ℛ.sieve_map_definition b q X) +
          additive_combinatorics_sieve.negative_inner_sum E.S.pair_equiv_fin_mul ((2 * t) • E.ℛ.sieve_map_definition b q X) ((2 * t) • E.ℛ.sieve_map_definition a q X)) / 2) ≤
      E.S.b (E.ℛ.sieve_map_definition a q X ⊞₂ E.ℛ.sieve_map_definition b q X) n := cone_witt_cond
  linarith [ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma, h_height_bound_24]

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_existence_and_bounds

end
