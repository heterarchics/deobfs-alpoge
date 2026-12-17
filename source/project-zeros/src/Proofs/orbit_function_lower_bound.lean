module
public import Proofs.lattice_search_constructions
public import Proofs.lattice_pairing_reduction
public import Proofs.field_sieve_integrability
public import Proofs.residual_pairing_preservation
public import Proofs.z_function_integrability
public import Proofs.reduction_map_commutes
public import Proofs.reduction_map_monotonicity
public import Proofs.field_volume_ratio_bound
public import Proofs.inner_product_identities

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.lattice_approximation_and_height_bounds.height_infinity_bound

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve additive_combinatorics_sieve.Field.field_galois_approximation spectral_character_approximation.lattice_approximation_and_height_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C]
  {cp : ext_group_action_structure w.toExt} {p : place_type_measure_minkowski_constructions L}
  {S : dense_embedding_data w.tomasking_structure cp p} (D : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S)

theorem height_bound_at_infinity {Or : ℝ}
    (hOr : ∀ q, 2 * field_degree_bound_field_galois_approximation sc g ≤ q → S.res.integrated D.cur.D.mk_step_function_data OnePoint.infty q ≤ Or)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.base_sum_none - D.o - Or / (D.cur.k * D.theta_automorphic_forms.scaled_power_matrix) ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (t • D.field_access D.Y) D.def_height_bounds_and_constructions_2 := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans D.beta_T_bounds.1.2.2.2.1
  have h_key_result_3 : g.β ≤ D.theta_automorphic_forms.scaled_power_matrix := D.theta_automorphic_forms.beta_le_complexity
  have h_sup_nonneg : 0 < D.theta_automorphic_forms.scaled_power_matrix := by linarith
  have h_lo_le_one : 1 ≤ D.lo := one_le_exp_beta.trans D.lower_endpoint_bound
  have h_lo_nonneg_2 : 0 < D.lo := by linarith
  have h_beta_sq_le_lo : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.times_exp_le_beta_T_sq
  have h_or_nonneg : 0 ≤ Or :=
    (S.res.z_function_nonneg D.cur.D.mk_step_function_data OnePoint.infty (2 * field_degree_bound_field_galois_approximation sc g)).trans (hOr _ le_rfl)
  have hcard : (Fintype.card (vec_mod_q w.D (reindexed_Q (.inr ()))) : ℝ) ≤ Real.exp (2 * sc.T) := by
    have hQ : (0 : ℝ) < reindexed_Q (.inr ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hs := (D.theta_automorphic_forms.h_galois_bound_3 (.inr ())).2
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, ← Real.exp_log hQ, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by linarith)
  have hpr : probability_x (fun o => (fun x => lift_vec_to_O (w.basis_poly_term 1) x) (D.Y o) ≠ D.theta_automorphic_forms.V (some (.inr D.theta_automorphic_forms.j)) o) ≤
      (sc.T ^ 901)⁻¹ := by
    rw [independent_family_measure.probability_of_false_event (fun o h => h rfl)]
    positivity
  obtain ⟨y, hy, hdy, cl_plus_aj_bound⟩ := D.cur.h_approximation_bound_3 D.lo h_lo_le_one h_beta_sq_le_lo (vec_mod_q w.D (reindexed_Q (.inr ()))) hcard D.Y
    (D.theta_automorphic_forms.proper_action_2 _) (fun x => lift_vec_to_O (w.basis_poly_term 1) x) hpr ∅ (by simp) (by simp)
  rw [integrability_and_measure.measure_empty_set D D.lo h_lo_nonneg_2.le le_rfl] at cl_plus_aj_bound
  let g₀ : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0]
  have hg₀ : g₀.det = 1 := by simp [g₀, Matrix.det_fin_two_of]
  have hgx : g₀.map p.1.ι = matrix_from_fin3 (OnePoint.infty : OnePoint (algebraic_closure_zmod p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g₀, matrix_from_fin3]
  have squared_polynomial_bound : toF (𝔽 := L) g₀ = matrix_from_fin3 (OnePoint.infty : OnePoint L) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g₀, matrix_from_fin3]
  have hw : dist (D.lo.toNNReal • D.field_access D.Y) (S.res.field_map y) ≤ 3 := by
    have hF : D.field_access D.Y = S.res.field_map (kernel_quotient_path_construction w.W D.Y) :=
      rfl
    rw [hF, ← reduction_data_field_valuation_galois.commutes_with_smul]
    exact (S.res.dist_nonexpanding_under _ _).trans (by rw [dist_comm]; exact hdy)
  have extended_node_to_base := reduction_data_field_valuation_galois.field_transformed_volume_bound (Z := S.res) D.cur.D.mk_step_function_data D.cur.k D.theta_automorphic_forms.scaled_power_matrix.toNNReal hg₀ hgx hy hw
    (le_refl (2 * field_degree_bound_field_galois_approximation sc g)) (hOr _ le_rfl)
  rw [squared_polynomial_bound] at extended_node_to_base
  have aux_result : 6 * norm_from_origin (S.res.field_specialization_construction D.cur.D.mk_step_function_data) ≤ 2 * D.cur.err := by
    rw [S.res.specialization_eq_scaled_section_coefficient_bounds_3 D.cur.D.mk_step_function_data (p := ((0 : L), (1 : L))) (by simp)]
    linarith [D.cur.orbit_stabilizer_counting]
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have hK : 0 < (D.cur.k : ℝ) * D.theta_automorphic_forms.scaled_power_matrix := by
    have : 0 < sc.T ^ 60 := by positivity
    exact mul_pos (by linarith) h_sup_nonneg
  have h_sum_bound_3 : 4 * D.cur.err ≤ D.o * ((D.cur.k : ℝ) * D.theta_automorphic_forms.scaled_power_matrix) := by
    have h_bound_86 : (sc.T ^ 20)⁻¹ * sc.T ^ 60 = sc.T ^ 40 := by
      field_simp
    have beta_ne_zero : 0 ≤ g.β := by linarith
    have h1 : 20 * g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.theta_automorphic_forms.scaled_power_matrix) := by
      calc 20 * g.β ^ 2 * sc.T ^ 40 = 20 * g.β * (sc.T ^ 20)⁻¹ * (sc.T ^ 60 * g.β) := by
            rw [← h_bound_86]; ring
        _ ≤ 20 * g.β * (sc.T ^ 20)⁻¹ * ((D.cur.k : ℝ) * D.theta_automorphic_forms.scaled_power_matrix) := by
            have valuation_subring_integral : 0 < sc.T := by linarith
            exact mul_le_mul_of_nonneg_left (mul_le_mul hk h_key_result_3 beta_ne_zero (Nat.cast_nonneg _))
              (mul_nonneg (mul_nonneg (by norm_num) beta_ne_zero) (by positivity))
        _ = D.o * ((D.cur.k : ℝ) * D.theta_automorphic_forms.scaled_power_matrix) := by
            rw [lattice_search_data.o, zpow_neg, zpow_ofNat]
    have h2 : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ analytic_approx (by norm_num)
    have h3 := D.cur.bound_N_times_T_inv
    have h4 : 0 ≤ g.β ^ 2 := sq_nonneg _
    have h5 : g.β ^ 2 * sc.T ^ 30 ≤ g.β ^ 2 * sc.T ^ 40 := mul_le_mul_of_nonneg_left h2 h4
    have reduction_coordinate_height_dichotomy : 0 ≤ g.β ^ 2 * sc.T ^ 40 := mul_nonneg h4 (by positivity)
    linarith
  have h_log_ratio : ((D.lo.toNNReal : ℝ≥0) : ℝ) = D.lo := Real.coe_toNNReal _ h_lo_nonneg_2.le
  have consistency_condition_masking : ((D.theta_automorphic_forms.scaled_power_matrix.toNNReal : ℝ≥0) : ℝ) = D.theta_automorphic_forms.scaled_power_matrix := Real.coe_toNNReal _ h_sup_nonneg.le
  have log_bound_8 : D.lo * D.base_sum_none - D.o - Or / (D.cur.k * D.theta_automorphic_forms.scaled_power_matrix) ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (D.lo.toNNReal • D.field_access D.Y) D.def_height_bounds_and_constructions_2 := by
    refine le_trans ?_ extended_node_to_base
    rw [consistency_condition_masking, le_div_iff₀ hK, sub_mul, sub_mul, div_mul_cancel₀ _ hK.ne']
    have e : D.lo * D.base_sum_none * ((D.cur.k : ℝ) * D.theta_automorphic_forms.scaled_power_matrix) = D.cur.k * (D.lo * D.theta_automorphic_forms.scaled_power_matrix * D.base_sum_none) := by ring
    linarith
  set lo' : ℝ≥0 := D.lo.toNNReal with h_lo_def
  have h_pos_14 : 0 < lo' := by rw [← NNReal.coe_pos, h_log_ratio]; exact h_lo_nonneg_2
  set s : ℝ≥0 := t / lo' with h_sigma_over_sqrt_m
  have hs1 : s ≤ 1 := by
    rw [h_sigma_over_sqrt_m, div_le_one h_pos_14, ← NNReal.coe_le_coe, h_log_ratio]; exact ht
  have hst : s * lo' = t := div_mul_cancel₀ _ h_pos_14.ne'
  have hcc := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.sup_norm_continuous D.def_height_bounds_and_constructions_2 OnePoint.infty 0 (lo' • D.field_access D.Y) (s : ℝ)
    ⟨s.2, by exact_mod_cast hs1⟩
  rw [normed_smul_metric_space.inner_product_identities.geodesic_from_zero _ hs1, smul_smul, hst] at hcc
  beta_reduce at hcc
  rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz] at hcc
  have hsr : (s : ℝ) * D.lo = t := by rw [← h_log_ratio, ← NNReal.coe_mul, hst]
  have hs0 : (0 : ℝ) ≤ s := s.2
  have h_s1_ne_zero : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have hE : 0 ≤ D.o + Or / (D.cur.k * D.theta_automorphic_forms.scaled_power_matrix) := by
    have : 0 ≤ D.o := by
      simp only [lattice_search_data.o]; have := g.beta_pos_x; positivity
    have : 0 ≤ Or / (D.cur.k * D.theta_automorphic_forms.scaled_power_matrix) := div_nonneg h_or_nonneg hK.le
    linarith
  have hm := mul_le_mul_of_nonneg_left log_bound_8 hs0
  have e2 : (s : ℝ) * (D.lo * D.base_sum_none - D.o - Or / (D.cur.k * D.theta_automorphic_forms.scaled_power_matrix)) =
      t * D.base_sum_none - s * (D.o + Or / (D.cur.k * D.theta_automorphic_forms.scaled_power_matrix)) := by rw [← hsr]; ring
  rw [e2] at hm
  have eval_rename_sum_inr_eq_aeval_map : s * (D.o + Or / (D.cur.k * D.theta_automorphic_forms.scaled_power_matrix)) ≤ D.o + Or / (D.cur.k * D.theta_automorphic_forms.scaled_power_matrix) :=
    mul_le_of_le_one_left hE h_s1_ne_zero
  have bounded_rational_projection_from_linear_map : (1 - (s : ℝ)) * 0 + s * martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (lo' • D.field_access D.Y) D.def_height_bounds_and_constructions_2 =
      s * martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (lo' • D.field_access D.Y) D.def_height_bounds_and_constructions_2 := by ring
  rw [bounded_rational_projection_from_linear_map] at hcc
  linarith

end spectral_character_approximation.lattice_approximation_and_height_bounds.height_infinity_bound
