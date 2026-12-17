module
public import Proofs.height_bounds_constructions
public import Proofs.field_sieve_integrability
public import Proofs.residual_pairing_preservation
public import Proofs.z_function_integrability
public import Proofs.reduction_map_commutes
public import Proofs.reduction_map_monotonicity
public import Proofs.field_volume_ratio_bound
public import Proofs.inner_product_identities

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.height_infinity_bound

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {algebraic_closure_Q_in_C : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {C : Type} [Fintype C] [DecidableEq C]
  {p : transcendental_witness L} (D : field_construction_data_main_existence_theorem_3 w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p)

theorem height_bound_at_infinity {Or : ℝ}
    (hOr : ∀ q, 2 * field_degree_bound_field_galois_approximation sc g ≤ q → (w.res p).integrated D.cur.D.prime_power_vanishing OnePoint.infty q ≤ Or)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.base_sum_none - D.o - Or / (D.cur.k * D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function) ≤ martingale_type_via_monotone_linear_growth.derivation_image OnePoint.infty (t • D.is_eisenstein_conjugate D.Y) D.def_height_bounds_and_constructions_2 := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ analytic_approx_3).trans D.jacobian_u_bound_exp.1.2.2.2.1
  have h_key_result_3 : g.β ≤ D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := D.signed_divisors.beta_le_complexity
  have h_sup_nonneg : 0 < D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := by linarith
  have h_lo_le_one : 1 ≤ D.lo := one_le_exp_beta.trans D.lower_endpoint_bound
  have h_lo_nonneg_2 : 0 < D.lo := by linarith
  have h_beta_sq_le_lo : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.upper_bound_epsilon_bound_formulas_2
  have h_or_nonneg : 0 ≤ Or :=
    ((w.res p).z_function_nonneg D.cur.D.prime_power_vanishing OnePoint.infty (2 * field_degree_bound_field_galois_approximation sc g)).trans (hOr _ le_rfl)
  have hcard : (Fintype.card (uniform_ball w.D (algebraic_closure_Q_in_C (.inr ()))) : ℝ) ≤ Real.exp (2 * sc.T) := by
    have hQ : (0 : ℝ) < algebraic_closure_Q_in_C (.inr ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hs := (D.signed_divisors.h_galois_bound_2 (.inr ())).2
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, ← Real.exp_log hQ, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by linarith)
  have hpr : probability_x (fun o => (fun x => inv_apply_2 (w.ext_galois_basis 1) x) (D.Y o) ≠ D.signed_divisors.V (some (.inr D.signed_divisors.j)) o) ≤
      (sc.T ^ 901)⁻¹ := by
    rw [independent_family_measure.probability_of_false_event (fun o h => h rfl)]
    positivity
  obtain ⟨y, hy, hdy, cl_plus_aj_bound⟩ := D.cur.h_approximation_bound_3 D.lo h_lo_le_one h_beta_sq_le_lo (uniform_ball w.D (algebraic_closure_Q_in_C (.inr ()))) hcard D.Y
    (D.signed_divisors.proper_action_2 _) (fun x => inv_apply_2 (w.ext_galois_basis 1) x) hpr ∅ (by simp) (by simp)
  rw [integrability_and_measure.sum_over_empty D D.lo h_lo_nonneg_2.le le_rfl] at cl_plus_aj_bound
  let g₀ : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0]
  have hg₀ : g₀.det = 1 := by simp [g₀, Matrix.det_fin_two_of]
  have hgx : g₀.map p.1.ι = one_point_matrix_matrix_step_filtration_foundations (OnePoint.infty : OnePoint (algebraic_closure_zmod p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g₀, one_point_matrix_matrix_step_filtration_foundations]
  have squared_polynomial_bound : toF (𝔽 := L) g₀ = one_point_matrix_matrix_step_filtration_foundations (OnePoint.infty : OnePoint L) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g₀, one_point_matrix_matrix_step_filtration_foundations]
  have hw : dist (D.lo.toNNReal • D.is_eisenstein_conjugate D.Y) ((w.res p).field_map y) ≤ 3 := by
    have hF : D.is_eisenstein_conjugate D.Y = (w.res p).field_map (gamma_condition w.W D.Y) :=
      (projection_commutes_with_local_section w.tomasking_structure p (D.signed_divisors.proper_action_2 (.inr ())).1).symm
    rw [hF, ← reduction_data_field_valuation_galois.proj_smul_x]
    exact ((w.res p).dist_nonexpanding_under _ _).trans (by rw [dist_comm]; exact hdy)
  have extended_node_to_base := reduction_data_field_valuation_galois.field_transformed_volume_bound (Z := w.res p) D.cur.D.prime_power_vanishing D.cur.k D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal hg₀ hgx hy hw
    (le_refl (2 * field_degree_bound_field_galois_approximation sc g)) (hOr _ le_rfl)
  rw [squared_polynomial_bound] at extended_node_to_base
  have aux_result : 6 * p_adic_norm_formula ((w.res p).field_specialization_construction D.cur.D.prime_power_vanishing) ≤ 2 * D.cur.err := by
    rw [(w.res p).specialization_eq_scaled_section_coefficient_bounds_3 D.cur.D.prime_power_vanishing (p := ((0 : L), (1 : L))) (by simp)]
    linarith [D.cur.orbit_stabilizer_counting]
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have hK : 0 < (D.cur.k : ℝ) * D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := by
    have : 0 < sc.T ^ 60 := by positivity
    exact mul_pos (by linarith) h_sup_nonneg
  have h_sum_bound_4 : 4 * D.cur.err ≤ D.o * ((D.cur.k : ℝ) * D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function) := by
    have h_bound_78 : (sc.T ^ 20)⁻¹ * sc.T ^ 60 = sc.T ^ 40 := by
      field_simp
    have beta_ne_zero : 0 ≤ g.β := by linarith
    have h1 : 20 * g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function) := by
      calc 20 * g.β ^ 2 * sc.T ^ 40 = 20 * g.β * (sc.T ^ 20)⁻¹ * (sc.T ^ 60 * g.β) := by
            rw [← h_bound_78]; ring
        _ ≤ 20 * g.β * (sc.T ^ 20)⁻¹ * ((D.cur.k : ℝ) * D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function) := by
            have valuation_subring_integral : 0 < sc.T := by linarith
            exact mul_le_mul_of_nonneg_left (mul_le_mul hk h_key_result_3 beta_ne_zero (Nat.cast_nonneg _))
              (mul_nonneg (mul_nonneg (by norm_num) beta_ne_zero) (by positivity))
        _ = D.o * ((D.cur.k : ℝ) * D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function) := by
            rw [field_construction_data_main_existence_theorem_3.o, zpow_neg, zpow_ofNat]
    have h2 : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ analytic_approx_3 (by norm_num)
    have h3 := D.cur.bound_N_times_T_inv
    have h4 : 0 ≤ g.β ^ 2 := sq_nonneg _
    have h5 : g.β ^ 2 * sc.T ^ 30 ≤ g.β ^ 2 * sc.T ^ 40 := mul_le_mul_of_nonneg_left h2 h4
    have reduction_coordinate_height_dichotomy : 0 ≤ g.β ^ 2 * sc.T ^ 40 := mul_nonneg h4 (by positivity)
    linarith
  have h_log_ratio : ((D.lo.toNNReal : ℝ≥0) : ℝ) = D.lo := Real.coe_toNNReal _ h_lo_nonneg_2.le
  have consistency_condition_masking : ((D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal : ℝ≥0) : ℝ) = D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := Real.coe_toNNReal _ h_sup_nonneg.le
  have log_bound_2 : D.lo * D.base_sum_none - D.o - Or / (D.cur.k * D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function) ≤
      martingale_type_via_monotone_linear_growth.derivation_image OnePoint.infty (D.lo.toNNReal • D.is_eisenstein_conjugate D.Y) D.def_height_bounds_and_constructions_2 := by
    refine le_trans ?_ extended_node_to_base
    rw [consistency_condition_masking, le_div_iff₀ hK, sub_mul, sub_mul, div_mul_cancel₀ _ hK.ne']
    have e : D.lo * D.base_sum_none * ((D.cur.k : ℝ) * D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function) = D.cur.k * (D.lo * D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * D.base_sum_none) := by ring
    linarith
  set lo' : ℝ≥0 := D.lo.toNNReal with h_lo_def
  have h_pos_15 : 0 < lo' := by rw [← NNReal.coe_pos, h_log_ratio]; exact h_lo_nonneg_2
  set s : ℝ≥0 := t / lo' with h_sigma_over_sqrt_m
  have hs1 : s ≤ 1 := by
    rw [h_sigma_over_sqrt_m, div_le_one h_pos_15, ← NNReal.coe_le_coe, h_log_ratio]; exact ht
  have hst : s * lo' = t := div_mul_cancel₀ _ h_pos_15.ne'
  have hcc := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.sup_norm_continuous D.def_height_bounds_and_constructions_2 OnePoint.infty 0 (lo' • D.is_eisenstein_conjugate D.Y) (s : ℝ)
    ⟨s.2, by exact_mod_cast hs1⟩
  rw [normed_smul_metric_space.inner_product_identities.geodesic_from_zero _ hs1, smul_smul, hst] at hcc
  beta_reduce at hcc
  rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz] at hcc
  have hsr : (s : ℝ) * D.lo = t := by rw [← h_log_ratio, ← NNReal.coe_mul, hst]
  have hs0 : (0 : ℝ) ≤ s := s.2
  have h_s1_ne_zero : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have hE : 0 ≤ D.o + Or / (D.cur.k * D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function) := by
    have : 0 ≤ D.o := by
      simp only [field_construction_data_main_existence_theorem_3.o]; have := g.beta_pos_x; positivity
    have : 0 ≤ Or / (D.cur.k * D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function) := div_nonneg h_or_nonneg hK.le
    linarith
  have hm := mul_le_mul_of_nonneg_left log_bound_2 hs0
  have e2 : (s : ℝ) * (D.lo * D.base_sum_none - D.o - Or / (D.cur.k * D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function)) =
      t * D.base_sum_none - s * (D.o + Or / (D.cur.k * D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function)) := by rw [← hsr]; ring
  rw [e2] at hm
  have g_inverse_lipschitz : s * (D.o + Or / (D.cur.k * D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function)) ≤ D.o + Or / (D.cur.k * D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function) :=
    mul_le_of_le_one_left hE h_s1_ne_zero
  have eventually_property_c_at_top : (1 - (s : ℝ)) * 0 + s * martingale_type_via_monotone_linear_growth.derivation_image OnePoint.infty (lo' • D.is_eisenstein_conjugate D.Y) D.def_height_bounds_and_constructions_2 =
      s * martingale_type_via_monotone_linear_growth.derivation_image OnePoint.infty (lo' • D.is_eisenstein_conjugate D.Y) D.def_height_bounds_and_constructions_2 := by ring
  rw [eventually_property_c_at_top] at hcc
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.height_infinity_bound
