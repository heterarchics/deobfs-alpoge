module
public import Proofs.height_bounds_constructions
public import Proofs.height_infinity_bound
public import Proofs.quadratic_form_scalar
public import Proofs.quadratic_height_decay
public import Proofs.residual_pairing_preservation
public import Proofs.quantity_bound_inequality
public import Proofs.zeta_valuation_bound
public import Proofs.coefficient_step_bound
public import Proofs.reduction_map_monotonicity
public import Proofs.reduction_map_commutes
public import Proofs.repr_coefficient_house_bound

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem asymptotic_inequality_T_beta {T β a hi lattice_height_bound e H : ℝ} (hT : 100 ≤ T) (hβ : 0 < β) (ha : T ^ 60 * β ≤ a)
    (hhi : hi ≤ β * T ^ 2) (hθ : 0 ≤ lattice_height_bound) (he0 : 0 ≤ e) (he : e ≤ β ^ 2 * T ^ 30) (hH : 3 * H ≤ e) :
    6 * e + (hi * a * (lattice_height_bound + √T * (4 * T ^ (-9 : ℤ))) + 3 * H) ≤ a * (β * T ^ 2) * (lattice_height_bound + T ^ (-8 : ℤ)) := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx : 1 ≤ T := by linarith
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  set X : ℝ := T ^ (-9 : ℤ) with h_ratio_quantity_eq
  have h_log_height_nonneg_4 : 0 < X := zpow_pos valuation_subring_integral _
  have h_pow_le_bound_2 : T ^ (-8 : ℤ) = T * X := by
    rw [h_ratio_quantity_eq, ← zpow_one_add₀ valuation_subring_integral.ne']; norm_num
  have h_norm_le_t : T ^ 9 * X = 1 := by
    rw [h_ratio_quantity_eq, ← zpow_natCast, ← zpow_add₀ valuation_subring_integral.ne']; norm_num
  have hs : 10 ≤ √T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have h_mul_le_26 : 8 * √T ≤ T := by
    have := Real.mul_self_sqrt valuation_subring_integral.le
    nlinarith
  rw [h_pow_le_bound_2]
  have h1 : hi * a * lattice_height_bound ≤ a * (β * T ^ 2) * lattice_height_bound := by
    have : hi * a ≤ (β * T ^ 2) * a := mul_le_mul_of_nonneg_right hhi ha0
    nlinarith [mul_le_mul_of_nonneg_right this hθ]
  have h2 : hi * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have hs0 : 0 ≤ √T := Real.sqrt_nonneg _
    have e1 : hi * a * (√T * (4 * X)) ≤ (β * T ^ 2) * a * (√T * (4 * X)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi ha0) (by positivity)
    have e2 : (β * T ^ 2) * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
      have hb : 0 ≤ (β * T ^ 2) * a * X := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h_mul_le_26 hb]
    linarith
  have h3 : 7 * e ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have h_t24_ge_14 : 14 ≤ T ^ 24 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 24)
    have ceiling_quotient_formula : T ^ 60 * β * (β * T ^ 2) * (T * X) ≤ a * (β * T ^ 2) * (T * X) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (by positivity)
    have degree_formula_local_embedding_approximation : T ^ 60 * β * (β * T ^ 2) * (T * X) = β ^ 2 * T ^ 54 * (T ^ 9 * X) := by ring
    rw [degree_formula_local_embedding_approximation, h_norm_le_t, mul_one] at ceiling_quotient_formula
    have unit_shift_lemma : 14 * (β ^ 2 * T ^ 30) ≤ β ^ 2 * T ^ 54 := by
      have : β ^ 2 * T ^ 54 = (β ^ 2 * T ^ 30) * T ^ 24 := by ring
      rw [this]; nlinarith [show 0 ≤ β ^ 2 * T ^ 30 by positivity]
    linarith
  nlinarith [h1, h2, h3]

namespace lattice_search_data

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C] {p : place_type_measure_minkowski_constructions L}
  (D : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C p)

def residual_bound_expression (lattice_height_bound : ℝ) : ℝ := D.cur.k * D.theta_automorphic_forms.scaled_power_matrix * (g.β * sc.T ^ 2) * (lattice_height_bound + sc.T ^ (-8 : ℤ))

theorem bounded_by_error_expr (w₀ : C) (V₀ : product_finite_type → 𝓞 L) (v_bound_2 : Loc V₀)
    (hpr : probability_x (fun o => V₀ o ≠ D.theta_automorphic_forms.V none o + D.ul w₀ * D.theta_automorphic_forms.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.good_reduction_element sc D.theta_automorphic_forms.a (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (D.theta_automorphic_forms.U γ)) x) (lattice_height_bound : ℝ) (hθ₀ : 0 ≤ lattice_height_bound)
    (hθ : inner_product_form (w.field_map p x) (D.field_access D.theta_automorphic_forms.X) ≤ lattice_height_bound) (q : ℕ) (hq : 2 * field_degree_bound_field_galois_approximation sc g ≤ q) :
    (w.res p).integrated D.cur.D.mk_step_function_data OnePoint.infty q ≤ D.residual_bound_expression lattice_height_bound := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have beta_ne_zero : 0 < g.β := g.beta_pos_x
  have h_key_result_3 : g.β ≤ D.theta_automorphic_forms.scaled_power_matrix := D.theta_automorphic_forms.beta_le_complexity
  have h_sup_nonneg : 0 < D.theta_automorphic_forms.scaled_power_matrix := lt_of_lt_of_le beta_ne_zero h_key_result_3
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ (by linarith)) D.beta_T_bounds.1.2.2.2.1
  have one_le_hi_2 : 1 ≤ D.hi := le_trans one_le_exp_beta (le_trans D.lower_endpoint_bound D.lo_le)
  have h_ratio_nonneg : 0 ≤ D.hi := by linarith
  obtain ⟨h_det_unit, -, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 D.theta_automorphic_forms.unit_interval_measure
  have height_bound_result : Loc D.theta_automorphic_forms.X := h_det_unit.1
  have hoff : ∀ v, D.theta_automorphic_forms.τ • (0 : 𝓞 L) ≠ ((D.cur.cN v : ℤ) : 𝓞 L) := by
    intro v h
    rw [_root_.smul_zero] at h
    have h1 : D.cur.cN v = 0 := by exact_mod_cast h.symm
    have := (D.cur.h_cn_range v).2
    omega
  have h_coeff_bound_2 : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    simp [NumberField.house]; positivity
  have hcard : (Fintype.card (vec_mod_q w.D N) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [w.card_finite_type_eq_q_pow, Nat.cast_pow]
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [← Real.exp_log (pow_pos hN _), Real.log_pow]
    exact Real.exp_le_exp.2 (by linarith [D.theta_automorphic_forms.h_galois_bound_4.2])
  have h_theta_poly_nonzero : probability_x (fun o => (fun v => lift_vec_to_O (w.basis_poly_term 1) v) (D.theta_automorphic_forms.X o) ≠
      D.theta_automorphic_forms.V none o + (0 : 𝓞 L) * D.theta_automorphic_forms.V (some (.inr D.theta_automorphic_forms.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    have : (fun o => (fun v => lift_vec_to_O (w.basis_poly_term 1) v) (D.theta_automorphic_forms.X o) ≠
        D.theta_automorphic_forms.V none o + (0 : 𝓞 L) * D.theta_automorphic_forms.V (some (.inr D.theta_automorphic_forms.j)) o) = fun _ => False := by
      funext o; simp [structured_data.V]
    rw [this, entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.prob_of_false (fun _ h => h)]
    positivity
  obtain ⟨y, hy, h_directed, hyc⟩ := D.cur.house_log_bound 0 hoff h_coeff_bound_2 D.hi one_le_hi_2 D.times_exp_le_beta_T_sq (vec_mod_q w.D N) hcard D.theta_automorphic_forms.X h_det_unit
    (fun v => lift_vec_to_O (w.basis_poly_term 1) v) h_theta_poly_nonzero ∅ (by simp) (by simp)
  have sieve_nonzero_cond : D.theta_automorphic_forms.D₁ ≤ D.theta_automorphic_forms.step_infimum_submodule D.hi ∅ := by
    have hm : 0 ≤ D.hi * ∑ τ', single_weight_integral_sum sc.n (D.theta_automorphic_forms.b (some (.inr D.theta_automorphic_forms.j), τ')) := by
      refine mul_nonneg h_ratio_nonneg (Finset.sum_nonneg fun τ' _ => Finset.sum_nonneg fun m _ => ?_)
      exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
        div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
    have heq : (∑ m ∈ Finset.range sc.n, ∫ μ in Set.Ioi (0 : ℝ),
        ((D.theta_automorphic_forms.b (none, D.theta_automorphic_forms.τ) m μ : ℝ) - D.theta_automorphic_forms.b (some (.inr D.theta_automorphic_forms.j), D.theta_automorphic_forms.τ) m μ) * min D.hi μ / μ) =
        D.theta_automorphic_forms.D₁ := by
      unfold structured_data.D₁ integrated_difference_real
      refine Finset.sum_congr rfl fun m _ => ?_
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      by_cases hd : (D.theta_automorphic_forms.a (none, D.theta_automorphic_forms.τ) m μ : ℝ) - D.theta_automorphic_forms.a (some (.inr D.theta_automorphic_forms.j), D.theta_automorphic_forms.τ) m μ = 0
      · have : (D.theta_automorphic_forms.b (none, D.theta_automorphic_forms.τ) m μ : ℝ) - D.theta_automorphic_forms.b (some (.inr D.theta_automorphic_forms.j), D.theta_automorphic_forms.τ) m μ = 0 := by
          simp only [structured_data.b, NNReal.coe_mul]; rw [← mul_sub, hd, mul_zero]
        simp [this]
      · have hw := (D.shift_join m μ hd).2
        rw [min_eq_right hw, mul_div_assoc, div_self hμ0.ne', mul_one]
    unfold structured_data.step_infimum_submodule
    rw [heq]
    simp
    linarith
  have hg0 : (upper_unipotent_matrix_field_valuation_galois (0 : 𝓞 L)).det = 1 := by simp [upper_unipotent_matrix_field_valuation_galois, Matrix.det_fin_two]
  have h_weights_map : (upper_unipotent_matrix_field_valuation_galois (0 : 𝓞 L)).map p.1.ι = matrix_from_fin3 (((0 : algebraic_closure_zmod p.1.P)) : OnePoint (algebraic_closure_zmod p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [upper_unipotent_matrix_field_valuation_galois, matrix_from_fin3]
  have hcon := (w.res p).coefficient_bound_via_matrix D.cur.D.mk_step_function_data hg0 h_weights_map hy hq
  rw [_root_.smul_zero] at hyc
  set a : ℝ≥0 := (D.cur.k : ℝ≥0) * D.theta_automorphic_forms.scaled_power_matrix.toNNReal with a_norm_sq
  have ha0 : a ≠ 0 := by
    rw [a_norm_sq]; refine mul_ne_zero ?_ ?_
    · have : (0 : ℝ) < D.cur.k := lt_of_lt_of_le (by positivity) hk
      exact_mod_cast this.ne'
    · exact (Real.toNNReal_pos.2 h_sup_nonneg).ne'
  have h_ceil_bound_11 : (a : ℝ) = D.cur.k * D.theta_automorphic_forms.scaled_power_matrix := by
    rw [a_norm_sq, NNReal.coe_mul, Real.coe_toNNReal _ h_sup_nonneg.le]; simp
  set s : OnePoint (algebraic_closure_zmod p.1.P) := D.def_height_bounds_and_constructions_3 w₀ with h_s_def
  have last_component_7 : ((w.res p).field_specialization_construction D.cur.D.mk_step_function_data).support_pair s = a • D.def_height_bounds_and_constructions_2.support_pair s := by
    rw [lattice_search_data.def_height_bounds_and_constructions_2, (w.res p).scaled_section_eval, ← a_norm_sq, smul_inv_smul₀ ha0, (w.res p).specialization_eval_commutes_scaled_section_coefficient_bounds]
  have box_extension_bound := D.distance_bound_via_v (D.ul w₀) (D.off w₀) ?hh w₀ rfl V₀ v_bound_2 hpr x hx
  case hh =>
    have h1 := D.house_bound_by_infinite_places_place_valuation_product_bounds w₀
    have h0 : 0 ≤ NumberField.house ((D.ul w₀ : 𝓞 L) : L) := NumberField.house_nonneg _
    have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
    have hle : 1 + NumberField.house ((D.ul w₀ : 𝓞 L) : L) ≤ sc.T ^ 63 := by
      have : sc.T ^ 62 * 2 ≤ sc.T ^ 63 := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h_lambda_shrink : 1 ≤ sc.T ^ 62 := one_le_pow₀ analytic_approx
      linarith
    calc Real.log (1 + NumberField.house ((D.ul w₀ : 𝓞 L) : L)) ≤ Real.log (sc.T ^ 63) :=
          Real.log_le_log (by linarith) hle
      _ = 63 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 63 * (sc.T - 1) := by linarith [Real.log_le_sub_one_of_pos valuation_subring_integral]
      _ ≤ sc.T ^ 2 := by nlinarith
  set field_access : (w.A.res p.1.P).M.F := D.field_access D.theta_automorphic_forms.X with h_norm_bound_9
  have h_continuous_on_3 : H D.theta_automorphic_forms.X ≤ sc.T := by
    rw [h_det_unit.H, w.card_finite_type_eq_q_pow, Nat.cast_pow]
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [Real.log_pow]; linarith [D.theta_automorphic_forms.h_galois_bound_4.2]
  have h_bound_114 : norm_from_origin field_access ≤ √sc.T := by
    have h2 : norm_from_origin field_access ^ 2 = H D.theta_automorphic_forms.X := norm_sq_W_eq_H height_bound_result
    rw [← Real.sqrt_sq (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 field_access)]
    exact Real.sqrt_le_sqrt (by rw [h2]; exact h_continuous_on_3)
  have h_main_bound_3 : D.hi.toNNReal • field_access = (w.res p).field_map (D.hi.toNNReal • kernel_quotient_path_construction w.W D.theta_automorphic_forms.X) := by
    rw [(w.res p).commutes_with_smul]
    have := projection_commutes_with_local_section w.tomasking_structure p height_bound_result
    simp only [masking_structure.field_map] at this
    rw [this]
  have hdy : dist ((w.res p).field_map y) (D.hi.toNNReal • field_access) ≤ 3 := by
    rw [h_main_bound_3]; exact le_trans ((w.res p).dist_nonexpanding_under _ _) h_directed
  set stabilizer_fixed_4 := D.def_height_bounds_and_constructions_2.support_pair s with h_x_eq_xi
  have inner_prod_bound : inner_product_form stabilizer_fixed_4 field_access ≤ lattice_height_bound + √sc.T * D.tolerance_epsilon := by
    have e1 := normed_smul_metric_space.inner_lipschitz_in_second_arg field_access stabilizer_fixed_4 (w.field_map p x)
    have e2 : norm_from_origin field_access * dist stabilizer_fixed_4 (w.field_map p x) ≤ √sc.T * D.tolerance_epsilon :=
      mul_le_mul h_bound_114 box_extension_bound dist_nonneg (Real.sqrt_nonneg _)
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure stabilizer_fixed_4 field_access]
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure] at hθ
    linarith
  set hh := (w.res p).field_specialization_construction D.cur.D.mk_step_function_data with h_shifted_eval
  have hw : inner_product_form (hh.support_pair s) ((w.res p).field_map y) ≤
      D.hi * (a * (lattice_height_bound + √sc.T * D.tolerance_epsilon)) + 3 * norm_from_origin hh := by
    have e1 := normed_smul_metric_space.inner_lipschitz_in_second_arg (hh.support_pair s) ((w.res p).field_map y) (D.hi.toNNReal • field_access)
    have e2 : norm_from_origin (hh.support_pair s) * dist ((w.res p).field_map y) (D.hi.toNNReal • field_access) ≤ norm_from_origin hh * 3 := by
      rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3]; exact mul_le_mul_of_nonneg_left hdy (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _)
    have eval_rename_sum_inr_eq_aeval_map : inner_product_form (hh.support_pair s) (D.hi.toNNReal • field_access) = D.hi * (a * inner_product_form stabilizer_fixed_4 field_access) := by
      rw [normed_smul_metric_space.inner_smul_right_normed_cone_structure, last_component_7, normed_smul_metric_space.inner_smul_left_nnreal, Real.coe_toNNReal _ h_ratio_nonneg]
    have bounded_rational_projection_from_linear_map : D.hi * (a * inner_product_form stabilizer_fixed_4 field_access) ≤ D.hi * (a * (lattice_height_bound + √sc.T * D.tolerance_epsilon)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left inner_prod_bound a.2) h_ratio_nonneg
    linarith
  have h0 : D.cur.D.mk_step_function_data.sup_value - 3 * D.cur.err ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) ((1 : ℝ≥0) • (w.res p).field_map y) hh +
        (w.res p).integrated D.cur.D.mk_step_function_data ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) q := by
    rw [one_smul]
    have main_theorem_assembly_3 := D.cur.error_bound_ratio
    have transition_matrix_existence : (0 : ℝ) ≤ D.cur.k := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left sieve_nonzero_cond transition_matrix_existence
    linarith
  have kernel_nonzero_2 : ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have main_theorem_assembly_3 : hh.sup_value + ((w.res p).integrated D.cur.D.mk_step_function_data ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) q +
      (w.res p).integrated D.cur.D.mk_step_function_data OnePoint.infty q) ≤ D.cur.D.mk_step_function_data.sup_value + 3 * D.cur.err := by
    have hb := (w.res p).zeta_valuation_plus_sum_le_original D.cur.D.mk_step_function_data {((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)), OnePoint.infty} q
    rw [Finset.sum_pair kernel_nonzero_2] at hb
    linarith [D.cur.sc9_nonneg]
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have log_bound_8 := additive_combinatorics_sieve.Field.main_existence_theorem.bound_on_D_minus_o (K := algebraic_closure_zmod p.1.P) (p.1.P : ℕ) s 1 (hb := hh) ((w.res p).specialization_degree_bound_scaled_section_coefficient_bounds _).1
    h0 hw main_theorem_assembly_3 le_rfl
  have hH : 3 * norm_from_origin hh ≤ D.cur.err := by
    rw [h_shifted_eval, (w.res p).specialization_eq_scaled_section_coefficient_bounds_3 D.cur.D.mk_step_function_data (p := ((0 : L), (1 : L))) (by simp)]
    exact D.cur.orbit_stabilizer_counting
  have hfin := asymptotic_inequality_T_beta hT beta_ne_zero (a := D.cur.k * D.theta_automorphic_forms.scaled_power_matrix) (mul_le_mul hk h_key_result_3 beta_ne_zero.le (Nat.cast_nonneg _))
    D.times_exp_le_beta_T_sq hθ₀ D.cur.sc9_nonneg D.cur.bound_N_times_T_inv hH
  rw [h_ceil_bound_11] at log_bound_8
  simp only [lattice_search_data.tolerance_epsilon, NNReal.coe_one, one_mul] at log_bound_8
  unfold lattice_search_data.residual_bound_expression
  linarith [log_bound_8, hfin]

theorem scaled_residual_lower_bound {residual_bound_expression : ℝ}
    (hOr : ∀ q, 2 * field_degree_bound_field_galois_approximation sc g ≤ q → (w.res p).integrated D.cur.D.mk_step_function_data OnePoint.infty q ≤ residual_bound_expression)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.base_sum_none - D.o - residual_bound_expression / (D.cur.k * D.theta_automorphic_forms.scaled_power_matrix) ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (t • D.field_access D.Y) D.def_height_bounds_and_constructions_2 :=
  additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.height_infinity_bound.height_bound_at_infinity D hOr t ht

theorem dist_bound_with_sqrt_error {residual_bound_expression : ℝ}
    (hOr : ∀ q, 2 * field_degree_bound_field_galois_approximation sc g ≤ q → (w.res p).integrated D.cur.D.mk_step_function_data OnePoint.infty q ≤ residual_bound_expression) (x : w.W.M.F)
    (hx : w.good_reduction_element sc (D.theta_automorphic_forms.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.theta_automorphic_forms.τ) (some (.inr ()), D.theta_automorphic_forms.τ))
      D.theta_automorphic_forms.V x) :
    dist (D.def_height_bounds_and_constructions_2.support_pair OnePoint.infty) (w.field_map p x) ≤ D.tolerance_epsilon + √(2 * residual_bound_expression / D.cur.k) / D.theta_automorphic_forms.scaled_power_matrix :=
  additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.quadratic_form_distance.distance_bound_at_infinity_quadratic_form_distance D hOr x hx

theorem quadratic_scaled_residual_bound {residual_bound_expression : ℝ}
    (hOr : ∀ q, 2 * field_degree_bound_field_galois_approximation sc g ≤ q → (w.res p).integrated D.cur.D.mk_step_function_data OnePoint.infty q ≤ residual_bound_expression) (x : w.W.M.F)
    (hx : w.good_reduction_element sc (D.theta_automorphic_forms.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.theta_automorphic_forms.τ) (some (.inr ()), D.theta_automorphic_forms.τ))
      D.theta_automorphic_forms.V x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.theta_automorphic_forms.scaled_power_matrix) :
    t * norm_from_origin (w.field_map p x) ^ 2 - t * (norm_from_origin (w.field_map p x) + 1) * sc.T ^ (-8 : ℤ) - t * residual_bound_expression / (D.cur.k * D.theta_automorphic_forms.scaled_power_matrix ^ 2) ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (t • w.field_map p x) D.def_height_bounds_and_constructions_2 :=
  additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.quadratic_and_decay_bounds.quadratic_bound_geometric D hOr x hx t ht

end lattice_search_data

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
