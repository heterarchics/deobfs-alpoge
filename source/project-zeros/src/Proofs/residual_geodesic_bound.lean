module
public import Proofs.lattice_search_constructions
public import Proofs.lattice_approximation_bounds
public import Proofs.lattice_pairing_reduction
public import Proofs.quantity_bound_inequality
public import Proofs.lattice_point_bound
public import Proofs.zeta_valuation_bound
public import Proofs.coefficient_step_bound
public import Proofs.reduction_map_monotonicity
public import Proofs.reduction_map_commutes
public import Proofs.repr_coefficient_house_bound
public import Proofs.asymptotic_inequality_beta
public import Proofs.orbit_function_lower_bound
public import Proofs.quadratic_form_distance
public import Proofs.quadratic_decay_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace lattice_search_data

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ext_group_action_structure w.toExt} {p : place_type_measure_minkowski_constructions L}
  {S : dense_embedding_data w.tomasking_structure cp p} (D : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S)


def residual_bound_expression (lattice_height_bound : ℝ) : ℝ := D.cur.k * D.theta_automorphic_forms.scaled_power_matrix * (D.hi * lattice_height_bound + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ))

theorem bounded_by_error_expr (w₀ : C) (V₀ : product_finite_type → 𝓞 L) (v_bound_2 : Loc V₀)
    (hpr : probability_x (fun o => V₀ o ≠ D.theta_automorphic_forms.V none o + D.ul w₀ * D.theta_automorphic_forms.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.good_reduction_element sc D.theta_automorphic_forms.a (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (D.theta_automorphic_forms.U γ)) x) (lattice_height_bound : ℝ) (hθ₀ : 0 ≤ lattice_height_bound)
    (hθ : inner_product_form (S.residual_map x) (D.field_access D.theta_automorphic_forms.X) ≤ D.def_height_bounds_and_constructions_5 + lattice_height_bound) (q : ℕ) (hq : 2 * field_degree_bound_field_galois_approximation sc g ≤ q) :
    S.res.integrated D.cur.D.mk_step_function_data OnePoint.infty q ≤ D.residual_bound_expression lattice_height_bound := by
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
  have h_length_bound : D.theta_automorphic_forms.step_infimum_submodule D.hi ∅ = D.hi * D.theta_automorphic_forms.scaled_power_matrix * D.def_height_bounds_and_constructions_5 + D.theta_automorphic_forms.D₁ := by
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
    have top_val_eq : ∑ τ', single_weight_integral_sum sc.n (D.theta_automorphic_forms.b (some (.inr D.theta_automorphic_forms.j), τ')) = D.theta_automorphic_forms.scaled_power_matrix * D.def_height_bounds_and_constructions_5 := by
      unfold lattice_search_data.def_height_bounds_and_constructions_5
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ' _ => integrability_and_measure.scalar_mul_field_sieve_integrability_measure sc.n h_sup_nonneg.le _
    unfold structured_data.step_infimum_submodule
    rw [heq, top_val_eq, Finset.sum_empty, mul_zero, add_zero]
    ring
  have hg0 : (upper_unipotent_matrix_field_valuation_galois (0 : 𝓞 L)).det = 1 := by simp [upper_unipotent_matrix_field_valuation_galois, Matrix.det_fin_two]
  have h_weights_map : (upper_unipotent_matrix_field_valuation_galois (0 : 𝓞 L)).map p.1.ι = matrix_from_fin3 (((0 : algebraic_closure_zmod p.1.P)) : OnePoint (algebraic_closure_zmod p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [upper_unipotent_matrix_field_valuation_galois, matrix_from_fin3]
  have hcon := S.res.coefficient_bound_via_matrix D.cur.D.mk_step_function_data hg0 h_weights_map hy hq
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
  have last_component_7 : (S.res.field_specialization_construction D.cur.D.mk_step_function_data).support_pair s = a • D.def_height_bounds_and_constructions_2.support_pair s := by
    rw [lattice_search_data.def_height_bounds_and_constructions_2, S.res.scaled_section_eval, ← a_norm_sq, smul_inv_smul₀ ha0, S.res.specialization_eval_commutes_scaled_section_coefficient_bounds]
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
  set field_access : S.R.F := D.field_access D.theta_automorphic_forms.X with h_norm_bound_9
  have h_continuous_on_3 : H D.theta_automorphic_forms.X ≤ sc.T := by
    rw [h_det_unit.H, w.card_finite_type_eq_q_pow, Nat.cast_pow]
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [Real.log_pow]; linarith [D.theta_automorphic_forms.h_galois_bound_4.2]
  have h_bound_114 : norm_from_origin field_access ≤ √sc.T := by
    have h2 : norm_from_origin field_access ^ 2 = H D.theta_automorphic_forms.X := by
      rw [← normed_smul_metric_space.norm_sq_eq_sq_norm]; exact S.cross_pairing_equals_H h_det_unit fun _ _ h => h
    rw [← Real.sqrt_sq (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 field_access)]
    exact Real.sqrt_le_sqrt (by rw [h2]; exact h_continuous_on_3)
  have h_main_bound_3 : D.hi.toNNReal • field_access = S.residual_map (D.hi.toNNReal • kernel_quotient_path_construction w.W D.theta_automorphic_forms.X) :=
    (S.res.commutes_with_smul _ _).symm
  have hdy : dist (S.residual_map y) (D.hi.toNNReal • field_access) ≤ 3 := by
    rw [h_main_bound_3]; exact le_trans (S.res.dist_nonexpanding_under _ _) h_directed
  set stabilizer_fixed_4 := D.def_height_bounds_and_constructions_2.support_pair s with h_x_eq_xi
  have inner_prod_bound : inner_product_form stabilizer_fixed_4 field_access ≤ D.def_height_bounds_and_constructions_5 + lattice_height_bound + √sc.T * D.tolerance_epsilon := by
    have e1 := normed_smul_metric_space.inner_lipschitz_in_second_arg field_access stabilizer_fixed_4 (S.residual_map x)
    have e2 : norm_from_origin field_access * dist stabilizer_fixed_4 (S.residual_map x) ≤ √sc.T * D.tolerance_epsilon :=
      mul_le_mul h_bound_114 box_extension_bound dist_nonneg (Real.sqrt_nonneg _)
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure stabilizer_fixed_4 field_access]
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure] at hθ
    linarith
  set hh := S.res.field_specialization_construction D.cur.D.mk_step_function_data with h_shifted_eval
  have hw : inner_product_form (hh.support_pair s) (S.residual_map y) ≤
      D.hi * (a * D.def_height_bounds_and_constructions_5) + (D.hi * (a * (lattice_height_bound + √sc.T * D.tolerance_epsilon)) + 3 * norm_from_origin hh) := by
    have e1 := normed_smul_metric_space.inner_lipschitz_in_second_arg (hh.support_pair s) (S.residual_map y) (D.hi.toNNReal • field_access)
    have e2 : norm_from_origin (hh.support_pair s) * dist (S.residual_map y) (D.hi.toNNReal • field_access) ≤ norm_from_origin hh * 3 := by
      rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3]; exact mul_le_mul_of_nonneg_left hdy (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _)
    have eval_rename_sum_inr_eq_aeval_map : inner_product_form (hh.support_pair s) (D.hi.toNNReal • field_access) = D.hi * (a * inner_product_form stabilizer_fixed_4 field_access) := by
      rw [normed_smul_metric_space.inner_smul_right_normed_cone_structure, last_component_7, normed_smul_metric_space.inner_smul_left_nnreal, Real.coe_toNNReal _ h_ratio_nonneg]
    have bounded_rational_projection_from_linear_map : D.hi * (a * inner_product_form stabilizer_fixed_4 field_access) ≤ D.hi * (a * (D.def_height_bounds_and_constructions_5 + lattice_height_bound + √sc.T * D.tolerance_epsilon)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left inner_prod_bound a.2) h_ratio_nonneg
    linarith
  have h0 : D.cur.D.mk_step_function_data.sup_value + ((1 : ℝ≥0) : ℝ) * (D.hi * (a * D.def_height_bounds_and_constructions_5)) - 3 * D.cur.err ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) ((1 : ℝ≥0) • S.residual_map y) hh +
        S.res.integrated D.cur.D.mk_step_function_data ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) q := by
    rw [one_smul, NNReal.coe_one, one_mul]
    have main_theorem_assembly_3 := D.cur.error_bound_ratio
    have hG : (D.cur.k : ℝ) * D.theta_automorphic_forms.step_infimum_submodule D.hi ∅ = D.hi * (a * D.def_height_bounds_and_constructions_5) + D.cur.k * D.theta_automorphic_forms.D₁ := by
      rw [h_length_bound, h_ceil_bound_11]; ring
    linarith
  have kernel_nonzero_2 : ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have main_theorem_assembly_3 : hh.sup_value + (S.res.integrated D.cur.D.mk_step_function_data ((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) q +
      S.res.integrated D.cur.D.mk_step_function_data OnePoint.infty q) ≤ D.cur.D.mk_step_function_data.sup_value + 3 * D.cur.err := by
    have hb := S.res.zeta_valuation_plus_sum_le_original D.cur.D.mk_step_function_data {((0 : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)), OnePoint.infty} q
    rw [Finset.sum_pair kernel_nonzero_2] at hb
    linarith [D.cur.sc9_nonneg]
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have log_bound_8 := spectral_character_approximation.lattice_approximation_and_height_bounds.lattice_point_bound (K := algebraic_closure_zmod p.1.P) (p.1.P : ℕ) s 1 (hb := hh) (S.res.specialization_degree_bound_scaled_section_coefficient_bounds _).1
    h0 hw main_theorem_assembly_3 le_rfl
  have hH : 3 * norm_from_origin hh ≤ D.cur.err := by
    rw [h_shifted_eval, S.res.specialization_eq_scaled_section_coefficient_bounds_3 D.cur.D.mk_step_function_data (p := ((0 : L), (1 : L))) (by simp)]
    exact D.cur.orbit_stabilizer_counting
  have hfin := asymptotic_T_beta_inequality.asymptotic_inequality_T_beta hT beta_ne_zero (a := D.cur.k * D.theta_automorphic_forms.scaled_power_matrix)
    (mul_le_mul hk h_key_result_3 beta_ne_zero.le (Nat.cast_nonneg _)) D.times_exp_le_beta_T_sq (le_refl (0 : ℝ)) D.cur.sc9_nonneg D.cur.bound_N_times_T_inv hH
  rw [h_ceil_bound_11] at log_bound_8
  simp only [lattice_search_data.tolerance_epsilon, NNReal.coe_one, one_mul] at log_bound_8
  unfold lattice_search_data.residual_bound_expression
  linarith [log_bound_8, hfin]

theorem scaled_residual_lower_bound {Or : ℝ}
    (hOr : ∀ q, 2 * field_degree_bound_field_galois_approximation sc g ≤ q → S.res.integrated D.cur.D.mk_step_function_data OnePoint.infty q ≤ Or)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.base_sum_none - D.o - Or / (D.cur.k * D.theta_automorphic_forms.scaled_power_matrix) ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (t • D.field_access D.Y) D.def_height_bounds_and_constructions_2 :=
  height_infinity_bound.height_bound_at_infinity D hOr t ht

theorem dist_bound_with_sqrt_error {Or : ℝ}
    (hOr : ∀ q, 2 * field_degree_bound_field_galois_approximation sc g ≤ q → S.res.integrated D.cur.D.mk_step_function_data OnePoint.infty q ≤ Or) (x : w.W.M.F)
    (hx : w.good_reduction_element sc (D.theta_automorphic_forms.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.theta_automorphic_forms.τ) (some (.inr ()), D.theta_automorphic_forms.τ))
      D.theta_automorphic_forms.V x) :
    dist (D.def_height_bounds_and_constructions_2.support_pair OnePoint.infty) (S.residual_map x) ≤ D.tolerance_epsilon + √(2 * Or / D.cur.k) / D.theta_automorphic_forms.scaled_power_matrix :=
  quadratic_form_distance.distance_bound_at_infinity_quadratic_form_distance D hOr x hx

theorem quadratic_scaled_residual_bound {Or : ℝ}
    (hOr : ∀ q, 2 * field_degree_bound_field_galois_approximation sc g ≤ q → S.res.integrated D.cur.D.mk_step_function_data OnePoint.infty q ≤ Or) (x : w.W.M.F)
    (hx : w.good_reduction_element sc (D.theta_automorphic_forms.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.theta_automorphic_forms.τ) (some (.inr ()), D.theta_automorphic_forms.τ))
      D.theta_automorphic_forms.V x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.theta_automorphic_forms.scaled_power_matrix) :
    t * norm_from_origin (S.residual_map x) ^ 2 - t * (norm_from_origin (S.residual_map x) + 1) * sc.T ^ (-8 : ℤ) - t * Or / (D.cur.k * D.theta_automorphic_forms.scaled_power_matrix ^ 2) ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (t • S.residual_map x) D.def_height_bounds_and_constructions_2 :=
  quadratic_and_decay_bounds.quadratic_bound_geometric D hOr x hx t ht


end lattice_search_data

end spectral_character_approximation.lattice_approximation_and_height_bounds
