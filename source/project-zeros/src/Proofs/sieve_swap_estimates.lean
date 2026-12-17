module
public import Proofs.diophantine_approximation_stability
public import Proofs.sieve_transcendence_existence
public import Proofs.energy_residual_bounds
public import Proofs.uniform_random_extension
public import Proofs.zmod_crt_surjectivity
public import Proofs.equidistribution_estimate_2
public import Proofs.poly_approx_error_bound
public import Proofs.transference_error_bound
public import Proofs.reduction_map_monotonicity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.sup_norm_and_distance_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm_subadditive_norm_group_action_properties {R : Type*} [MetricSpace R] [normed_smul_metric_space R] [katet_metric_space R] (x y : R) :
    norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
  have h := op_lipschitz x y (0 : R) 0
  have h0 : (0 : R) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem Z_F_property {R : Type*} [MetricSpace R] [normed_smul_metric_space R] [katet_metric_space R] (A A'' U B B' x_chain_element : R) (δ N : ℝ)
    (hU : dist U B ≤ δ) (hA : dist A A'' ≤ δ) (hK : inner_product_form A'' B ≤ inner_product_form A'' B' + δ) (hB' : dist x_chain_element B' ≤ δ)
    (norm_sup : norm_from_origin A ≤ N) (exponential_growth_bounds_4 : norm_from_origin B ≤ N) (norm_sub_mul_eq : norm_from_origin B' ≤ N) :
    inner_product_form A U ≤ inner_product_form A x_chain_element + δ * (1 + 4 * N) := by
  have f1 := (abs_le.1 (normed_smul_metric_space.cross_inner_product_approx A U B)).2
  have f2 := (abs_le.1 (normed_smul_metric_space.cross_inner_product_approx B A A'')).2
  have swap_first_second_components := (abs_le.1 (normed_smul_metric_space.cross_inner_product_approx B' A'' A)).2
  have pair_four_eq_and := (abs_le.1 (normed_smul_metric_space.cross_inner_product_approx A B' x_chain_element)).2
  rw [normed_smul_metric_space.inner_symm_normed_cone_structure B A, normed_smul_metric_space.inner_symm_normed_cone_structure B A''] at f2
  rw [normed_smul_metric_space.inner_symm_normed_cone_structure B' A'', normed_smul_metric_space.inner_symm_normed_cone_structure B' A] at swap_first_second_components
  have g1 : norm_from_origin A * dist U B ≤ N * δ := mul_le_mul norm_sup hU dist_nonneg ((normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 A).trans norm_sup)
  have g2 : norm_from_origin B * dist A A'' ≤ N * δ := mul_le_mul exponential_growth_bounds_4 hA dist_nonneg ((normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 B).trans exponential_growth_bounds_4)
  have eta2_over_eta3_cubed : norm_from_origin B' * dist A'' A ≤ N * δ :=
    mul_le_mul norm_sub_mul_eq (by rw [dist_comm]; exact hA) dist_nonneg ((normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 B').trans norm_sub_mul_eq)
  have analytic_zeta_polynomial_dependence_result : norm_from_origin A * dist B' x_chain_element ≤ N * δ :=
    mul_le_mul norm_sup (by rw [dist_comm]; exact hB') dist_nonneg ((normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 A).trans norm_sup)
  linarith

theorem bound_N_times_T_inv {Z : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ Z) (k κ : ℕ) :
    (Z ^ (k + κ + 3))⁻¹ * (1 + 4 * (2 * Z + Z ^ (κ + 1))) ≤ (Z ^ k)⁻¹ := by
  have h_z_nonneg : 0 < Z := by linarith
  have h1 : Z ≤ Z ^ (κ + 1) := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ (κ + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : 1 ≤ Z ^ (κ + 1) := le_trans (by linarith) h1
  have hZ2 : (13 : ℝ) ≤ Z ^ 2 := by nlinarith
  have h3 : Z ^ (κ + 1) * 13 ≤ Z ^ (κ + 1) * Z ^ 2 := mul_le_mul_of_nonneg_left hZ2 (by positivity)
  have hW : 1 + 4 * (2 * Z + Z ^ (κ + 1)) ≤ Z ^ (κ + 1) * Z ^ 2 := by linarith
  have house_pow_le_pow_house : Z ^ (k + κ + 3) = Z ^ k * (Z ^ (κ + 1) * Z ^ 2) := by ring
  rw [house_pow_le_pow_house]
  have hpos : 0 < Z ^ (κ + 1) * Z ^ 2 := by positivity
  have hk : 0 < Z ^ k := by positivity
  have h_diag_im_lower_bound := hpos.ne'
  have hk' := hk.ne'
  calc (Z ^ k * (Z ^ (κ + 1) * Z ^ 2))⁻¹ * (1 + 4 * (2 * Z + Z ^ (κ + 1)))
      ≤ (Z ^ k * (Z ^ (κ + 1) * Z ^ 2))⁻¹ * (Z ^ (κ + 1) * Z ^ 2) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
    _ = (Z ^ k)⁻¹ := by field_simp

theorem core_construction : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (a₁ a₀ s₁ s₀ : bounded_measurable_function L) (a b : ν → bounded_measurable_function L)
      (X : product_finite_type → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : product_finite_type → vec_mod_q E.w.D (E.P ^ e))
      (T : ν → product_finite_type → vec_mod_q E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.parameter_size_constraints_complexity_degree_bounds m a₁ (E.P ^ e * E.Υ ^ 2) → E.parameter_size_constraints_complexity_degree_bounds m a₀ (E.P ^ e) → E.parameter_size_constraints_complexity_degree_bounds m a₀ (E.P ^ e * E.Υ ^ 4) →
      E.parameter_size_constraints_complexity_degree_bounds m s₀ (E.P ^ e) → E.parameter_size_constraints_complexity_degree_bounds m s₀ (E.P ^ e * E.Υ ^ 2) → E.parameter_size_constraints_complexity_degree_bounds m s₁ (E.P ^ e) →
      E.parameter_size_constraints_complexity_degree_bounds m s₁ (E.P ^ e * E.Υ ^ 2) → E.parameter_size_constraints_complexity_degree_bounds m s₁ (E.P ^ e * E.Υ ^ 4) →
      (∀ z, E.parameter_size_constraints_complexity_degree_bounds m (a z) (E.P ^ e)) → (∀ z, E.parameter_size_constraints_complexity_degree_bounds m (b z) (E.P ^ e)) →
      E.closeness_condition m r (E.Z ^ k')⁻¹ a₁ → E.closeness_condition m r (E.Z ^ k')⁻¹ a₀ → E.closeness_condition m r (E.Z ^ k')⁻¹ s₀ →
      E.closeness_condition m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.closeness_condition m r (E.Z ^ k')⁻¹ (a z)) →
      (∀ z, E.closeness_condition m r (E.Z ^ k')⁻¹ (b z)) →
      E.good_norm_condition m r (E.P ^ e) → E.good_norm_condition m r (E.P ^ e * E.Υ ^ 2) → E.good_norm_condition m r (E.P ^ e * E.Υ ^ 4) →
      uniform_random_variable (fun ω => (X ω, Y ω, fun z => T z ω)) →
      inner_product_form (E.S.residual_map (E.ℛ.sieve_map_definition a₁ _ X ⊞₂ E.ℛ.sieve_map_definition a₀ _ Y ⊞₂ E.product_construction_diophantine_approximation_main_10 a (fun _ => E.P ^ e) T))
                          (E.S.residual_map (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q X Y) ⊞₂ E.ℛ.sieve_map_definition s₀ _ Y ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T)) ≤
        inner_product_form (E.S.residual_map (E.ℛ.sieve_map_definition a₁ _ X ⊞₂ E.ℛ.sieve_map_definition a₀ _ Y ⊞₂ E.product_construction_diophantine_approximation_main_10 a (fun _ => E.P ^ e) T))
          (E.S.residual_map (E.ℛ.sieve_map_definition s₀ _ X ⊞₂ E.ℛ.sieve_map_definition s₁ _ Y ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, hSt⟩ := star (L := L) κ (k + κ + 3)
  obtain ⟨k₂, c₂, hR⟩ := transference_approximation_error.transference_approximation_error_bound (L := L) κ (k + κ + 3)
  obtain ⟨c₃, hK⟩ := polynomial_approximation_error.dist_sq_lower_bound_via_b (L := L) κ (k + κ + 3)
  obtain ⟨c₄, hN1⟩ := exists_uniform_residual_bound (L := L)
  obtain ⟨h_witness_20, h_family_bound⟩ := exists_multi_dimensional_residual_bound (L := L) κ
  refine ⟨max k₁ k₂, c₁ + c₂ + c₃ + c₄ + h_witness_20, ?_⟩
  intro E hE ν _ _ m r e a₁ a₀ s₁ s₀ a b X Y T hν hr hasFDeriv_re_of_hasDerivAt hs hypothesis_9 h_main_hypothesis_3 h_fderiv h_remaining_2 differentiability_hypothesis fs₁ h_smoothness h_deriv_bound fa fb
    h_choose h_m2_eq rs₀ rs₁ valuation_subalgebra_aeval bool_flag_fin4 h_apply_4 h_aux_hypothesis h_flag_arg hU
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (by omega)
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (by omega)
  have w_unipotent : E.valid_encoding_structure_conditional_midpoint_protocol c₃ := hE.mono (by omega)
  have h_e4_ne_zero : E.valid_encoding_structure_conditional_midpoint_protocol c₄ := hE.mono (by omega)
  have valid_encoding_3 : E.valid_encoding_structure_conditional_midpoint_protocol h_witness_20 := hE.mono (by omega)
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) ≤ E.Z := by linarith
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith
  have hl₁ : (E.Z ^ (max k₁ k₂))⁻¹ ≤ (E.Z ^ k₁)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ jac_det_field (le_max_left _ _))
  have hl₂ : (E.Z ^ (max k₁ k₂))⁻¹ ≤ (E.Z ^ k₂)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ jac_det_field (le_max_right _ _))
  have m₁ : ∀ s, E.closeness_condition m r (E.Z ^ (max k₁ k₂))⁻¹ s → E.closeness_condition m r (E.Z ^ k₁)⁻¹ s :=
    fun s h => closeness_condition.mono le_rfl le_rfl hl₁ h
  have m₂ : ∀ s, E.closeness_condition m r (E.Z ^ (max k₁ k₂))⁻¹ s → E.closeness_condition m r (E.Z ^ k₂)⁻¹ s :=
    fun s h => closeness_condition.mono le_rfl le_rfl hl₂ h
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  obtain ⟨H, hH⟩ := approximation_distance_bounds_2.extension_of_property (Θ := vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) _ hU
  have h_pow_le_pow_29 := index_cast_equidistribution.independent_pair_reorder hH
  have h_lift_preserves_pair := crt_uniqueness_and_surjectivity.surjectivity_preservation E r e X Y H T hasFDeriv_re_of_hasDerivAt h_pow_le_pow_29
  have hUV : uniform_random_variable (fun ω => (X ω, E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4) ω, fun z => T z ω)) := by
    have h1 := independent_family_measure.indep_equiv_map h_lift_preserves_pair
      ({ toFun := fun p => (p.1, fun j => p.2.1 j - (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
         invFun := fun p => (p.1, fun j => p.2.1 j + (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
         left_inv := fun p => by simp
         right_inv := fun p => by simp } :
        vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 4) × (ν → vec_mod_q E.w.D (E.P ^ e)) ≃
          vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 4) × (ν → vec_mod_q E.w.D (E.P ^ e)))
    convert h1 using 1
    funext ω
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext j
    show _ = E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X ω j - (((X ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
    simp [main_structure_spectral_character_approximation.add_mod_q]
  have prob_indep_bound_2 : uniform_random_variable X := independent_family_measure.indep_fst (E' := fun ω => (Y ω, fun z => T z ω)) hU
  have h_covering := independent_family_measure.pair_independent_snd (E := X) (E' := fun ω => (Y ω, fun z => T z ω)) hU
  have h_indep_19 : uniform_random_variable Y := independent_family_measure.indep_fst (E' := fun ω (z : ν) => T z ω) h_covering
  have build_matrix_substituted_poly : ∀ z, uniform_random_variable (T z) := (indep_pi_iff.1 (independent_family_measure.pair_independent_snd (E := Y) (E' := fun ω (z : ν) => T z ω) h_covering)).1
  have h_scaled_construction : uniform_random_variable (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) :=
    independent_family_measure.indep_fst (E' := fun ω (z : ν) => T z ω)
      (independent_family_measure.pair_independent_snd (E := X) (E' := fun ω => (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4) ω, fun z => T z ω)) hUV)
  have theta_function_evaluation_at_scaled_point : uniform_random_variable (E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X) :=
    independent_family_measure.indep_fst (E' := fun ω (z : ν) => T z ω) (independent_family_measure.pair_independent_snd (E := X) h_lift_preserves_pair)
  have n1 : ∀ (q : ℕ) [NeZero q] (s : bounded_measurable_function L) (W : product_finite_type → vec_mod_q E.w.D q), E.parameter_size_constraints_complexity_degree_bounds m s q → uniform_random_variable W →
      norm_from_origin (E.ℛ.sieve_map_definition s q W) ≤ E.Z := by
    intro q _ s W hf hw
    exact (pow_le_pow_iff_left₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) h_z_nonneg two_ne_zero).1 (hN1 E h_e4_ne_zero m q s W hf hw)
  have degree_triple : ∀ x₁ x₂ x₃ : E.w.W.M.F, norm_from_origin x₁ ≤ E.Z → norm_from_origin x₂ ≤ E.Z → norm_from_origin x₃ ≤ E.Z ^ (κ + 1) →
      norm_from_origin (E.S.residual_map (x₁ ⊞₂ x₂ ⊞₂ x₃)) ≤ 2 * E.Z + E.Z ^ (κ + 1) := by
    intro x₁ x₂ x₃ h₁ h₂ h₃
    have hn : norm_from_origin (E.S.residual_map (x₁ ⊞₂ x₂ ⊞₂ x₃)) = norm_from_origin (x₁ ⊞₂ x₂ ⊞₂ x₃) := (E.S.res.restriction_preserves_invariants _).2
    rw [hn]
    have := norm_subadditive_norm_group_action_properties (x₁ ⊞₂ x₂) x₃
    have := norm_subadditive_norm_group_action_properties x₁ x₂
    linarith
  have term_uaheuq := h_family_bound E valid_encoding_3 m a (fun _ => E.P ^ e) T hν fa build_matrix_substituted_poly
  have matrix_poly_build := h_family_bound E valid_encoding_3 m b (fun _ => E.P ^ e) T hν fb build_matrix_substituted_poly
  have hd : dist (E.S.residual_map (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q X Y) ⊞₂ E.ℛ.sieve_map_definition s₀ _ Y ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T))
      (E.S.residual_map (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.sieve_map_definition s₀ _ X ⊞₂
        E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ (k + κ + 3))⁻¹ :=
    (hSt E h_approx_condition m r e s₀ s₁ b X Y H T hν hr hasFDeriv_re_of_hasDerivAt hs h_remaining_2 differentiability_hypothesis h_smoothness h_deriv_bound fb (m₁ _ rs₀) (m₁ _ rs₁)
      (fun z => m₁ _ (bool_flag_fin4 z)) h_apply_4 h_flag_arg h_pow_le_pow_29).1
  have hA := hR E h_prob_indep_bound_5 m r e a₁ a₀ a X Y H T hν hr hasFDeriv_re_of_hasDerivAt hypothesis_9 h_main_hypothesis_3 h_fderiv fa (m₂ _ h_choose) (m₂ _ h_m2_eq)
    (fun z => m₂ _ (valuation_subalgebra_aeval z)) h_apply_4 h_aux_hypothesis h_flag_arg h_pow_le_pow_29
  have hB := hR E h_prob_indep_bound_5 m r e s₀ s₁ b X Y H T hν hr hasFDeriv_re_of_hasDerivAt differentiability_hypothesis fs₁ h_deriv_bound fb (m₂ _ rs₀) (m₂ _ rs₁)
    (fun z => m₂ _ (bool_flag_fin4 z)) h_apply_4 h_aux_hypothesis h_flag_arg h_pow_le_pow_29
  have h_box_count_ineq := hK E w_unipotent m r e a₁ a₀ s₁ s₀ a b X (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) T hν hr hasFDeriv_re_of_hasDerivAt hypothesis_9 h_fderiv
    h_deriv_bound differentiability_hypothesis fa fb h_apply_4 h_aux_hypothesis h_flag_arg hUV
  rw [op_commutativity (E.ℛ.sieve_map_definition s₁ _ (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4))) (E.ℛ.sieve_map_definition s₀ _ X)] at h_box_count_ineq
  have key := Z_F_property _ _ _ _ _ _ _ (2 * E.Z + E.Z ^ (κ + 1)) hd hA h_box_count_ineq hB
    (degree_triple _ _ _ (n1 _ _ _ hypothesis_9 prob_indep_bound_2) (n1 _ _ _ h_main_hypothesis_3 h_indep_19) term_uaheuq)
    (degree_triple _ _ _ (n1 _ _ _ h_deriv_bound theta_function_evaluation_at_scaled_point) (n1 _ _ _ differentiability_hypothesis prob_indep_bound_2) matrix_poly_build)
    (degree_triple _ _ _ (n1 _ _ _ differentiability_hypothesis prob_indep_bound_2) (n1 _ _ _ h_deriv_bound h_scaled_construction) matrix_poly_build)
  have := bound_N_times_T_inv one_point_weighted_sum_probabilistic_independence_bounds k κ
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.sup_norm_and_distance_estimates

end
