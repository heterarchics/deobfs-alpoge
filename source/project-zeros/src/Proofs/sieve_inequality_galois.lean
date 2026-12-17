module
public import Proofs.crt_measure_norm_bounds
public import Proofs.field_lower_bound
public import Proofs.field_element_upper_bounds
public import Proofs.sieve_weighted_sum_bound_2
public import Proofs.measure_bound_galois_approximation
public import Proofs.galois_approximation_fiber

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field product_modulus_lift_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → CoefficientData g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.field_sieve_data sc approximation_step_frobenius_approximation_convergence (q α) (S α).iterative_join}
  {p : place_type_measure_minkowski_constructions L} {s : σ → ℝ} {cS : ℕ}

theorem sieve_inequality_main_field_galois_approximation (ST : auxiliary_structure_for_main_construction w sc g approximation_step_frobenius_approximation_convergence S hi q J p s cS)
    (h_remaining_16 : ∀ α, (S α).morphism_structure (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hspec_applied : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T) (hW : w.supported_by_K_only ^ 10 ≤ sc.T)
    (π : 𝓞 L) (h_pi_2 : p.1.ι π = 0) (pi_ne_zero_2 : π ≠ 0) (h_finset_property : NumberField.house (π : L) ≤ sc.T)
    (h_pi_inv_notin : NumberField.house ((π : L)⁻¹) ≤ sc.T) {η : ℝ}
    (hη : ∀ (U : ∀ α, product_finite_type → vec_mod_q w.D (ST.exponent_bound α)) (divisibility_witness : ∀ α, product_finite_type → vec_mod_q w.D (ST.D α * ST.h ^ 2)),
      uniform_random_variable (fun ω α => (U α ω, divisibility_witness α ω)) →
      dist ((w.pair_equiv_fin_mul p).base_point (w.weighted_operator_sum ST.torsion_character_quotient_representation (fun α => (s α).toNNReal) U ⊞₂
          w.weighted_operator_sum ST.is_special_element_def (fun α => (s α).toNNReal) divisibility_witness))
        ((w.pair_equiv_fin_mul p).base_point (w.weighted_operator_sum ST.torsion_character_quotient_representation (fun α => (s α).toNNReal)
            (fun α ω => U α ω - basis_repr_to_zmod (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (ST.exponent_bound α) (π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (divisibility_witness α ω))) ⊞₂
          w.weighted_operator_sum ST.is_special_element_def (fun α => (s α).toNNReal) divisibility_witness)) ≤ η)
    {theta_value : σ → Type} [∀ α, Fintype (theta_value α)] [∀ α, Nonempty (theta_value α)]
    (X : product_finite_type → ∀ α, vec_mod_q w.D (q α)) (Rx : product_finite_type → ∀ α, theta_value α) (G : product_finite_type → ST.local_data_modular_frame_parameters) (hU : uniform_random_variable (shifted_pair (shifted_pair X Rx) G)) :
    ∃ (Y₀ : product_finite_type → ∀ α, vec_mod_q w.D (ST.D α)) (X'' : product_finite_type → ∀ α, vec_mod_q w.D (q α)),
      uniform_random_variable (shifted_pair (fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α)) G) ∧
      (∀ ω α, X ω α = X'' ω α - basis_repr_to_zmod (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (q α) (π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (Y₀ ω α))) ∧
      ∑ α, s α * (weighted_integral_sum_additive_combinatorics_sieve sc.n (S α).iterative_join (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) -
            single_weight_integral_sum sc.n (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1)) -
          Fintype.card σ * s₀ * (10000 * √(2 * sc.T) * (ST.scale_params_2.e + compute_threshold_T ST) +
            400 * ST.scale_params_2.e * sc.T ^ 2) -
          3 * sc.T * (η + Fintype.card σ * s₀ * (20 * ST.scale_params_2.e + 20 * compute_threshold_T ST)) -
          Fintype.card σ * (70 * ST.scale_params_2.e + 40 * compute_threshold_T ST) * (10 * s₀ * √(Fintype.card σ * z)) ≤
        (w.pair_equiv_fin_mul p).b (w.multi_sieve_apply J fun α ω => X ω α)
          ((w.pair_equiv_fin_mul p).base_point (matrix_patch w.W (fun α ω => X'' ω α) (fun α => (s α).toNNReal) ⊞₂
            build_measure ST s₀ G)) := by
  classical
  have hI : isometry_on_units w.tomasking_structure := field_isometry_holds w.tomasking_structure
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have h_case : w.supported_by_K_only ≤ sc.T := by
    rcases le_total w.supported_by_K_only 1 with h1 | h1
    · linarith
    · exact (le_self_pow₀ h1 (by norm_num : (10 : ℕ) ≠ 0)).trans hW
  have h_constant_bound_2 : w.supported_by_K_only ≤ ST.scale_params_2.T := by rw [ST.t_eq_two_sc_t.2.2.2.2]; linarith
  have h_q_exists_3 : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T := fun α => (hq α).trans hz
  let U : product_finite_type → ∀ α, vec_mod_q w.D (ST.exponent_bound α) := fun ω => (G ω).1
  let V₀ : product_finite_type → ∀ _ : σ, vec_mod_q w.D (ST.h ^ 2) := fun ω => (G ω).2.1
  let H : product_finite_type → ∀ _ : σ, vec_mod_q w.D ST.h := fun ω => (G ω).2.2.1
  let Lt : product_finite_type → ∀ α, vec_mod_q w.D (ST.D α) := fun ω => (G ω).2.2.2
  have hG : shifted_pair U (shifted_pair V₀ (shifted_pair H Lt)) = G := rfl
  have hU' : uniform_random_variable (shifted_pair (shifted_pair X Rx) (shifted_pair U (shifted_pair V₀ (shifted_pair H Lt)))) := by rw [hG]; exact hU
  obtain ⟨Y₀, hv1, global_presentation_existence_conjecture_trivial, h_projection_2, h_four_le_v, h_v_pow_le_x_pow, le_self_pow_six, h_discriminant_eq, h_one_le_pow_15, h_one_le_pow_6, equiv_relabeling, map_homogeneous_eq, phi_u, sigma_exists, sigma_y_prime_eq⟩ :=
    main_existence_theorem_field_valuation_galois (w.basis_poly_term approximation_step_frobenius_approximation_convergence) q ST.exponent_bound (fun _ => ST.h) ST.D (fun _ => π) X Rx U V₀ H Lt hU'
  refine ⟨Y₀, adjust_Z_mod_q (w.basis_poly_term approximation_step_frobenius_approximation_convergence) q ST.exponent_bound (fun _ => ST.h) ST.D (fun _ => π)
    (adjust_X_mod_q (w.basis_poly_term approximation_step_frobenius_approximation_convergence) q ST.exponent_bound (fun _ => ST.h) ST.D (fun _ => π) X U (combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀))
      U V₀, ?_, h_one_le_pow_15, ?_⟩
  · rw [← hG]; exact h_one_le_pow_6
  ·
    set s' : σ → ℝ≥0 := fun α => (s α).toNNReal with hs'
    have hs'₀ : ∀ α, s' α ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
    let divisibility_witness := combine_V0_Y0_mod_DH2 (fun _ => ST.h) ST.D V₀ Y₀
    let Z := adjust_X_mod_q (w.basis_poly_term approximation_step_frobenius_approximation_convergence) q ST.exponent_bound (fun _ => ST.h) ST.D (fun _ => π) X U divisibility_witness
    let W := combine_H_L_Y0_mod_HD (fun _ => ST.h) ST.D H Lt Y₀
    let upper_sub : ∀ α, product_finite_type → vec_mod_q w.D (ST.exponent_bound α) := fun α ω =>
      U ω α - basis_repr_to_zmod (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (ST.exponent_bound α) (π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (divisibility_witness ω α))
    let C_eps_plus_T_pow_plus_r2_term_plus_exp := w.weighted_operator_sum ST.torsion_character_quotient_representation s' (fun α ω => U ω α)
    let e₀ := w.weighted_operator_sum ST.torsion_character_quotient_representation s' upper_sub
    let equiv_element := w.weighted_operator_sum ST.is_special_element_def s' (fun α ω => divisibility_witness ω α)
    let h_stab_elem := w.weighted_operator_sum ST.is_special_element_def s' (fun α ω => add_W_to_mod_DH2 (fun _ => ST.h) ST.D divisibility_witness W ω α)
    let h_finsupp_prop := w.weighted_operator_sum ST.is_special_element_def s' (fun α ω => combine_zmod_components ST V₀ H Lt ω α)
    let κ : (∀ α, vec_mod_q w.D (ST.exponent_bound α)) × (∀ α, vec_mod_q w.D (ST.D α * ST.h ^ 2)) → (∀ α, vec_mod_q w.D (q α)) :=
      fun uy α => basis_repr_to_zmod (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (q α) (lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (uy.1 α)) -
        basis_repr_to_zmod (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (q α) (π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (uy.2 α))
    let κ' : ST.local_data_modular_frame_parameters → (∀ α, vec_mod_q w.D (q α)) :=
      fun gg α => basis_repr_to_zmod (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (q α) (lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (gg.1 α)) -
        basis_repr_to_zmod (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (q α) (π * (ST.D α • lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (gg.2.1 α)))
    let m : (product_finite_type → ∀ α, vec_mod_q w.D (q α)) → w.W.M.F := fun E => matrix_patch w.W (fun α ω => E ω α) s'
    let param_index_for_constant : (product_finite_type → ∀ α, vec_mod_q w.D (q α)) → w.W.M.F := fun E => w.multi_sieve_apply J fun α ω => E ω α
    have hXκ : (fun ω => Z ω + κ (U ω, divisibility_witness ω)) = X := by
      funext ω α
      have := h_discriminant_eq ω α
      simp only [Pi.add_apply, κ]
      rw [this]; abel
    have h_submodule_pow_le : ∀ X' : ∀ α, product_finite_type → vec_mod_q w.D (q α), w.multi_sieve_apply J X' = w.weighted_operator_sum J (fun _ => 1) X' := fun X' => by
      simp only [main_construction_data_additive_combinatorics_sieve.multi_sieve_apply, main_construction_data_additive_combinatorics_sieve.weighted_operator_sum, one_smul]
    have h_diag_eq_pow : Eqv param_index_for_constant := by
      intro g E hE
      simp only [param_index_for_constant, h_submodule_pow_le]
      exact w.operator_sum_equivalence J _ g E hE
    have h_ring_int_ne_zero : ∀ E, uniform_random_variable E → is_nonpositive_on_special_set (param_index_for_constant E) := fun E hE => by
      simp only [param_index_for_constant, h_submodule_pow_le]
      exact w.operator_sum_in_cone J _ hE
    have indep_of_pair_snd : uniform_random_variable G := independent_family_measure.pair_independent_snd hU
    have hX : uniform_random_variable X := independent_family_measure.indep_fst (independent_family_measure.indep_fst hU)
    have h_proper_action_27 : uniform_random_variable U := by
      have h' : uniform_random_variable (shifted_pair U (shifted_pair V₀ (shifted_pair H Lt))) := by rw [hG]; exact indep_of_pair_snd
      exact independent_family_measure.indep_fst h'
    have h_indep_family_3 : uniform_random_variable divisibility_witness := independent_family_measure.indep_fst (independent_family_measure.pair_independent_snd (independent_family_measure.pair_independent_snd h_projection_2))
    have h_proper_analytic_21 : uniform_random_variable (add_W_to_mod_DH2 (fun _ => ST.h) ST.D divisibility_witness W) := by
      rw [← sigma_y_prime_eq]; exact h_indep_family_3.loc_action equiv_relabeling
    obtain ⟨hn1, hn2, hn3, h_n_ge_four, filtration_weight⟩ := four_t40_bounds_and_card_log_bound ST h_q_exists_3 h_finset_property hW
    obtain ⟨h_construction_field, h_galois_approx, galois_approx_bound_2, galois_approx_data, field_approx_result⟩ := main_conclusion_truncated ST h_q_exists_3 h_finset_property hW X Rx U V₀ H Lt Y₀ hv1
    obtain ⟨collision_bound_result, im_beta_pos⟩ := main_density_bound ST X Rx U V₀ H Lt Y₀ hv1
    obtain ⟨h_fiber_bound, h_fiber_bound_2⟩ := with_pi_and_fiber_bound ST (π := π) X Rx U V₀ H Lt Y₀ hv1 equiv_relabeling map_homogeneous_eq phi_u sigma_exists sigma_y_prime_eq
    have proper_analytic_data_19 : uniform_random_variable (fun ω α => upper_sub α ω) := h_galois_approx
    have proper_analytic_action_12 : uniform_random_variable (combine_zmod_components ST V₀ H Lt) := collision_bound_result
    have proper_action_4 : uniform_random_variable (shifted_pair Z (shifted_pair G Y₀)) := by rw [← hG]; exact global_presentation_existence_conjecture_trivial
    have hZU : uniform_random_variable (shifted_pair Z (shifted_pair U (shifted_pair divisibility_witness W))) := h_projection_2
    have h_u_le_range_g : measurable_wrt U G := by rw [← hG]; exact h_four_le_v
    have h_aeval_eq_y : measurable_wrt divisibility_witness (shifted_pair G Y₀) := by rw [← hG]; exact h_v_pow_le_x_pow
    have h_sign_zmod2 : measurable_wrt W (shifted_pair G Y₀) := by rw [← hG]; exact le_self_pow_six
    have heU : stabilizer_of_coloring U C_eps_plus_T_pow_plus_r2_term_plus_exp := w.weighted_combination_independent ST.torsion_character_quotient_representation s' h_proper_action_27
    have he₀ : stabilizer_of_coloring (shifted_pair U divisibility_witness) e₀ := by
      refine (w.weighted_combination_independent ST.torsion_character_quotient_representation s' proper_analytic_data_19).mono ?_
      intro ω ω' h
      have h1 : U ω = U ω' := (Prod.ext_iff.1 h).1
      have h2 : divisibility_witness ω = divisibility_witness ω' := (Prod.ext_iff.1 h).2
      funext α
      simp only [upper_sub, h1, h2]
    have h_stabilizer_16 : stabilizer_of_coloring divisibility_witness equiv_element := w.weighted_combination_independent ST.is_special_element_def s' h_indep_family_3
    have h_e_prime_3 : stabilizer_of_coloring (shifted_pair divisibility_witness W) h_stab_elem := by
      refine (w.weighted_combination_independent ST.is_special_element_def s' h_proper_analytic_21).mono ?_
      intro ω ω' h
      have h1 : divisibility_witness ω = divisibility_witness ω' := congrArg Prod.fst h
      have h2 : W ω = W ω' := congrArg Prod.snd h
      funext α j
      change divisibility_witness ω α j + (((W ω α j).val : ℕ) : ZMod _) = divisibility_witness ω' α j + (((W ω' α j).val : ℕ) : ZMod _)
      rw [h1, h2]
    have h_stabilizer_23 : stabilizer_of_coloring G h_finsupp_prop := by
      refine (w.weighted_combination_independent ST.is_special_element_def s' proper_analytic_action_12).mono ?_
      intro ω ω' h
      funext α
      show combine_zmod_components ST V₀ H Lt ω α = combine_zmod_components ST V₀ H Lt ω' α
      have e : ∀ o, combine_zmod_components ST V₀ H Lt o =
          combine_zmod_components ST (fun _ => (G o).2.1) (fun _ => (G o).2.2.1) (fun _ => (G o).2.2.2) ω := fun o => rfl
      rw [e ω, e ω', h]
    have h_nonneg_prod_7 : is_nonpositive_on_special_set C_eps_plus_T_pow_plus_r2_term_plus_exp := w.operator_sum_in_cone ST.torsion_character_quotient_representation s' h_proper_action_27
    have h_e0_pos : is_nonpositive_on_special_set e₀ := w.operator_sum_in_cone ST.torsion_character_quotient_representation s' proper_analytic_data_19
    have h_nonpos_special_5 : is_nonpositive_on_special_set equiv_element := w.operator_sum_in_cone ST.is_special_element_def s' h_indep_family_3
    have h_nonpos : is_nonpositive_on_special_set h_stab_elem := w.operator_sum_in_cone ST.is_special_element_def s' h_proper_analytic_21
    have h_nonpositive_set : is_nonpositive_on_special_set h_finsupp_prop := w.operator_sum_in_cone ST.is_special_element_def s' proper_analytic_action_12
    have h_sigma_6 : equiv_relabeling • equiv_element = h_stab_elem := by
      have := w.operator_sum_equivalence ST.is_special_element_def s' equiv_relabeling divisibility_witness h_indep_family_3
      exact this.trans (by rw [sigma_y_prime_eq])
    have eta_bound : dist ((w.pair_equiv_fin_mul p).base_point (C_eps_plus_T_pow_plus_r2_term_plus_exp ⊞₂ equiv_element)) ((w.pair_equiv_fin_mul p).base_point (e₀ ⊞₂ equiv_element)) ≤ η := by
      have h_proper_analytic_6 : uniform_random_variable (shifted_pair U (shifted_pair divisibility_witness W)) := independent_family_measure.pair_independent_snd h_projection_2
      obtain ⟨extension_defect, hYW, h_prob_indep_21⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_proper_analytic_6
      obtain ⟨h_r_bound_le_qy, -, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hYW
      have hUY : uniform_random_variable (shifted_pair U divisibility_witness) :=
        indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨extension_defect, h_r_bound_le_qy, h_prob_indep_21.mono (independent_family_measure.indep_self U) (independent_family_measure.indep_left divisibility_witness W)⟩
      let e : (∀ α, vec_mod_q w.D (ST.exponent_bound α)) × (∀ α, vec_mod_q w.D (ST.D α * ST.h ^ 2)) ≃
          ∀ α, vec_mod_q w.D (ST.exponent_bound α) × vec_mod_q w.D (ST.D α * ST.h ^ 2) :=
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact hη (fun α ω => U ω α) (fun α ω => divisibility_witness ω α) (independent_family_measure.indep_equiv_map hUY e)
    have hT : ST.scale_params_2.T = 2 * sc.T := ST.t_eq_two_sc_t.2.2.2.2
    have h_symplectic_2 : (∑ α, s α * weighted_integral_sum_additive_combinatorics_sieve sc.n (S α).iterative_join (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) -
        Fintype.card σ * s₀ * (10000 * √(2 * sc.T) * (ST.scale_params_2.e + compute_threshold_T ST))) ≤
        inner_product_form (param_index_for_constant fun ω => Z ω + κ (U ω, divisibility_witness ω)) ((e₀ ⊞₂ equiv_element) ⊞₂ m Z) := by
      have hpg := w.lower_bound_sum_of_products ST.h_approx_field h_constant_bound_2 ST.torsion_character_quotient_representation ST.is_special_element_def hs'₀ (fun α ω => X ω α) (fun α ω => Z ω α) upper_sub
        (fun α ω => divisibility_witness ω α) h_construction_field galois_approx_bound_2 galois_approx_data hn1 field_approx_result
      have e2 : param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω)) = w.multi_sieve_apply ST.h_approx_field (fun α ω => X ω α) := by
        rw [hXκ]; simp only [param_index_for_constant, main_construction_data_additive_combinatorics_sieve.multi_sieve_apply, ST.operator_J_as_sum_of_X]
      rw [e2]
      have hn : ST.scale_params_2.n = sc.n := ST.t_eq_two_sc_t.2.1
      have hs0 : ∀ α, 0 ≤ s α := fun α => by
        rcases hs α with h | h
        · exact h.ge
        · exact (div_nonneg g.beta_pos_x.le (by linarith)).trans h.1
      have hsum : ∑ α, ((s' α : ℝ≥0) : ℝ) * weighted_integral_sum_additive_combinatorics_sieve ST.scale_params_2.n (S α).iterative_join
            (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) =
          ∑ α, s α * weighted_integral_sum_additive_combinatorics_sieve sc.n (S α).iterative_join (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) := by
        rw [hn]; congr 1; funext α; rw [hs', Real.coe_toNNReal _ (hs0 α)]
      simp only [compute_threshold_T]
      rw [hsum, hT] at hpg
      rw [hT]
      exact hpg
    have ho : dist (param_index_for_constant (loc_action equiv_relabeling fun ω => Z ω + κ (U ω, divisibility_witness ω)) ⊞₂ kernel_quotient_path_construction w.W W)
        (param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω)) ⊞₂ kernel_quotient_path_construction w.W W) ≤
        Fintype.card σ * (70 * ST.scale_params_2.e + 40 * compute_threshold_T ST) := by
      have h_comp_data : ∀ α, uniform_random_variable (fun ω => loc_action equiv_relabeling X ω α) := (indep_pi_iff.1 (hX.loc_action equiv_relabeling)).1
      have hps := w.filter_shifted_sum_distance_bound ST.h_approx_field h_constant_bound_2 (fun α ω => X ω α) (fun α ω => loc_action equiv_relabeling X ω α) (fun α ω => W ω α) h_n_ge_four
        h_fiber_bound h_comp_data (fun α d => -(π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) d)) hn1 filtration_weight (fun α => (h_fiber_bound_2 α).trans hn2)
      have e1 : param_index_for_constant (loc_action equiv_relabeling fun ω => Z ω + κ (U ω, divisibility_witness ω)) = w.multi_sieve_apply ST.h_approx_field (fun α ω => loc_action equiv_relabeling X ω α) := by
        rw [hXκ]; simp only [param_index_for_constant, main_construction_data_additive_combinatorics_sieve.multi_sieve_apply, ST.operator_J_as_sum_of_X]
      have e2 : param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω)) = w.multi_sieve_apply ST.h_approx_field (fun α ω => X ω α) := by
        rw [hXκ]; simp only [param_index_for_constant, main_construction_data_additive_combinatorics_sieve.multi_sieve_apply, ST.operator_J_as_sum_of_X]
      rw [e1, e2]
      exact hps
    have ho' : dist h_stab_elem h_finsupp_prop ≤ Fintype.card σ * s₀ * (20 * ST.scale_params_2.e + 20 * compute_threshold_T ST) :=
      w.dist_bound_similar_configurations ST.is_special_element_def h_constant_bound_2 hs'₀ (fun α ω => add_W_to_mod_DH2 (fun _ => ST.h) ST.D divisibility_witness W ω α)
        (fun α ω => combine_zmod_components ST V₀ H Lt ω α) (indep_pi_iff.1 h_proper_analytic_21).1 (indep_pi_iff.1 proper_analytic_action_12).1 hn1
        (fun α => (im_beta_pos α).trans hn3)
    have h_gamma_bound_7 : ∀ B : partition_block, B.Is W → -(∑ α, s α * single_weight_integral_sum sc.n
        (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) +
        Fintype.card σ * s₀ * (400 * ST.scale_params_2.e * sc.T ^ 2)) ≤ inner_product_form h_stab_elem (B.tag_negate w.W) :=
      fun B hB => lower_bound_on_sieve_sum ST hσ hs hs₀ hq hz _ (indep_pi_iff.1 h_proper_analytic_21).1 W B hB
    have h_kernel_cond : norm_from_origin ((C_eps_plus_T_pow_plus_r2_term_plus_exp ⊞₂ h_stab_elem) ⊞₂ m Z) ≤ 10 * s₀ * √(Fintype.card σ * z) :=
      main_measure_bound_field_galois_approximation ST h_remaining_16 hf hP hσ hs hs₀ hspec_applied hq hz (fun α ω => U ω α) h_proper_action_27
        (fun α ω => add_W_to_mod_DH2 (fun _ => ST.h) ST.D divisibility_witness W ω α) h_proper_analytic_21 Z (independent_family_measure.indep_fst hZU)
    have key := field_lower_bound_estimate hI p m (weighted_sum_equivalence s') (tower_eval_le_scaled hs'₀) (fun E hE => tower_eval_bound s' hE) param_index_for_constant h_diag_eq_pow h_ring_int_ne_zero
      Z G Y₀ U divisibility_witness W proper_action_4 hZU h_u_le_range_g h_aeval_eq_y h_sign_zmod2 heU he₀ h_stabilizer_16 h_e_prime_3 h_stabilizer_23 h_nonneg_prod_7 h_e0_pos h_nonpos_special_5 h_nonpos h_nonpositive_set κ κ' equiv_relabeling map_homogeneous_eq phi_u
      sigma_exists h_sigma_6 eta_bound h_symplectic_2 ho ho' h_gamma_bound_7 h_kernel_cond
    have hB : param_index_for_constant (fun ω => Z ω + κ (U ω, divisibility_witness ω)) = w.multi_sieve_apply J fun α ω => X ω α := by
      simp only [param_index_for_constant]; congr 1; funext α ω; exact congrFun (congrFun hXκ ω) α
    have hM : m (fun ω => Z ω + κ' (G ω)) = matrix_patch w.W (fun α ω => adjust_Z_mod_q (w.basis_poly_term approximation_step_frobenius_approximation_convergence) q ST.exponent_bound (fun _ => ST.h)
        ST.D (fun _ => π) Z U V₀ ω α) s' := by
      simp only [m]; congr 1; funext α ω; simp only [Pi.add_apply, κ', adjust_Z_mod_q]; abel
    have hR : (C_eps_plus_T_pow_plus_r2_term_plus_exp ⊞₂ h_finsupp_prop) ⊞₂ s₀ • kernel_quotient_path_construction w.W G = build_measure ST s₀ G := rfl
    rw [hB, hM, hR] at key
    have hN : norm_from_origin (w.multi_sieve_apply J fun α ω => X ω α) ≤ 3 * sc.T :=
      bound_J_X_norm ST h_remaining_16 hf hP hσ hs hs₀ hspec_applied hq hz (fun α ω => X ω α) hX
    have h_cc_nonzero : 0 ≤ η := dist_nonneg.trans eta_bound
    have hΦ : 0 ≤ compute_threshold_T ST := Real.sqrt_nonneg _
    have he'' : 0 < ST.scale_params_2.e := ST.scale_params_2.chain_edge_lengths_positive
    have h_nonneg_48 : 0 ≤ (Fintype.card σ : ℝ) * s₀ * (20 * ST.scale_params_2.e + 20 * compute_threshold_T ST) := by positivity
    have h_last_component_37 : norm_from_origin (w.multi_sieve_apply J fun α ω => X ω α) * (η + Fintype.card σ * s₀ * (20 * ST.scale_params_2.e + 20 * compute_threshold_T ST)) ≤
        3 * sc.T * (η + Fintype.card σ * s₀ * (20 * ST.scale_params_2.e + 20 * compute_threshold_T ST)) :=
      mul_le_mul_of_nonneg_right hN (by linarith)
    have hsum : ∑ α, s α * (weighted_integral_sum_additive_combinatorics_sieve sc.n (S α).iterative_join (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) -
          single_weight_integral_sum sc.n (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1)) =
        ∑ α, s α * weighted_integral_sum_additive_combinatorics_sieve sc.n (S α).iterative_join (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) -
          ∑ α, s α * single_weight_integral_sum sc.n (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) := by
      rw [← Finset.sum_sub_distrib]; congr 1; funext α; ring
    rw [hsum]
    nlinarith [key, h_last_component_37]

end additive_combinatorics_sieve.Field.field_galois_approximation
