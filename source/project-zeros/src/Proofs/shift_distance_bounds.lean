module

public import Proofs.le_act_box_mod_quotient
public import Proofs.tower_transform_y_functional
public import Proofs.finset_sum_pairing_identities
public import Proofs.independence_factorization
public import Proofs.independence_norm_bounds
public import Proofs.shifted_convolution_bound
public import Proofs.event_probability_bounds
public import Proofs.quadratic_form_distance_bounds
public import Proofs.box_shift_independence
public import Proofs.inner_product_boxplus_ops
public import Proofs.normed_cone_structure
public import Proofs.convex_finsum_properties
public import Proofs.probabilistic_independence_bounds_4

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds.triple_composition_distance_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.canonical_submodule_pair.box_surjectivity_constructions


namespace shift_distance_and_independence_bounds

theorem dist_shift_bound_shift_distance_and_independence_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} (u v b F : w.A.M.F) {ε : ℝ} (hd : dist (v ⊞₂ F) b ≤ ε)
    (hip : inner_product_form b u ≤ inner_product_form F u) :
    dist ((u ⊞₂ v) ⊞₂ F) (b ⊞₂ u) ^ 2 ≤ 2 * norm_from_origin u * ε + ε ^ 2 - 2 * inner_product_form u v := by
  have h1 : dist ((u ⊞₂ v) ⊞₂ F) (v ⊞₂ F) ≤ norm_from_origin u := by
    have h := normed_smul_metric_space.op_lipschitz (u ⊞₂ v) F v F
    have h' := normed_smul_metric_space.op_lipschitz u v 0 v
    rw [normed_smul_metric_space.midpoint_zero_left, dist_self, add_zero] at h'
    rw [dist_self, add_zero] at h
    exact h.trans h'
  have hA : 0 ≤ dist ((u ⊞₂ v) ⊞₂ F) b := dist_nonneg
  have h2 : dist ((u ⊞₂ v) ⊞₂ F) b ≤ norm_from_origin u + ε :=
    (dist_triangle _ (v ⊞₂ F) _).trans (add_le_add h1 hd)
  have h3 : dist ((u ⊞₂ v) ⊞₂ F) b ^ 2 ≤ (norm_from_origin u + ε) ^ 2 := pow_le_pow_left₀ hA h2 2
  have e1 := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure ((u ⊞₂ v) ⊞₂ F) (b ⊞₂ u)
  have e2 := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure ((u ⊞₂ v) ⊞₂ F) b
  have eval_rename_sum_inr_eq_aeval_map := normed_smul_metric_space.norm_sq_expansion b u
  have i_two_ge_one := normed_smul_metric_space.additive_pairing ((u ⊞₂ v) ⊞₂ F) b u
  have alpha_plus_three_le_two_pow_i_two := normed_smul_metric_space.additive_pairing u (u ⊞₂ v) F
  have index_type_d_lower_bound_one := entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities.inner_op_left u v
  have c1 := normed_smul_metric_space.inner_symm_normed_cone_structure ((u ⊞₂ v) ⊞₂ F) u
  have c2 := normed_smul_metric_space.inner_symm_normed_cone_structure F u
  linarith

theorem indep_lo_up_box {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : root_continuity_and_factorization Pl h_pl_type σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {X : product_finite_type → Box Q} (hX : uniform_random_variable X) (π : Pl) :
    Indep (fun o => X o (e.lo π)) (fun o => X o (e.up π)) := by
  classical
  have hsplit : uniform_random_variable (shifted_pair (fun o (i : {α // α = e.lo π}) => X o i)
      (fun o (i : {α // ¬ α = e.lo π}) => X o i)) :=
    independent_family_measure.indep_equiv_map hX (Equiv.piEquivPiSubtypeProd (fun α => α = e.lo π) fun α => ZMod (Q α))
  have kernel_nonzero_2 : e.up π ≠ e.lo π := fun h => by
    have h' := e.injective h
    simp at h'
  refine (indep_pair_iff_probabilistic_independence_bounds_3.1 hsplit).2.2.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · exact congrFun h ⟨e.lo π, rfl⟩
  · exact congrFun h ⟨e.up π, kernel_nonzero_2⟩

theorem dist_Y_shift_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] {e : root_continuity_and_factorization Pl h_pl_type σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.rescale_modulus a Q α)] (h_log_deriv : e.parameter_constraints_modular_lift_approximations a Q) (main_implication_one_holds_number_theoretic_transfer : a ≤ 2) (hT : zmod_equidistribution_main.sieve_condition sc) (hlo : 3 ≤ sc.lo)
    (pair_second_component : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.field_sieve_data sc (e.rescale_modulus a Q α) (st' α)) (h_approx_cond_12 : ∀ π, w.field_sieve_data sc (Q (e.lo π)) (st' (e.lo π)))
    (X : product_finite_type → Box (e.rescale_modulus a Q)) (hX : uniform_random_variable X) (π : Pl) :
    dist ((h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => lifted_coordinate_map e a π (X o)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => X o (e.up π)))
      ((J' (e.lo π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => X o (e.lo π)) ⊞₂
        kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => X o (e.up π))) ≤ 50 * sc.e := by
  classical
  have h_analytic_at_2 : ∀ α, uniform_random_variable fun o => X o α := (indep_pi_iff.1 hX).1
  have hI := indep_lo_up_box (e := e) hX π
  have ideal_restriction_norm_bound : uniform_random_variable fun o => lifted_coordinate_map e a π (X o) :=
    composition_preserves_property_predicate_height_bounds (lifted_coordinate_surjective e h_log_deriv π) X hX
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have hqa : e.rescale_modulus a Q (e.up π) = a * Q (e.up π) := by simp [root_continuity_and_factorization.rescale_modulus, root_continuity_and_factorization.up]
  have h_interp_bound : e.rescale_modulus a Q (e.lo π) = Q (e.lo π) / a := by simp [root_continuity_and_factorization.rescale_modulus, root_continuity_and_factorization.lo]
  have hcop : ∀ P ∈ sc.ω.S, Nat.Coprime a P := fun P hP => by
    have h3 : (3 : ℝ) ≤ ((P : ℕ) : ℝ) := hlo.trans (sc.scaled_component_has P hP).1
    rcases (show a = 1 ∨ a = 2 by have := h_log_deriv.1; omega) with h | h
    · rw [h]; exact Nat.coprime_one_left _
    · rw [h]
      refine (Nat.coprime_primes Nat.prime_two P.2).2 fun h2 => ?_
      have : ((P : ℕ) : ℝ) = 2 := by exact_mod_cast h2.symm
      linarith
  have hcard : (Fintype.card (ZMod (e.rescale_modulus a Q (e.up π))) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card, hqa]
    have h_log_height_nonneg_2 : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hQe : (Q (e.up π) : ℝ) ≤ Real.exp (sc.T ^ (1 / 1000 : ℝ)) := by
      rw [← Real.exp_log h_log_height_nonneg_2]; exact Real.exp_le_exp.2 (pair_second_component _)
    have ha : (a : ℝ) ≤ Real.exp 1 := by
      have : (a : ℝ) ≤ 2 := by exact_mod_cast main_implication_one_holds_number_theoretic_transfer
      linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_one_gt_d9]
    have lam_ge_hundred : (100 : ℝ) ≤ sc.T :=
      calc (100 : ℝ) = 10 ^ 2 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ sc.T := hT.1
    have monic_root_height_bound := zmod_equidistribution_main.independence_norm_misc.root_le_half_for_large_T lam_ge_hundred
    push_cast
    calc (a : ℝ) * Q (e.up π) ≤ Real.exp 1 * Real.exp (sc.T ^ (1 / 1000 : ℝ)) :=
          mul_le_mul ha hQe h_log_height_nonneg_2.le (Real.exp_pos _).le
      _ = Real.exp (1 + sc.T ^ (1 / 1000 : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (by linarith)
  have hpr : probability_x (fun o => lift_vec_to_O (fun o => lifted_coordinate_map e a π (X o)) o ≠
      (((X o (e.up π)).val % a : ℕ) : ℤ) + a * lift_vec_to_O (fun o => X o (e.lo π)) o) ≤ sc.τ / 4 := by
    have heq : ∀ o, lift_vec_to_O (fun o => lifted_coordinate_map e a π (X o)) o =
        (((X o (e.up π)).val % a : ℕ) : ℤ) + a * lift_vec_to_O (fun o => X o (e.lo π)) o := by
      intro o
      have boolean_component_weight : (X o (e.lo π)).val < Q (e.lo π) / a := by
        exact (ZMod.val_lt (X o (e.lo π))).trans_eq h_interp_bound
      have hr : (X o (e.up π)).val % a < a := Nat.mod_lt _ h_log_deriv.1
      have hdvd : a * (Q (e.lo π) / a) = Q (e.lo π) := Nat.mul_div_cancel' (h_log_deriv.2 π)
      have hlt : a * (X o (e.lo π)).val + (X o (e.up π)).val % a < Q (e.lo π) := by
        have : a * (X o (e.lo π)).val + a ≤ a * (Q (e.lo π) / a) := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ boolean_component_weight
        omega
      simp only [lift_vec_to_O, lifted_coordinate_map, root_continuity_and_factorization.lifted_coordinate, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      push_cast; ring
    rw [modular_update_probability.prob_of_false (fun o ho => ho (heq o))]
    linarith [sc.tau_positive_2]
  exact jacobian_chart_compatibility_lifting.shifted_convolution_distance_bound_zeta_approximation_and_discrepancy w (h_approx_cond_12 π) (J' (e.lo π)) h_log_deriv.1 hcop (h_analytic_at_2 _).1 hcard (h_analytic_at_2 _) hI
    (fun L : ZMod (e.rescale_modulus a Q (e.up π)) => ((L.val % a : ℕ) : ℤ)) ideal_restriction_norm_bound hpr

end shift_distance_and_independence_bounds

namespace cubic_root_distance_bound

theorem dist_cubic_root_bound {T e d nu fin_function_fin_equiv_combinatorics nu_2 : ℝ} (h_t_lower_bound_8 : (2700 : ℝ) ≤ T) (he0 : 0 ≤ e) (he : e ≤ T ^ (-20 : ℝ))
    (h_v_nonneg : 0 ≤ nu) (norm_sq_eq_3 : nu ^ 2 ≤ 2 * T ^ (1 / 1000 : ℝ)) (fin_func_nonneg : 0 ≤ fin_function_fin_equiv_combinatorics)
    (norm_sq_le_bound : fin_function_fin_equiv_combinatorics ^ 2 ≤ 2 * T ^ (1 / 1000 : ℝ)) (hip : -(50 * e * fin_function_fin_equiv_combinatorics) ≤ nu_2) (moller_character_formula : 0 ≤ d)
    (hsq : d ^ 2 ≤ 2 * nu * (50 * e) + (50 * e) ^ 2 - 2 * nu_2) :
    d ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have monic_root_height_bound : T ^ (1 / 1000 : ℝ) ≤ T := by
    have := Real.rpow_le_rpow_of_exponent_le analytic_approx (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h_indep_family_2 : 2 * T ≤ T ^ 2 := by nlinarith
  have h_nu_le_t : nu ≤ T := by
    rw [← Real.sqrt_sq h_v_nonneg, ← Real.sqrt_sq valuation_subring_integral.le]; exact Real.sqrt_le_sqrt (by linarith)
  have h_le_t_8 : fin_function_fin_equiv_combinatorics ≤ T := by
    rw [← Real.sqrt_sq fin_func_nonneg, ← Real.sqrt_sq valuation_subring_integral.le]; exact Real.sqrt_le_sqrt (by linarith)
  have h_e2_nonneg : e * T ^ 20 ≤ 1 := by
    have h1 : T ^ (-20 : ℝ) = (T ^ 20)⁻¹ := by
      rw [Real.rpow_neg valuation_subring_integral.le]; norm_cast
    have h2 := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ T ^ 20)
    rwa [h1, inv_mul_cancel₀ (by positivity)] at h2
  have he1 : e ≤ 1 := by
    have : (1 : ℝ) ≤ T ^ 20 := one_le_pow₀ analytic_approx
    nlinarith
  have apply_bound_lemma : (2700 : ℝ) ≤ T ^ 17 := h_t_lower_bound_8.trans (le_self_pow₀ analytic_approx (by norm_num))
  have h_ratio_bound_6 : 2700 * e * T ^ 3 ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left apply_bound_lemma (by positivity : (0 : ℝ) ≤ e * T ^ 3)
    have e1 : e * T ^ 3 * T ^ 17 = e * T ^ 20 := by ring
    linarith
  have modular_difference_expression_derivative : d ^ 2 ≤ 2700 * e * T := by
    have h1 := mul_le_mul_of_nonneg_left h_nu_le_t (by positivity : (0 : ℝ) ≤ e)
    have h2 := mul_le_mul_of_nonneg_left h_le_t_8 (by positivity : (0 : ℝ) ≤ e)
    have h3 : e * e ≤ e * T := mul_le_mul_of_nonneg_left (by linarith) he0
    nlinarith
  have hs : 2700 * e * T ≤ (T⁻¹) ^ 2 := by
    rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    have : 2700 * e * T * T ^ 2 = 2700 * e * T ^ 3 := by ring
    linarith
  have hTi : T⁻¹ ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_moller : d ≤ T⁻¹ := by
    rw [← Real.sqrt_sq moller_character_formula, ← Real.sqrt_sq (inv_pos.2 valuation_subring_integral).le]; exact Real.sqrt_le_sqrt (by linarith)
  exact h_moller.trans hTi

end cubic_root_distance_bound

theorem dist_triple_composition_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_pl_type] {e : root_continuity_and_factorization Pl h_pl_type σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.rescale_modulus a q α)] [∀ α, NeZero (e.rescale_modulus a Q α)] (ha : e.parameter_constraints_modular_lift_approximations a q) (h_log_deriv : e.parameter_constraints_modular_lift_approximations a Q) (main_implication_one_holds_number_theoretic_transfer : a ≤ 2)
    (hT : zmod_equidistribution_main.sieve_condition sc) (hlo : 3 ≤ sc.lo) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (term_odirzr : 1 ≤ Hn) (sieve_nonzero_cond : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (left_kernel_of_one_minus_eps : 4 ≤ J)
    (h_bound_71 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (pair_second_component : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.field_sieve_data sc (e.rescale_modulus a Q α) (st' α)) (h_approx_cond_12 : ∀ π, w.field_sieve_data sc (Q (e.lo π)) (st' (e.lo π)))
    (X : product_finite_type → Box (e.rescale_modulus a Q)) (hX : uniform_random_variable X) (π : Pl) :
    dist (((J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => X o (e.up π)) ⊞₂
          (h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => lifted_coordinate_map e a π (X o))) ⊞₂
          kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => X o (e.up π)))
      (((J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => X o (e.up π)) ⊞₂
          (J' (e.lo π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => X o (e.lo π))) ⊞₂
          kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => X o (e.up π))) ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := by

  classical
  have h_analytic_at_2 : ∀ α, uniform_random_variable fun o => X o α := (indep_pi_iff.1 hX).1
  have hI := shift_distance_and_independence_bounds.indep_lo_up_box (e := e) hX π
  have h_loc_7 : Loc (fun o => X o (e.up π)) := (h_analytic_at_2 _).1
  have ideal_restriction_norm_bound : uniform_random_variable fun o => lifted_coordinate_map e a π (X o) := composition_preserves_property_predicate_height_bounds (lifted_coordinate_surjective e h_log_deriv π) X hX
  have stabilizer_fixed_point_3 : stabilizer_of_coloring (fun o => X o (e.up π)) ((J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => X o (e.up π))) :=
    (J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.fix _ (h_analytic_at_2 _)
  have stabilizer_fix : stabilizer_of_coloring (fun o => X o (e.lo π)) ((J' (e.lo π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => X o (e.lo π))) :=
    (J' (e.lo π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.fix _ (h_analytic_at_2 _)
  have nonpos_on_special_11 : is_nonpositive_on_special_set ((J' (e.lo π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => X o (e.lo π))) :=
    zero_implies_vanishing_under_hypothesis w.A.prod ((J' (e.lo π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.mean _ (h_analytic_at_2 _))
  have stabilizer_fixed_point_4 : stabilizer_of_coloring (fun o => X o (e.up π)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => X o (e.up π))) := W_Z_satisfies_predicate h_loc_7
  have hb := convex_finset_sum_and_digit_independence.inner_bary_indep hI nonpos_on_special_11 stabilizer_fix stabilizer_fixed_point_4 stabilizer_fixed_point_3
  have h_deriv_2 := (dist_add_indep_eq hI nonpos_on_special_11 stabilizer_fix stabilizer_fixed_point_4 stabilizer_fixed_point_3).2
  have has_deriv_re := (dist_add_indep_eq hI nonpos_on_special_11 stabilizer_fix stabilizer_fixed_point_3 stabilizer_fixed_point_4).2
  have quad_bound : ∀ π, sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π) := fun π =>
    le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) term_odirzr) (Nat.cast_nonneg _))
      (h_bound_71 π)
  have box_extension_bound := shift_distance_and_independence_bounds.dist_Y_shift_bound h_log_deriv main_implication_one_holds_number_theoretic_transfer hT hlo pair_second_component J' h_approx_cond_12 X hX π
  have hip := shifted_box_entropy_bound.entropy_bound_for_shifted_box h_log_deriv main_implication_one_holds_number_theoretic_transfer hT hlo quad_bound pair_second_component J' h_approx_cond_12 X hX π
  have hsq := shift_distance_and_independence_bounds.dist_shift_bound_shift_distance_and_independence_bounds ((J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => X o (e.up π)))
    ((h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => lifted_coordinate_map e a π (X o)))
    ((J' (e.lo π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => X o (e.lo π)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => X o (e.up π)))
    (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => X o (e.up π))) box_extension_bound hb.le
  rw [← h_deriv_2, normed_smul_metric_space.op_commutativity (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => X o (e.up π))), has_deriv_re, normed_smul_metric_space.op_commutativity
    ((J' (e.lo π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => X o (e.lo π)))] at hsq
  have norm_sq_eq_3 := zmod_equidistribution_main.distance_bounds_composed_maps.quadratic_form_bound_distance_bounds_composed_maps hT (J' (e.up π)) (h_analytic_at_2 (e.up π))
  have norm_sq_le_bound := zmod_equidistribution_main.distance_bounds_composed_maps.quadratic_form_bound_distance_bounds_composed_maps hT (h_approx_cond_12 π) ideal_restriction_norm_bound
  have h_lower_bound_10 : (2700 : ℝ) ≤ sc.T :=
    calc (2700 : ℝ) ≤ 10 ^ 4 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := hT.1
  exact cubic_root_distance_bound.dist_cubic_root_bound h_lower_bound_10 sc.chain_edge_lengths_positive.le hT.2.2 (norm_nonneg_normed_cone_structure_3 _) norm_sq_eq_3 (norm_nonneg_normed_cone_structure_3 _) norm_sq_le_bound hip dist_nonneg hsq

end spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds.triple_composition_distance_bound
