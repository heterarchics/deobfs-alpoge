module

public import Proofs.box_surjectivity_constructions
public import Proofs.zmod_sieve_equidistribution
public import Proofs.weighted_valuation_equidistribution
public import Proofs.equidistribution_entropy_bounds
public import Proofs.place_shift_projection
public import Proofs.finset_sum_independence
public import Proofs.valuation_error_bounds

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.canonical_submodule_pair.box_surjectivity_constructions

theorem seven_times_v2_le_v3 {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) : 7 * zmod_equidistribution_main.sieve_decay_power sc 2 ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have one_minus_s_sq : (7 : ℝ) ^ (14 : ℕ) ≤ sc.T :=
    ((pow_le_pow_left₀ (by norm_num) (by norm_num : (7 : ℝ) ≤ 10) 14).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT.1
  have h7 : (7 : ℝ) ≤ sc.T ^ ((2 : ℝ) / 27) :=
    calc (7 : ℝ) = ((7 : ℝ) ^ (14 : ℕ)) ^ ((1 : ℝ) / 14) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ sc.T ^ ((1 : ℝ) / 14) := Real.rpow_le_rpow (by positivity) one_minus_s_sq (by norm_num)
      _ ≤ sc.T ^ ((2 : ℝ) / 27) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hsplit : zmod_equidistribution_main.sieve_decay_power sc 2 = zmod_equidistribution_main.sieve_decay_power sc 3 * (sc.T ^ ((2 : ℝ) / 27))⁻¹ := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [← Real.rpow_neg valuation_subring_integral.le, ← Real.rpow_add valuation_subring_integral]
    norm_num
  have h3 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := Real.rpow_nonneg valuation_subring_integral.le _
  have hpos : 0 < sc.T ^ ((2 : ℝ) / 27) := Real.rpow_pos_of_pos valuation_subring_integral _
  rw [hsplit]
  calc 7 * (zmod_equidistribution_main.sieve_decay_power sc 3 * (sc.T ^ ((2 : ℝ) / 27))⁻¹) = zmod_equidistribution_main.sieve_decay_power sc 3 * (7 / sc.T ^ ((2 : ℝ) / 27)) := by ring
    _ ≤ zmod_equidistribution_main.sieve_decay_power sc 3 * 1 := by gcongr; rw [div_le_one hpos]; exact h7
    _ = zmod_equidistribution_main.sieve_decay_power sc 3 := mul_one _

theorem embedding_preserves_box_join {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : root_continuity_and_factorization Pl h_pl_type σ) {Q' q' : σ → ℕ} (b : Box Q') (c : Box q') :
    e.zero_at_special_indices (zmod_shift_add b c) = zmod_shift_add (e.zero_at_special_indices b) (e.zero_at_special_indices c) := by
  funext α
  by_cases h : e.is_lo α <;> simp [root_continuity_and_factorization.zero_at_special_indices, zmod_shift_add, h]

theorem le_congruence_of_action_eq {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ}
    {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ y δ) (he : ∀ b c, act b c = act' b c) : Le act' ξ y δ := by
  have h_sum_elim_eq : act = act' := funext fun b => funext fun c => he b c
  subst h_sum_elim_eq
  exact h

theorem main_approximation_bound_main_equidistribution_and_entropy_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_pl_type] {e : root_continuity_and_factorization Pl h_pl_type σ}
    {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)]
    [∀ α, NeZero (e.rescale_modulus a Q α)] (ha : e.parameter_constraints_modular_lift_approximations a q) (h_log_deriv : e.parameter_constraints_modular_lift_approximations a Q) (main_implication_one_holds_number_theoretic_transfer : a ≤ 2) (hT : zmod_equidistribution_main.sieve_condition sc) (hlo : 3 ≤ sc.lo)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (term_odirzr : 1 ≤ Hn)
    (sieve_nonzero_cond : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (left_kernel_of_one_minus_eps : 4 ≤ J)
    (h_bound_71 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (pair_second_component : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_log_bound_46 : ∀ α, Real.log (e.rescale_modulus a Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {t : ℝ≥0} (ht : 1 ≤ t) (bounded_matrix_approximation_condition R' : ℕ) {st st' : σ → ℕ → ℝ → ℝ≥0} (matrix_bundle_2 : ∀ α, w.field_sieve_data sc (Q α) (st α))
    (J' : ∀ α, w.field_sieve_data sc (e.rescale_modulus a Q α) (st' α)) (h_approx_cond_12 : ∀ π, w.field_sieve_data sc (Q (e.lo π)) (st' (e.lo π)))
    (Z : approximation_data_field_sieve_construction w (Box q)) {d e₁ : ℝ}
    (hle : Le zmod_shift_add (to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t bounded_matrix_approximation_condition fun v =>
        preimage_2 (e.rel_update (ν v)) (e.box_translation_preserves_uniform_fiber_cardinality (ν v)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (matrix_bundle_2 α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) Z d)
    (box_extension_bound : corner_distance_structure (preimage_2 (e.ex a wi) (e.box_lifting_is_valid h_log_deriv wi)
        (to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t bounded_matrix_approximation_condition fun v =>
          preimage_2 (e.rel_update (ν v)) (e.box_translation_preserves_uniform_fiber_cardinality (ν v)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (matrix_bundle_2 α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
        (encoding_sum_construction e h_log_deriv (fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun π => (h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) e₁) :
    Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
      (single_step 1 e.zero_at_special_indices e.lower_bound_function (perturbed_element_construction 1 (e.inverse_sign_indicator a wi) (preimage_2 (e.ex a wi) (e.box_lifting_is_valid ha wi) Z)))
      (d + 2 * e₁ + zmod_equidistribution_main.sieve_decay_power sc 3 * Real.sqrt (Fintype.card σ) + 10 / t) := by
  classical
  rcases isEmpty_or_nonempty σ with h_sigma_6 | nonunit_preservation
  · have hsub : ∀ M : σ → ℕ, Subsingleton (Box M) := fun M => ⟨fun x y => funext fun α => isEmptyElim α⟩
    refine ⟨fun c => ⟨fun x y _ => @Subsingleton.elim _ (hsub _) x y,
      fun x => ⟨x, @Subsingleton.elim _ (hsub _) _ _⟩⟩, fun A X h_mul_le_16 => ?_⟩
    have hA : (fun o => zmod_shift_add (A o) (X o)) = A := funext fun o => @Subsingleton.elim _ (hsub _) _ _
    rw [hA, dist_self]
    have hd : 0 ≤ d := le_trans dist_nonneg (hle.2 (fun o => e.ex a wi (A o)) (fun o => e.ex a wi (X o))
      (independent_family_measure.indep_equiv_map h_mul_le_16 ((Equiv.ofBijective _ (ex_bijective e h_log_deriv wi)).prodCongr
        (Equiv.ofBijective _ (ex_bijective e ha wi)))))
    have he : 0 ≤ e₁ := le_trans dist_nonneg (box_extension_bound A ((indep_pair_iff_probabilistic_independence_bounds_3 (E := A) (E' := X)).1 h_mul_le_16).1)
    have h3 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 3 * Real.sqrt (Fintype.card σ) :=
      mul_nonneg (Real.rpow_nonneg (le_trans (by positivity) hT.1) _) (Real.sqrt_nonneg _)
    have height_of_finite_family_nonneg : (0 : ℝ) ≤ 10 / (t : ℝ) := by positivity
    linarith
  · have integral_valued_implies_bounded_denominator : ∀ α, q α ≤ Q α := fun α => by
      have h1 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (le_trans (one_le_pow₀ (by norm_num)) hT.1)
      have : (q α : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h1) (hQ α)
      exact_mod_cast this
    have imaginary_part_inequality : 0 < a := ha.1
    have h1 := le_act_map_postcompose (le_approximate_triangle (le_map_index (le_equiv_reindex hle
      (Equiv.ofBijective _ (ex_bijective e h_log_deriv wi))) (e.box_lifting_is_valid ha wi)) box_extension_bound) 1 (e.inverse_sign_indicator a wi)
    have hn2 : corner_distance_structure (add (perturbed_element_construction 1 (e.inverse_sign_indicator a wi) (zero_2 : approximation_data_field_sieve_construction w (Box (e.rescale_modulus a q))))
        (preimage_2 (e.ex a wi) (e.box_lifting_is_valid ha wi) Z))
        (perturbed_element_construction 1 (e.inverse_sign_indicator a wi) (preimage_2 (e.ex a wi) (e.box_lifting_is_valid ha wi) Z)) 0 := by
      intro X _
      simp [add, perturbed_element_construction, zero_2, approximation_data_field_sieve_construction.cycle_add, midpoint_zero_left, op_commutativity]
    have h2 := le_approximate_triangle_y (le_monotone_under_add_right (shift_increases_element ha h_log_deriv main_implication_one_holds_number_theoretic_transfer hT hσ hw hwH term_odirzr sieve_nonzero_cond left_kernel_of_one_minus_eps h_bound_71 hQ pair_second_component J' h_approx_cond_12)
      (preimage_2 (e.ex a wi) (e.box_lifting_is_valid ha wi) Z)) hn2
    have h4 := valuation_ordering_error_bounds.error_bound_increment ha h_log_deriv main_implication_one_holds_number_theoretic_transfer hT hσ hQ pair_second_component h_log_bound_46 wi J' h_approx_cond_12 (le_compose h1 h2)
    have h5 := le_act_bijection_transfer h4 h4.1 1 e.zero_at_special_indices e.zero_at_special_indices (fun u v => zmod_shift_add v u)
      (fun u => (chinese_remainder_bijectivity_zmod_equidistribution_main (Q := e.rescale_modulus a Q) u).1) (fun b c => by
        rw [box_shift_operations.shift_preserves_projection, embedding_preserves_box_join])
    have reduction_coordinate_height_dichotomy := le_approximate_triangle h5
      (main_bound_with_pair_projection ha h_log_deriv main_implication_one_holds_number_theoretic_transfer hT hlo hσ hw hwH term_odirzr sieve_nonzero_cond left_kernel_of_one_minus_eps h_bound_71 hQ pair_second_component J' h_approx_cond_12)
    have z_sub_x_ne_zero := le_congruence_of_action_eq (act' := zmod_shift_add) (le_compose reduction_coordinate_height_dichotomy
      (main_equidistribution_bound_main_equidistribution_and_entropy_bounds ha h_log_deriv main_implication_one_holds_number_theoretic_transfer hT hσ hw hwH term_odirzr sieve_nonzero_cond left_kernel_of_one_minus_eps h_bound_71 hQ pair_second_component J' h_approx_cond_12 Z))
      (fun b c => mixed_radix_negation_correct e imaginary_part_inequality (fun π => integral_valued_implies_bounded_denominator _) b c)
    have h_sub_ne_zero := le_act_bijection_transfer z_sub_x_ne_zero (fun c => chinese_remainder_bijectivity_zmod_equidistribution_main c) 1 e.lower_bound_function e.lower_bound_function (fun u v => zmod_shift_add v u)
      (fun u => (chinese_remainder_bijectivity_zmod_equidistribution_main (Q := e.rescale_modulus a Q) u).1) (fun b c => box_pairing_compatible_with e b c)
    have hd_one_one := le_approximate_triangle (le_truncation h_sub_ne_zero 1)
      (main_bound_with_full_pair ha h_log_deriv main_implication_one_holds_number_theoretic_transfer hT hσ hw hwH term_odirzr sieve_nonzero_cond left_kernel_of_one_minus_eps h_bound_71 hQ pair_second_component J' h_approx_cond_12)
    refine le_monotone_in_delta hd_one_one ?_
    have h_seven_eq := mul_le_mul_of_nonneg_right (seven_times_v2_le_v3 hT) (Real.sqrt_nonneg (Fintype.card σ : ℝ))
    have height_of_finite_family_nonneg : (0 : ℝ) ≤ 10 / (t : ℝ) := by positivity
    nlinarith

end spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds
