module

public import Proofs.zmod_tuple_bijections
public import Proofs.three_point_sieve
import Proofs.determinant_method_bound
import Proofs.rational_approximation_bounds_6
import Proofs.sl2_approximation
import Proofs.step_projection_volume
import Proofs.zeta_frobenius_convergence
import Proofs.projection_orth_decomp
import Proofs.sup_convolution_approximation
import Proofs.normed_cone_structure
import Proofs.probabilistic_independence_core
import Proofs.admissible_density_projection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.triangle_inequality_error

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

namespace truncation_injectivity_bounds

theorem lower_bound_six_over_t (sc : sieve_parameter_context) {t : ℝ} (ht : sc.T ≤ t) : 6 / t ≤ zmod_equidistribution_main.sieve_decay_power sc 2 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  set s : ℝ := sc.T ^ ((1 : ℝ) / 9) with h_sigma_over_sqrt_m
  have hs0 : 0 < s := Real.rpow_pos_of_pos valuation_subring_integral _
  have s_pow_nine_eq : s ^ (9 : ℕ) = sc.T := by
    rw [h_sigma_over_sqrt_m, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have h_sum_bound_3 : zmod_equidistribution_main.sieve_decay_power sc 2 = s⁻¹ := by
    rw [zmod_equidistribution_main.sieve_decay_power, Real.rpow_neg valuation_subring_integral.le, h_sigma_over_sqrt_m]
    norm_num
  have h_sqrt_two_le : (3 / 2 : ℝ) ≤ s := by
    by_contra h
    push_neg at h
    have h_sub_ne_zero : s ^ (9 : ℕ) < (3 / 2 : ℝ) ^ (9 : ℕ) := pow_lt_pow_left₀ h hs0.le (by norm_num)
    rw [s_pow_nine_eq] at h_sub_ne_zero
    norm_num at h_sub_ne_zero
    linarith
  have h_iterate_lower_bound_2 : (6 : ℝ) ≤ s ^ (8 : ℕ) := by
    have z_sub_x_ne_zero : (3 / 2 : ℝ) ^ (8 : ℕ) ≤ s ^ (8 : ℕ) := pow_le_pow_left₀ (by norm_num) h_sqrt_two_le 8
    norm_num at z_sub_x_ne_zero
    linarith
  have height_of_finite_family_nonneg : 0 < t := by linarith
  rw [h_sum_bound_3, div_le_iff₀ height_of_finite_family_nonneg]
  have h1 : s ^ (8 : ℕ) = s⁻¹ * s ^ (9 : ℕ) := by
    field_simp
  have h2 : s⁻¹ * s ^ (9 : ℕ) ≤ s⁻¹ * t := mul_le_mul_of_nonneg_left (by rw [s_pow_nine_eq]; exact ht) (inv_nonneg.2 hs0.le)
  linarith

theorem truncation_idempotent_on_truncated {A : matroid_structure_entropy_decomposition_determinant_3} {u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : step_function_threshold_probabilistic_independence_bounds u (R / t)) : (t • u).is_rat_trunc (R : ℝ≥0) = t • u := by
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply step_function_structure_entropy_decomposition_determinant.ext
  funext a
  rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ height_of_finite_family_nonneg, neg_mul, div_mul_cancel₀ _ height_of_finite_family_nonneg.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) height_of_finite_family_nonneg

theorem injectivity_small_integers_mod_prime {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {a b : ℤ} (ha0 : 0 ≤ a) (main_implication_one_holds_number_theoretic_transfer : a ≤ 2)
    (corollary_Q : 0 ≤ b) (hb2 : b ≤ 2) (h : ((a : ℤ) : algebraic_closure_zmod P) = ((b : ℤ) : algebraic_closure_zmod P)) : a = b := by
  have e : ∀ c : ℤ, ((c : ℤ) : algebraic_closure_zmod P) = algebraMap (ZMod (P : ℕ)) (algebraic_closure_zmod P) (c : ZMod (P : ℕ)) :=
    fun c => (map_intCast _ c).symm
  rw [e a, e b] at h
  have h' := (algebraMap (ZMod (P : ℕ)) (algebraic_closure_zmod P)).injective h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b (P : ℕ)).1 h'
  have hz : b - a = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd hd ?_
    have : |b - a| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have mul_le_scaled_3 : (7 : ℤ) ≤ (P : ℕ) := by exact_mod_cast h7
    linarith
  linarith

end truncation_injectivity_bounds

open truncation_injectivity_bounds

open Classical in
theorem triangle_inequality_with_error_bound : ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (t : ℝ≥0) (R : ℕ), sc.T ≤ t → (t : ℝ) ≤ g.β * sc.T → (t : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ {Γ : Type} [Fintype Γ] (z : Fin 3 → approximation_data_field_sieve_construction w Γ) {o : ℝ}, 0 ≤ o → o ≤ 1 → (∀ i, matrix_word_data.approximable_by_ball (z i) (R / t) o) →
    ∀ {D : ℝ}, (∀ i, matrix_word_data.shift_invariance_bounds (z i) (R / t) D o) → D ≤ sc.G ^ 20 →
    ∀ X : product_finite_type → Γ, uniform_random_variable X → sc.ω.weight_exception_sum_bound (1 / 16) fun P => 7 ≤ (P : ℕ) →
      ∀ (y : Fin 3 → (w.core P).W'.M.F) (z' : (OnePoint (ZMod (P : ℕ))) → (w.core P).W'.M.F),
        (∀ i, (y i).step_mean = 0) →
        z' ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = t • y 0 → z' ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = t • y 1 →
        z' ((2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = t • y 2 →
        dist (w.A.field_map P ((matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) t R z).Y X))
          ((w.core P).core_morphism_map ((3 * t)⁻¹ • fibonacci_map_zmod_p (P : ℕ) {((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))), ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))),
            ((2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ))))} z' OnePoint.infty)) ≤
          ∑ i, dist (w.A.field_map P ((z i).Y X)) ((w.core P).core_morphism_map (y i)) + 2 * o + zmod_equidistribution_main.sieve_decay_power sc 2 := by
  classical
  refine ⟨460, ?_⟩
  intro w sc g hE t R h_tendsto_2 h_good_limit_3 log_bound_32 h_smul_collinear Γ _ z o h_o_nonneg h_eq_image h_coord_3 D h_fixed_point_3 h_remaining_21 X hX
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := by linarith
  have h_min_spec : (0 : ℝ) < sc.G := by linarith
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by linarith
  have h_t_pos : (0 : ℝ≥0) < t := by exact_mod_cast height_of_finite_family_nonneg
  have t_le_g_sq : (t : ℝ) ≤ sc.G ^ 2 := by
    have h1 : (t : ℝ) * sc.G ^ 2 ≤ sc.G ^ 2 * sc.G ^ 2 := by
      have := log_bound_32.trans h_smul_collinear
      nlinarith
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hz : ∀ i, w.approximation_sequence ((z i).Y X) (R / t) D o := fun i => h_fixed_point_3 i X hX
  choose u hu hud using hz
  have hr : ∀ i, ∃ y' : w.A.M.F, w.A.finite_step_range_condition y' ∧ step_function_is_staircase y' 1 (t * (R / t) + 2 * 1) ∧ w.d.D y' ≤ t * D ∧
      dist y' (t • u i) ≤ 2 * 1 := by
    intro i
    obtain ⟨y', h1, h2, h3, h4, -, -, -⟩ :=
      rational_approximation_parametric.rational_approximation_below w.f_prime_additive ((hu i).smul w.f_prime_additive t) one_pos
    exact ⟨y', h1, h2, h3, h4⟩
  choose shifted_argument hfin h_shifted_arg_fin hD hdu using hr
  have h_mul_cancel_2 : (t : ℝ) * (R / t) = R := by field_simp
  have almost_every : ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (shifted_argument i) (R + 2) := by
    intro i
    obtain ⟨m1, double_poly_map, implication_chain_3⟩ := h_shifted_arg_fin i
    rw [h_mul_cancel_2] at double_poly_map implication_chain_3
    refine ⟨fun a => by simpa using m1 a, ?_, ?_⟩
    · convert double_poly_map using 2
      push_cast
      ring
    · apply implication_chain_3
      push_cast
      linarith
  have det_nonzero : ∀ i, dist (shifted_argument i) (t • (z i).Y X) ≤ t * o + 2 := by
    intro i
    calc dist (shifted_argument i) (t • (z i).Y X) ≤ dist (shifted_argument i) (t • u i) + dist (t • u i) (t • (z i).Y X) :=
          dist_triangle _ _ _
      _ ≤ 2 * 1 + t * o := by
          rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal]
          exact add_le_add (hdu i) (mul_le_mul_of_nonneg_left (hud i) t.2)
      _ = t * o + 2 := by ring
  have shifted_arg_dist_bound : ∀ i, dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (z i).Y X)) (shifted_argument i) ≤ t * o + 3 := by
    intro i
    set x := t • (z i).Y X with hx
    have e1 : dist (x.is_rat_trunc (R : ℝ≥0)) (matrix_step_filtration_foundations.trunc_id_of_bounded R x) ≤ 1 := by
      have h1 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (δ := 1) (θ := 0) one_pos (x.is_rat_trunc (R : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h1
      exact h1
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : (t • u i).is_rat_trunc (R : ℝ≥0) = t • u i := truncation_idempotent_on_truncated h_t_pos (hu i).range
    have e2 : dist (x.is_rat_trunc (R : ℝ≥0)) (t • u i) ≤ t * o := by
      calc dist (x.is_rat_trunc (R : ℝ≥0)) (t • u i) = dist (x.is_rat_trunc (R : ℝ≥0)) ((t • u i).is_rat_trunc (R : ℝ≥0)) := by
            rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]
        _ ≤ dist x (t • u i) := by simpa using (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (R : ℝ≥0)).dist_le_mul x (t • u i)
        _ = t * dist ((z i).Y X) (u i) := by rw [hx, entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal]
        _ ≤ t * o := by rw [dist_comm]; exact mul_le_mul_of_nonneg_left (hud i) t.2
    have h_finrank_sum_eq : dist (matrix_step_filtration_foundations.trunc_id_of_bounded R x) (x.is_rat_trunc (R : ℝ≥0)) ≤ 1 := by rw [dist_comm]; exact e1
    have eval_rename_sum_inr_eq_aeval_map : dist (t • u i) (shifted_argument i) ≤ 2 * 1 := by rw [dist_comm]; exact hdu i
    have bounded_rational_projection_from_linear_map := dist_triangle4 (matrix_step_filtration_foundations.trunc_id_of_bounded R x) (x.is_rat_trunc (R : ℝ≥0)) (t • u i) (shifted_argument i)
    linarith
  have hcop : IsCoprime (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).1 (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).2 := isCoprime_one_left
  have h_y_bound_2 : ∀ v, matrix_word_data.matrix_from_fin3 ((![0, 1, 2] : Fin 3 → ℤ) v) 0 0 * (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).1 +
      matrix_word_data.matrix_from_fin3 ((![0, 1, 2] : Fin 3 → ℤ) v) 0 1 * (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).2 ≠ 0 := by
    intro v
    simp [matrix_word_data.matrix_from_fin3]
  set E := build_diophantine_approx_data (fun v => matrix_word_data.matrix_from_fin3 ((![0, 1, 2] : Fin 3 → ℤ) v)) (fun v => matrix_word_data.shear_matrix_det_one _)
    (matrix_word_data.shear_rows_pairwise_independent fin3_embedding_injective) shifted_argument (R + 2) almost_every with h_e_def_3
  have twisted_complement : E.twisted_all_steps_in_complement (int_pair_to_rat_pair ((1 : ℤ), (0 : ℤ))) :=
    coprime_pair_in_kernel (fun v => matrix_word_data.shear_matrix_det_one _) (matrix_word_data.shear_rows_pairwise_independent fin3_embedding_injective) hcop h_y_bound_2 shifted_argument (R + 2) almost_every
  have zero_character_bounded_denominator : int_pair_to_rat_pair ((1 : ℤ), (0 : ℤ)) ≠ 0 := twisted_complement.1
  have hF : E.mk_step_function_data.support_pair (int_pair_to_rat_pair ((1 : ℤ), (0 : ℤ))) = E.support_pair (int_pair_to_rat_pair ((1 : ℤ), (0 : ℤ))) := matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid E twisted_complement
  set schwarz_lemma_monotonicity := matrix_word_data.construct_approximating_family fin3_embedding_injective t R z X with h_e_eq_zero
  have moller_column_decomposition := matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances schwarz_lemma_monotonicity E rfl (int_pair_to_rat_pair ((1 : ℤ), (0 : ℤ))) zero_character_bounded_denominator
  have modular_difference_expression_derivative : ∑ v, dist (schwarz_lemma_monotonicity.z v) (E.z v) ≤ 3 * (t * o + 3) := by
    calc ∑ v, dist (schwarz_lemma_monotonicity.z v) (E.z v) ≤ ∑ _v : Fin 3, ((t : ℝ) * o + 3) := Finset.sum_le_sum fun v _ => shifted_arg_dist_bound v
      _ = 3 * (t * o + 3) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  set S : ℝ := sc.G ^ 23 with hS
  have h_scale_lower : (100 : ℝ) ≤ sc.G := by linarith
  have h_log_height_4 : sc.G ≤ S := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
  have sc_g_pow_bound : sc.G ^ 5 ≤ S := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
  have g_pow_bound : 3 * sc.G ^ 22 ≤ S := by
    have : sc.G ^ 23 = sc.G * sc.G ^ 22 := by ring
    rw [hS, this]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h_height_bound_6 : (100 : ℝ) ≤ S := h_scale_lower.trans h_log_height_4
  have h_delta_le_s : 1 / S ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hH : ∀ v, matrix_max_abs_entry (matrix_word_data.matrix_from_fin3 ((![0, 1, 2] : Fin 3 → ℤ) v)) ≤ 2 := by
    intro v
    unfold matrix_max_abs_entry
    refine Finset.sup_le fun q _ => ?_
    rcases q with ⟨i, j⟩
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [matrix_word_data.matrix_from_fin3]
  have nonvanishing_log_representation : Real.log ((2 : ℕ) : ℝ) ≤ S := by
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    push_cast
    linarith
  have hρ : ((3 : ℕ) : ℝ) * ((R + 2 : ℕ) : ℝ) ≤ S := by
    push_cast
    have h_implication : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ wronskian_valuation_bounds_2
    have h_sub_ne_zero : 9 * sc.G ^ 4 ≤ sc.G ^ 5 := by
      have : sc.G ^ 5 = sc.G * sc.G ^ 4 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hB : ∑ v, w.d.D (shifted_argument v) ≤ S := by
    have house_one_le_one_house_function_and_theta_polynomials : ∀ v, w.d.D (shifted_argument v) ≤ sc.G ^ 22 := by
      intro v
      refine (hD v).trans ?_
      rcases le_total D 0 with hD0 | hD0
      · have : (t : ℝ) * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos t.2 hD0
        have : (0 : ℝ) ≤ sc.G ^ 22 := by positivity
        linarith
      · have : sc.G ^ 22 = sc.G ^ 2 * sc.G ^ 20 := by ring
        rw [this]
        exact mul_le_mul t_le_g_sq h_remaining_21 hD0 (by positivity)
    calc ∑ v, w.d.D (shifted_argument v) ≤ ∑ _v : Fin 3, sc.G ^ 22 := Finset.sum_le_sum fun v _ => house_one_le_one_house_function_and_theta_polynomials v
      _ = 3 * sc.G ^ 22 := by simp
      _ ≤ S := g_pow_bound
  have hΛ : S ^ 20 ≤ sc.ω.Λ := by
    have : S ^ 20 = sc.G ^ 460 := by rw [hS, ← pow_mul]
    rw [this]
    exact hE.scale_bound
  have h_ae_nonsingular := spectral_character_approximation.canonical_submodule_pair.approximation_bounds.determinant_method_bound w.f_prime_additive sc.ω h_height_bound_6 h_delta_le_s
    (fun v => matrix_word_data.matrix_from_fin3 ((![0, 1, 2] : Fin 3 → ℤ) v)) (fun v => matrix_word_data.shear_matrix_det_one _) (matrix_word_data.shear_rows_pairwise_independent fin3_embedding_injective) hH hcop
    (by norm_num) nonvanishing_log_representation shifted_argument almost_every hfin hρ hB hΛ
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω h_ae_nonsingular le_rfl ?_
  intro P _ hQ h7 y z' hy0 norm_nonneg_z coordinate_satisfies_H hz2
  set nd : Fin 3 → OnePoint (algebraic_closure_zmod P) := fun v => ((((![0, 1, 2] : Fin 3 → ℤ) v : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))
    with hnd
  have h_injective_10 : Function.Injective nd := by
    intro a b hab
    have h := OnePoint.coe_injective hab
    have hν : ∀ v : Fin 3, 0 ≤ (![0, 1, 2] : Fin 3 → ℤ) v ∧ (![0, 1, 2] : Fin 3 → ℤ) v ≤ 2 := by
      intro v; fin_cases v <;> simp
    exact fin3_embedding_injective (injectivity_small_integers_mod_prime h7 (hν a).1 (hν a).2 (hν b).1 (hν b).2 h)
  have height_bound_bilinear : ∀ v, matrix_linear_form_apply (matrix_word_data.matrix_from_fin3 ((![0, 1, 2] : Fin 3 → ℤ) v)) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v)) = 0 := by
    intro v
    simp [matrix_linear_form_apply, matrix_word_data.matrix_from_fin3, matrix_step_filtration_foundations.def_height_bounds_and_constructions_3, nd]
  have hs' : (OnePoint.infty : OnePoint (algebraic_closure_zmod P)) ∉ Set.range nd := by
    rintro ⟨v, boolean_component_weight⟩
    exact OnePoint.coe_ne_infty _ boolean_component_weight
  have has_deriv_at_smul_single : (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (OnePoint.infty : OnePoint (algebraic_closure_zmod P))).1 * (((((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).2 : ℤ) : algebraic_closure_zmod P) =
      (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (OnePoint.infty : OnePoint (algebraic_closure_zmod P))).2 * (((((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).1 : ℤ) : algebraic_closure_zmod P) := by
    simp [matrix_step_filtration_foundations.def_height_bounds_and_constructions_3]
  have key := hQ nd h_injective_10 height_bound_bilinear OnePoint.infty hs' has_deriv_at_smul_single
    (fun s => (w.core P).core_morphism_map (z' (Function.invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ)) s)))
  have h_val_fixes_rat : ∀ v, nd v = entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ)
      ((((![0, 1, 2] : Fin 3 → ℤ) v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := by
    intro v
    simp [entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k, nd]
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ v, (w.core P).core_morphism_map (z' (Function.invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ)) (nd v))) =
      t • (w.core P).core_morphism_map (y v) := by
    intro v
    rw [h_val_fixes_rat v, Function.leftInverse_invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ)).injective, ← Core.nnonneg_smul]
    congr 1
    fin_cases v
    · simpa using norm_nonneg_z
    · simpa using coordinate_satisfies_H
    · simpa using hz2
  have hC : (({((0 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))), ((1 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))),
      ((2 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))} : Finset (OnePoint (ZMod (P : ℕ)))).map
        (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ))) = Finset.univ.image nd := by
    ext x
    simp only [Finset.map_insert, Finset.map_singleton, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, Fin.exists_fin_zero]
    have e0 : entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ) ((0 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = nd 0 := by
      rw [h_val_fixes_rat 0]
      have h0 : ((![0, 1, 2] : Fin 3 → ℤ) 0) = 0 := rfl
      rw [h0, Int.cast_zero]
    have e1 : entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ) ((1 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = nd 1 := by
      rw [h_val_fixes_rat 1]
      have h1 : ((![0, 1, 2] : Fin 3 → ℤ) 1) = 1 := rfl
      rw [h1, Int.cast_one]
    have e2 : entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ) ((2 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = nd 2 := by
      rw [h_val_fixes_rat 2]
      have h2 : ((![0, 1, 2] : Fin 3 → ℤ) 2) = 2 := rfl
      rw [h2, Int.cast_ofNat]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [e0, e1, e2]
    tauto
  have h_tau_eq : (w.core P).core_morphism_map (fibonacci_map_zmod_p (P : ℕ) {((0 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))),
        ((1 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))), ((2 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))} z'
        OnePoint.infty) =
      limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd)
        (fun s => (w.core P).core_morphism_map (z' (Function.invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ)) s))) OnePoint.infty := by
    rw [← hC]
    unfold fibonacci_map_zmod_p Core.core_morphism_map
    rw [commorphism_preserves_weighted_sum]
    rfl
  have hY : (matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) t R z).Y X = (3 * t)⁻¹ • (schwarz_lemma_monotonicity.mk_step_function_data.support_pair (int_pair_to_rat_pair ((1 : ℤ), (0 : ℤ)))).is_rat_of := by
    show (((3 : ℕ) : ℝ≥0) * t)⁻¹ • _ = _
    rw [Nat.cast_ofNat]
    rfl
  rw [hY, matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, Core.nnonneg_smul, entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal, h_tau_eq]
  have hA1 : dist (w.A.field_map P (schwarz_lemma_monotonicity.mk_step_function_data.support_pair (int_pair_to_rat_pair ((1 : ℤ), (0 : ℤ)))).is_rat_of) (w.A.field_map P (E.support_pair (int_pair_to_rat_pair ((1 : ℤ), (0 : ℤ)))).is_rat_of)
      ≤ 3 * (t * o + 3) := by
    refine (restriction_is_contraction P _ _).trans ((step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm _ _).trans ?_)
    rw [← hF]
    exact moller_column_decomposition.trans modular_difference_expression_derivative
  have h_sum_eq_one : ∑ v, dist (w.A.field_map P (shifted_argument v))
      ((w.core P).core_morphism_map (z' (Function.invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ)) (nd v)))) ≤
      ∑ v, ((t : ℝ) * o + 2 + t * dist (w.A.field_map P ((z v).Y X)) ((w.core P).core_morphism_map (y v))) := by
    refine Finset.sum_le_sum fun v _ => ?_
    rw [one_point_weighted_sum_probabilistic_independence_bounds v]
    calc dist (w.A.field_map P (shifted_argument v)) (t • (w.core P).core_morphism_map (y v))
        ≤ dist (w.A.field_map P (shifted_argument v)) (w.A.field_map P (t • (z v).Y X)) +
          dist (w.A.field_map P (t • (z v).Y X)) (t • (w.core P).core_morphism_map (y v)) := dist_triangle _ _ _
      _ ≤ (t * o + 2) + t * dist (w.A.field_map P ((z v).Y X)) ((w.core P).core_morphism_map (y v)) := by
          refine add_le_add ((restriction_is_contraction P _ _).trans (det_nonzero v)) (le_of_eq ?_)
          rw [matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal]
  have h_sieve_weight_2 : ∑ v, ((w.core P).core_morphism_map (z' (Function.invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ)) (nd v)))).step_mean = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [one_point_weighted_sum_probabilistic_independence_bounds v, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, ((w.core P).map_preserves_components (y v)).2, hy0 v, mul_zero]
  rw [h_sieve_weight_2, abs_zero, add_zero] at key
  have hK := hA1
  set A₀ := ∑ i, dist (w.A.field_map P ((z i).Y X)) ((w.core P).core_morphism_map (y i)) with hA₀
  have h_poly_coeff_nonneg : 0 ≤ A₀ := Finset.sum_nonneg fun i _ => dist_nonneg
  have pfaffian_as_determinant_of_submatrix : ∑ v, ((t : ℝ) * o + 2 + t * dist (w.A.field_map P ((z v).Y X)) ((w.core P).core_morphism_map (y v))) =
      3 * (t * o + 2) + t * A₀ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  have h_sum_bound_15 : dist (w.A.field_map P (schwarz_lemma_monotonicity.mk_step_function_data.support_pair (int_pair_to_rat_pair ((1 : ℤ), (0 : ℤ)))).is_rat_of)
      (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd)
        (fun s => (w.core P).core_morphism_map (z' (Function.invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ)) s))) OnePoint.infty) ≤
      3 * (t * o + 3) + (3 * (t * o + 2) + t * A₀) + 1 / 16 := by
    have := dist_triangle (w.A.field_map P (schwarz_lemma_monotonicity.mk_step_function_data.support_pair (int_pair_to_rat_pair ((1 : ℤ), (0 : ℤ)))).is_rat_of)
      (w.A.field_map P (E.support_pair (int_pair_to_rat_pair ((1 : ℤ), (0 : ℤ)))).is_rat_of)
      (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd)
        (fun s => (w.core P).core_morphism_map (z' (Function.invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ)) s))) OnePoint.infty)
    linarith
  have h_sum_bound_3 := lower_bound_six_over_t sc h_tendsto_2
  have hcoe : (((3 * t)⁻¹ : ℝ≥0) : ℝ) = (3 * (t : ℝ))⁻¹ := by push_cast; ring
  rw [hcoe]
  have e : (3 * (t : ℝ))⁻¹ * (3 * (t * o + 3) + (3 * (t * o + 2) + t * A₀) + 1 / 16) =
      2 * o + A₀ / 3 + (5 + 1 / 48) / t := by
    field_simp
    ring
  have reduction_coordinate_height_dichotomy : (5 + 1 / 48 : ℝ) / t ≤ 6 / t := div_le_div_of_nonneg_right (by norm_num) height_of_finite_family_nonneg.le
  calc (3 * (t : ℝ))⁻¹ * dist _ _ ≤ (3 * (t : ℝ))⁻¹ * (3 * (t * o + 3) + (3 * (t * o + 2) + t * A₀) + 1 / 16) :=
        mul_le_mul_of_nonneg_left h_sum_bound_15 (by positivity)
    _ = 2 * o + A₀ / 3 + (5 + 1 / 48) / t := e
    _ ≤ A₀ + 2 * o + zmod_equidistribution_main.sieve_decay_power sc 2 := by linarith

end spectral_character_approximation.Filter.triangle_inequality_error
