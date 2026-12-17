module
public import Proofs.degree_bound_monotonicity
public import Proofs.log_height_bound_main
public import Proofs.number_field_height_extension

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.main_log_height_bound_2
open MvPolynomial bounded_height_framework_2.V.primcodable_structure NumberField Height Module Fintype Matrix

theorem discriminant_log_nonneg_valuation_height_bounds_5 (L : Type) [Field L] [NumberField L] : 0 ≤ Real.log |(discr L : ℝ)| := by
  apply Real.log_nonneg
  have := Int.one_le_abs (discr_ne_zero L)
  exact_mod_cast this

theorem k_log_bound_by_lift {G G' : ℕ → ℕ} (hL : Lift G G') {s s' : ℕ} (hs : s ≤ s') :
    10 * (s + 1) ^ 3 * (G (G s' + 8 * (s' + 1) ^ 3) + 1) ≤ G' s' := by
  have h := hL.1
  have h1 : s' + 1 ≤ G^[2] s' := h.up (i := 1) (by simpa using h.B_lt_C s') (by norm_num)
  have h2 : 1000 ≤ G^[2] s' := h.thousand_le_double_iterate s'
  have h3 : (s' + 1) ^ 3 ≤ G^[3] s' := h.two_pow_q_le_C h1 (by omega)
  have h4 : 8 * (s' + 1) ^ 3 ≤ G^[4] s' := h.valuation_mul_mono (h.up h2 (by norm_num) |>.trans' (by norm_num)) h3
  have h5 : G s' ≤ G^[4] s' := h.up (i := 1) (by simp) (by norm_num)
  have reduction_coordinate_height_dichotomy : G s' + 8 * (s' + 1) ^ 3 ≤ G^[5] s' := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings h5 h4
  have h7 : G (G s' + 8 * (s' + 1) ^ 3) ≤ G^[6] s' := h.iterate_bound_apply_g reduction_coordinate_height_dichotomy
  have z_sub_x_ne_zero : G (G s' + 8 * (s' + 1) ^ 3) + 1 ≤ G^[7] s' :=
    h.norm_add_le_of_le_padic_norm_bounds_and_embeddings h7 (h.up h2 (by norm_num) |>.trans' (by norm_num))
  have h_sub_ne_zero : (s + 1) ^ 3 ≤ G^[6] s' :=
    le_trans (Nat.pow_le_pow_left (by omega) 3) (h.up h3 (by norm_num))
  have eval_sum_result : 10 * (s + 1) ^ 3 ≤ G^[7] s' := h.valuation_mul_mono (h.up h2 (by norm_num) |>.trans' (by norm_num)) h_sub_ne_zero
  have hd_one_one := h.valuation_mul_mono eval_sum_result z_sub_x_ne_zero
  exact hL.le hd_one_one (by norm_num)

theorem main_result_internal (hA : main_prop_with_aux_data) (hR : main_prop_without_aux_data) (hB : root_height_tower_bound) (hC : auxiliary_real_inequality_main_log_height_bound) :
    main_log_height_bound_2 := by
  classical
  intro G G' hL hT theta_in_nonunits h_param_ineq h_iso hGE s g n b 𝒞 𝓗 L L' _ _ _ _ _ y x a₀ E₀ hS intro_hypothesis_2 number_field_height_bound_main bounded_degree h_bounded_4 s' hs' T ρ
    hleft hρ jacobian_nondegenerate
  have h_l_prop := hL.1
  have hcard : card (𝒞.θ ⊕ 𝒞.η) ≤ s' := by have := hS.main_conjunction_of_bounds; omega
  have hx1 : x (.inl a₀) = 1 := by rw [h_bounded_4.base, h_bounded_4.one, map_one]
  have hxy : x ∘ Sum.inl = algebraMap L L' ∘ y := funext h_bounded_4.base
  have h_q_6 : G s' ≤ G' s' := hL.le (i := 1) (by simp) (by norm_num)
  rcases hGE s' (𝒞.θ ⊕ 𝒞.η) L' T ρ x (.inl a₀) hcard hρ jacobian_nondegenerate hx1 with hex | ⟨K, _, _, w, hind, shift_deriv, v, symplectic_faithful⟩
  · exact .inl (bounded_algebraic_dependence_degree_monotone h_q_6 hex)
  set E : alg_indep_data_algebraic_independence_bounding := alg_indep_data_algebraic_independence_bounding.mk K T _ hind
  let T' : E.τ → 𝒞.θ := fun t => (t.1).getLeft (hleft _ t.2)
  have hT' : Sum.inl ∘ T' = Subtype.val := funext fun t => Sum.inl_getLeft _ _
  have h_good_hyp_2 : good_hypothesis (G s') E w (.inl a₀) (.inl ∘ T') shift_deriv x v := by rw [hT']; exact symplectic_faithful
  have h_prod_ne_zero : x ∘ Sum.inl ∘ T' = fun t : T => x t := by
    rw [← Function.comp_assoc, Function.comp_assoc x, hT']; rfl
  have he1 : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast Module.finrank_pos
  have hxe : logHeight (x ∘ Sum.inl) = finrank L L' * logHeight y := by
    rw [hxy]; exact bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.logHeight_extension_linear y
  have hdisc := discriminant_log_nonneg_valuation_height_bounds_5 L
  have hsG : s ≤ G s' := hs'.trans (h_l_prop.B_lt_C s').le
  rcases isEmpty_or_nonempty T with hE | kernel_nonzero
  ·
    right
    have homogeneous_submodule_as_span : zero_preserving_map w x := by
      have := precompose_main_log_height_bound Sum.inl symplectic_faithful.evaluation_ratio_identity
      exact this
    have hh := hB G h_l_prop hT (G s') E (𝒞.θ ⊕ 𝒞.η) L' w x hE symplectic_faithful.fg_implies_finite_span homogeneous_submodule_as_span
    have hy : logHeight y ≤ logHeight x := by
      have h1 : logHeight y ≤ logHeight (x ∘ Sum.inl) := by
        rw [hxe]; nlinarith [logHeight_nonneg y]
      exact h1.trans (logHeight_comp_le _ _)
    have hd : (finrank ℚ L' : ℝ) ≤ s := by exact_mod_cast h_bounded_4.degree
    have hN : 2 * (G^[9] (G s') * s) ≤ G' s' := by
      have a1 : G^[9] (G s') ≤ G^[10] s' := by rw [← Function.iterate_succ_apply]
      have a2 : s ≤ G^[10] s' := hsG.trans (h_l_prop.up (i := 1) (by simp) (by norm_num))
      have a3 := h_l_prop.valuation_mul_mono a1 a2
      have a_le_t_minus_invR_times_J_with_Q : 2 ≤ G^[11] s' := (h_l_prop.up (h_l_prop.thousand_le_double_iterate s') (by norm_num)).trans' (by norm_num)
      exact hL.le (h_l_prop.valuation_mul_mono a_le_t_minus_invR_times_J_with_Q a3) (by norm_num)
    have hN' : (2 * (G^[9] (G s') * s) : ℝ) ≤ G' s' := by exact_mod_cast hN
    have hpos : 0 ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| := by positivity
    have filtered_filtration : (0 : ℝ) ≤ G^[9] (G s') := Nat.cast_nonneg _
    unfold equiv_structure
    nlinarith
  ·
    obtain ⟨f₀, hf₀⟩ := h_bounded_4.ne_zero.2
    have alg_dep_implication : ∀ {e : ℕ}, e ≤ G' s' → has_small_degree_annihilator e (x ∘ Sum.inl ∘ T') →
        has_small_degree_annihilator (G' s') (fun t : T => x t) := fun he hx => by
      rw [h_prod_ne_zero] at hx; exact bounded_algebraic_dependence_degree_monotone he hx
    have h_sub_ne_zero : G^[9] (G s') ≤ G' s' := by
      rw [← Function.iterate_succ_apply]; exact hL.le (i := 10) le_rfl (by norm_num)
    rcases hA G h_l_prop hT s (G s') g 𝒞 𝓗 E L' w a₀ T' shift_deriv x v E₀ f₀ hS hsG h_good_hyp_2 h_bounded_4.isOpen
      h_bounded_4.ne_zero.1 hf₀ with hex | ⟨h_tan_component, h_witness_81, hz_2, htan⟩
    · exact .inl (alg_dep_implication h_sub_ne_zero hex)
    rcases hR G h_l_prop hT s (G s') g 𝒞 𝓗 E L' w a₀ T' shift_deriv x v hS hsG h_good_hyp_2 with hex | ⟨k, col, hrw, hrx⟩
    · exact .inl (alg_dep_implication h_sub_ne_zero hex)
    set extend_scalars_submodule_theta_series_lie_algebra := G s' + 8 * (s' + 1) ^ 3 with hsK
    have s0_k1_bound : G s' ≤ extend_scalars_submodule_theta_series_lie_algebra := Nat.le_add_right _ _
    have h_submodule_le_2 : s ≤ extend_scalars_submodule_theta_series_lie_algebra := hsG.trans s0_k1_bound
    have hGK : G extend_scalars_submodule_theta_series_lie_algebra ≤ G' s' := le_trans (by
      have := k_log_bound_by_lift hL hs'
      nlinarith [Nat.one_le_pow 3 (s + 1) (by omega)]) (k_log_bound_by_lift hL hs')
    have total_coeff_degree : finrank ℚ L' ≤ s := h_bounded_4.degree
    have h_discriminant_bound : finrank ℚ L ≤ finrank ℚ L' := by
      rw [← Module.finrank_mul_finrank ℚ L L']
      exact Nat.le_mul_of_pos_right _ Module.finrank_pos
    obtain ⟨hk, hP⟩ := theta_in_nonunits s g (aux_bound_g_n g n) k 𝒞 𝓗 E.τ L L' y x a₀ E₀ T' v col hS intro_hypothesis_2 h_bounded_4 htan hrx
    have hK := h_param_ineq extend_scalars_submodule_theta_series_lie_algebra g b k 𝒞 𝓗 E L' w a₀ T' shift_deriv x v E₀ col (monotone_in_L h_submodule_le_2 hS) intro_hypothesis_2 (by omega)
      (good_labeling_monotone_in_parameter h_submodule_le_2 bounded_degree) (total_coeff_degree.trans h_submodule_le_2) (g_condition_monotone s0_k1_bound h_good_hyp_2) h_tan_component h_witness_81 ⟨f₀, hz_2⟩ hrw
    dsimp only at hK
    rcases hK with hex | hK
    · exact .inl (alg_dep_implication hGK hex)
    have all_evals_vanish_4 : good_hypothesis extend_scalars_submodule_theta_series_lie_algebra E (w ∘ Sum.inl) a₀ T' shift_deriv (algebraMap L L' ∘ y) (fun t => v t ∘ Sum.inl) := by
      rw [← hxy]; exact g_condition_monotone s0_k1_bound (g_condition_sum_inl h_good_hyp_2)
    rcases h_iso extend_scalars_submodule_theta_series_lie_algebra 𝒞.θ E L L' (w ∘ Sum.inl) a₀ T' shift_deriv y (fun t => v t ∘ Sum.inl) ((h_discriminant_bound.trans total_coeff_degree).trans h_submodule_le_2)
      all_evals_vanish_4 with hex | term_wlvqbu
    · left
      have := eval_degree_bound_ring_hom (algebraMap L L') hex
      refine alg_dep_implication hGK ?_
      rw [show x ∘ Sum.inl ∘ T' = (algebraMap L L' ∘ y) ∘ T' from by rw [← hxy]; rfl]
      exact this
    right
    unfold normalized_log_height_gaussian_theta_transformations_3 at term_wlvqbu
    rw [← hxy] at term_wlvqbu
    rw [hxe] at hP hK
    have log_height_eq_2 := h_bounded_4.vanishing_gradient_submodule
    have hfr := h_bounded_4.frames
    rw [hxe] at log_height_eq_2 hfr
    have hc0 : (0 : ℝ) ≤ G extend_scalars_submodule_theta_series_lie_algebra := Nat.cast_nonneg _
    have h_gs_le_g : (G s : ℝ) ≤ G extend_scalars_submodule_theta_series_lie_algebra := by exact_mod_cast h_l_prop.1 h_submodule_le_2
    have moller_character_formula : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
    have hP' : 2 * logHeight (submatrix_det (fun e (q : E.τ × 𝓗.E) => 𝓗.swap_properties x a₀ (v q.1) e q.2) col) +
        (k * (card E.τ - 1 : ℝ) - 1 / (aux_bound_g_n g n + 1 : ℝ)) * (finrank L L' * logHeight y) ≤
        k * logHeight (gauss_norm (x ∘ Sum.inl) fun t => v t ∘ Sum.inl) + G extend_scalars_submodule_theta_series_lie_algebra * finrank ℚ L' := by
      have := mul_le_mul_of_nonneg_right h_gs_le_g moller_character_formula
      have hc : ((k * (card E.τ - 1) : ℕ) : ℝ) = k * (card E.τ - 1 : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub (Fintype.card_pos)]; simp
      linarith
    have hfin := hC s extend_scalars_submodule_theta_series_lie_algebra g n k 𝒞.k₁ (card E.τ) (G extend_scalars_submodule_theta_series_lie_algebra) (finrank L L') (finrank ℚ L') (logHeight y)
      (Real.log |(discr L : ℝ)|) (Real.log |(discr L' : ℝ)|) _ _ (logHeight fun E => aeval x (𝓗.D E))
      (logHeight fun f => aeval x (𝒞.W f)) hk (by have := hS.main_conjunction_of_bounds; omega) (by omega)
      (le_trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 3)) (Nat.le_add_left _ _)) hc0 he1 (by exact_mod_cast total_coeff_degree) (logHeight_nonneg y) hdisc hP' hK term_wlvqbu
      (by linarith [mul_le_mul_of_nonneg_right (show (s : ℝ) ≤ s from le_rfl) moller_character_formula])
      (by linarith) (by have := h_bounded_4.discriminant; linarith)
    unfold equiv_structure
    have h_aux_9 : (10 * (s + 1) ^ 3 * (G extend_scalars_submodule_theta_series_lie_algebra + 1) : ℝ) ≤ G' s' := by exact_mod_cast k_log_bound_by_lift hL hs'
    linarith

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.main_log_height_bound_2
