module
public import Proofs.weighted_homogeneous_main
public import Proofs.weighted_height_bound
public import Proofs.weighted_homog_aeval_scaling

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.weighted_homogeneous_main_theorem
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding NumberField Height Module Matrix simultaneous_vanishing_lift

theorem conditional_result_1_weighted_homogeneous_main_theorem (hC : weighted_homogeneous_log_height_bound_weighted_homogeneous_main_theorem_3) (hK : homogeneous_derivative_vanishing) : weighted_homogeneous_main_theorem := by
  intro h_intro_10 M₁ M₂ M₃ G G' hL h_extra_hypothesis_4 h_extra_49 hPos
  unfold number_field_extension_property_admissible_structure_main_existence inductive_property_scheme_admissible_structure_main_existence
  intro g M s T R U cone_satisfaction_2 h_intro_var_41 hR hU N hdvd τ hτ L _ _ i y a₀ hy hy1
  have hg2 : 2 ≤ g := cone_satisfaction_2.1
  have hM : 0 < M := cone_satisfaction_2.2.1
  have hd₁ : M₁ g N ∣ M := (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans hdvd)
  have hd₂ : M₂ g N ∣ M := (dvd_mul_left _ _).trans ((dvd_mul_right _ _).trans hdvd)
  have hd₃ : M₃ g N ∣ M := (dvd_mul_left _ _).trans hdvd
  have bound_result := (h_extra_49 g N hg2).2 M hM hd₂ τ hτ L i y hy
  dsimp only at bound_result
  obtain ⟨E₀, h_disjoint_surj_2⟩ := Function.ne_iff.mp bound_result.1
  simp only [Pi.zero_apply] at h_disjoint_surj_2
  obtain ⟨infinite_place_coefficient_data, h_second_component_7⟩ := hy
  obtain ⟨-, -, ⟨f₀, hf₀⟩, subalg_chart_height⟩ := T.existence_of_subalgebra_and_chart_height_bound_conjectures_3 τ hτ
  have det_ne_zero_4 : extended_frame_determinant M τ (T.phi_equiv_frame f₀) ≠ 0 := by
    intro h; apply hf₀; rw [subalg_chart_height, h, mul_zero]
  have hθ : theta_series_zero_linear_term M τ ≠ 0 := by
    intro h0
    apply det_ne_zero_4
    refine Matrix.det_eq_zero_of_column_eq_zero none fun s => ?_
    simp [h0]
  have h_nonneg_expression : infinite_place_coefficient_data ≠ 0 := by
    rintro rfl
    exact hθ (by rw [h_second_component_7, zero_smul])
  have linear_term_eq : ∀ b, infinite_place_coefficient_data⁻¹ * theta_series_zero_linear_term M τ b = i (y b) := by
    intro b
    rw [h_second_component_7, Pi.smul_apply, smul_eq_mul, Function.comp_apply, inv_mul_cancel_left₀ h_nonneg_expression]
  obtain ⟨witt_index_inr_inr_inr_inl, hxI, hxi_bound, h_bound_65, hxW, hxD, ⟨α, hα⟩, h_prod_ne_zero⟩ :=
    h_intro_10 g M T τ infinite_place_coefficient_data⁻¹ hτ (inv_ne_zero h_nonneg_expression) ⟨_, h_disjoint_surj_2⟩
  have witt_index_comp_eq : witt_index_inr_inr_inr_inl ∘ Sum.inl = i ∘ (y ∘ T.theta_equiv) := by
    funext a
    simp only [Function.comp_apply, hxi_bound, linear_term_eq]
  obtain ⟨f, hf, -, hq, eventually_near_zero⟩ := h_intro_var_41.mk_coordinate_ring_data
  have span_range_le_cone : Ideal.span (Set.range f) ≤ T.cone.I :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (hf j).1)
  choose q hqm h_choose_property h_prod_mem using hq
  have h_q_bound_2 : ∀ j, (q j).eval₂ (rename Sum.inl).toRingHom (X (.inr j)) ∈ T.cone.I := fun j => span_range_le_cone (h_prod_mem j)
  have card_cone_eta_le_s : Fintype.card T.cone.η ≤ s := by
    obtain ⟨τ', _, indexed_scalar_family, h_eval_pair, -, hι, -⟩ := h_intro_var_41.sized
    rw [Fintype.card_sum, Fintype.card_sum] at hι
    omega
  let _ : Algebra L ℂ := i.toAlgebra
  have h_deg : (aeval (R := ℤ) witt_index_inr_inr_inr_inl).toRingHom.comp (rename Sum.inl).toRingHom =
      i.comp (aeval (R := ℤ) (y ∘ T.theta_equiv)).toRingHom := by
    refine RingHom.ext fun P => ?_
    change aeval witt_index_inr_inr_inr_inl (rename Sum.inl P) = i (aeval (y ∘ T.theta_equiv) P)
    rw [aeval_rename, ring_hom_commutes_with_aeval_gaussian_theta_transformations, witt_index_comp_eq]
  have bounded_integral_power_and_root : ∀ j, Polynomial.aeval (witt_index_inr_inr_inr_inl (Sum.inr j))
      ((q j).map (aeval (R := ℤ) (y ∘ T.theta_equiv)).toRingHom) = 0 := by
    intro j
    have h1 : (aeval (R := ℤ) witt_index_inr_inr_inr_inl).toRingHom
        ((q j).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr j))) = 0 := hxI _ (h_q_bound_2 j)
    rw [Polynomial.hom_eval₂, h_deg] at h1
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] at h1
    exact h1
  let L' := IntermediateField.adjoin L (Set.range fun j => witt_index_inr_inr_inr_inl (Sum.inr j))
  have : FiniteDimensional L L' := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨j, rfl⟩; exact ⟨_, (hqm j).map _, by rw [← Polynomial.aeval_def]; exact bounded_integral_power_and_root j⟩)
  have : NumberField L' := NumberField.of_module_finite L L'
  let i' : L' →+* ℂ := L'.val.toRingHom
  let y' : T.cone.η → L' := fun j => ⟨witt_index_inr_inr_inr_inl (Sum.inr j), IntermediateField.subset_adjoin L _ ⟨j, rfl⟩⟩
  let x : T.cone.θ ⊕ T.cone.η → L' := T.cone.cone_combined_map (y ∘ T.theta_equiv) y'
  have existence_special_eigenvector : i' ∘ x = witt_index_inr_inr_inr_inl := by
    funext u
    rcases u with a | j
    · exact (congrFun witt_index_comp_eq a).symm
    · rfl
  have complex_sign_to_zmod2 : ∀ P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, i' (aeval x P) = aeval witt_index_inr_inr_inr_inl P := fun P => by
    rw [ring_hom_commutes_with_aeval_gaussian_theta_transformations, existence_special_eigenvector]
  have hii : i'.comp (algebraMap L L') = i := rfl
  have h_reg_cond : finrank L L' ≤ (s + 1) ^ s := by
    have hL := adjoin_degree_bound_gaussian_theta_transformations (K := L) (fun j => witt_index_inr_inr_inr_inl (Sum.inr j))
      (fun j => (q j).natDegree)
      (fun j => ⟨_, (hqm j).map _, Polynomial.natDegree_map_le, bounded_integral_power_and_root j⟩) Finset.univ
    rw [Finset.coe_univ, Set.image_univ] at hL
    refine hL.trans ((Finset.prod_le_pow_card _ _ (s + 1)
      fun j _ => (h_choose_property j).1.trans s.le_succ).trans ?_)
    rw [Finset.card_univ]
    exact Nat.pow_le_pow_right s.succ_pos card_cone_eta_le_s
  have hfin : finrank ℚ L' = finrank ℚ L * finrank L L' := (Module.finrank_mul_finrank ℚ L L').symm
  set d := finrank ℚ L with hd
  set S := G' (s + N + d) with h_s_def_3
  have moller_column_decomposition : 1 ≤ d := Module.finrank_pos
  obtain ⟨hS1, hS2, det_diophantine⟩ := poly_exp_bound_208_2000 hL s N d moller_column_decomposition
  have h_vec_mul_zero_2 : g + M ≤ s := by have := h_intro_var_41.level; omega
  have h_log_height_5 : G (g + N + M) ≤ S := (hL.1.1 (by omega : g + N + M ≤ s + N)).trans hS1
  have hr0 : (0 : ℝ) < finrank L L' := by exact_mod_cast Module.finrank_pos
  have h_tensor_nonzero : (T.c : ℂ) ≠ 0 := by exact_mod_cast T.quadratic_constant_positive.ne'
  have hy₁ : proportional_to_embedding i' (theta_series_zero_linear_term M τ) (algebraMap L L' ∘ y) := ⟨infinite_place_coefficient_data, h_second_component_7⟩
  have hxh : logHeight (x ∘ Sum.inl) = logHeight (algebraMap L L' ∘ y) :=
    logHeight_comp_equiv T.theta_equiv (algebraMap L L' ∘ y)
  have hyh : logHeight (algebraMap L L' ∘ y) = finrank L L' * logHeight y := bounded_height_framework.ring_localization_derivation.logHeight_extension_linear y
  have hS : (G (g + N + M) : ℝ) ≤ S := by exact_mod_cast h_log_height_5
  refine ⟨L', inferInstance, inferInstance, inferInstance, x, E₀, ?_⟩
  refine ⟨?_, fun a => rfl, hy1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfin]
    calc d * finrank L L' ≤ d * (s + 1) ^ s := Nat.mul_le_mul_left _ h_reg_cond
      _ = (s + 1) ^ s * d := Nat.mul_comm _ _
      _ ≤ S := hS2
  · obtain ⟨n, a, -, hΔ⟩ := (hU α).2
    refine ⟨fun P hP => i'.injective (by rw [complex_sign_to_zmod2, map_zero]; exact hxI P hP), α, Ne.isUnit ?_⟩
    show aeval x (U α) ≠ 0
    intro h
    apply hα
    rw [hΔ, map_nsmul, ← complex_sign_to_zmod2, h, map_zero, smul_zero]
  · refine ⟨fun h => ?_, f₀, fun h => ?_⟩
    · have h' := congrArg i' h
      rw [map_zero] at h'
      change i' (aeval x (T.D (Subtype.val ∘ E₀))) = 0 at h'
      rw [complex_sign_to_zmod2, hxD] at h'
      exact mul_ne_zero (mul_ne_zero h_tensor_nonzero (pow_ne_zero _ (inv_ne_zero h_nonneg_expression))) h_disjoint_surj_2 h'
    · have h' := congrArg i' h
      rw [map_zero, complex_sign_to_zmod2, hxW] at h'
      exact mul_ne_zero (mul_ne_zero h_tensor_nonzero (pow_ne_zero _ (inv_ne_zero h_nonneg_expression))) det_ne_zero_4 h'
  · intro v boolean_component_weight cons_le_sum_pairs h_lift_preserves_pair
    have hvc : cone_polynomial_data.busemann_retraction_structure T.cone witt_index_inr_inr_inr_inl (i' ∘ v) := by
      intro P hP
      have h := congrArg i' (boolean_component_weight P hP)
      rw [map_zero, map_sum] at h
      simpa [map_mul, complex_sign_to_zmod2] using h
    obtain ⟨μ, B, hB, h_mu_prop_2⟩ := h_prod_ne_zero (i' ∘ v) hvc
    have zero_lin_term_eq_one : infinite_place_coefficient_data⁻¹ * theta_series_zero_linear_term M τ (T.theta_equiv a₀) = 1 := by
      rw [linear_term_eq, hy1, map_one]
    have hB0 : B = 0 := by
      refine hK g M s R hR τ hτ E₀ h_disjoint_surj_2 (T.theta_equiv a₀) infinite_place_coefficient_data⁻¹ μ B (by rw [zero_lin_term_eq_one]; exact one_ne_zero) hB fun e e' => ?_
      have h := congrArg i' (h_lift_preserves_pair e e')
      rw [map_zero] at h
      unfold cone_polynomial_data.swap_properties at h
      rw [map_sum] at h
      rw [← h]
      refine (Fintype.sum_equiv T.theta_equiv _ _ fun c => ?_).symm
      have h_applied := h_mu_prop_2 c
      simp only [Function.comp_apply] at h_applied
      rw [map_mul, complex_sign_to_zmod2, h_applied, hxi_bound]
      congr 1
      change aeval witt_index_inr_inr_inr_inl (aeval _ _) = _
      rw [aeval_composition_tangent_approximation_valuation_bounds]
      refine congrArg (fun F => aeval F _) (funext fun o => ?_)
      cases o with
      | none => exact h_bound_65
      | some b => simp [hxi_bound]
    intro c
    apply i'.injective
    have h0 := h_mu_prop_2 a₀
    have h1 := h_mu_prop_2 c
    simp only [Function.comp_apply, cons_le_sum_pairs, map_zero, hB0, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, hxi_bound, zero_lin_term_eq_one, mul_one] at h0 h1
    have hμ : μ = 0 := by first | exact h0 | exact h0.symm | linear_combination -h0
    rw [h1, hμ, zero_mul, map_zero]
  · have hFG := (h_extra_hypothesis_4 g hg2 N).2 M hM hd₁ τ hτ L L' i' y (fun fr => aeval x (T.cone.W (T.phi_equiv_frame.symm fr))) hy₁ ⟨(T.c * infinite_place_coefficient_data⁻¹ ^ dimension_formula_g g)⁻¹, by
      funext fr
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, complex_sign_to_zmod2, hxW, Equiv.apply_symm_apply]
      field_simp⟩
    have hw : logHeight (fun fr => aeval x (T.cone.W (T.phi_equiv_frame.symm fr))) = logHeight (fun f => aeval x (T.cone.W f)) :=
      logHeight_comp_equiv T.phi_equiv_frame.symm (fun f => aeval x (T.cone.W f))
    unfold normalized_log_height_gaussian_theta_transformations_3 at hFG
    rw [hw] at hFG
    rw [T.k₁_eq, hxh, hyh]
    push_cast at hFG ⊢
    have h_log_height_7 := logHeight_nonneg (fun f => aeval x (T.cone.W f))
    have key : finrank L L' * (((dimension_formula_g g : ℝ) - 1 / (N + 1)) * logHeight y) ≤
        logHeight (fun f => aeval x (T.cone.W f)) + finrank L L' * ((G (g + N + M) : ℝ) * d) := by
      have := mul_le_mul_of_nonneg_left hFG hr0.le
      rwa [mul_add, mul_div_cancel₀ _ hr0.ne'] at this
    have hdr : (finrank ℚ L' : ℝ) = d * finrank L L' := by rw [hfin]; push_cast; ring
    rw [hdr]
    nlinarith [mul_le_mul_of_nonneg_right hS (by positivity : (0 : ℝ) ≤ d * finrank L L')]
  · have h_aux_result := (h_extra_49 g N hg2).2 M hM hd₂ τ hτ L' i' (algebraMap L L' ∘ y) hy₁
    dsimp only at h_aux_result
    have h2 := h_aux_result.2 (fun E => aeval x (T.D (Subtype.val ∘ E))) ⟨(T.c * infinite_place_coefficient_data⁻¹ ^ (g + 2))⁻¹, by
      funext E
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, complex_sign_to_zmod2, hxD]
      field_simp⟩
    rw [hxh]
    have h_finrank_nonneg : (0 : ℝ) ≤ finrank ℚ L' := by positivity
    change _ ≤ logHeight (fun E => aeval x (T.D (Subtype.val ∘ E))) + _
    nlinarith [mul_le_mul_of_nonneg_right hS h_finrank_nonneg]
  · intro D hD
    obtain ⟨Λ, hΛ⟩ := matrix_vector_existence τ (Subtype.val ∘ E₀) h_disjoint_surj_2 (T.c * infinite_place_coefficient_data⁻¹ ^ (g + 2))
      (mul_ne_zero h_tensor_nonzero (pow_ne_zero _ (inv_ne_zero h_nonneg_expression)))
    have hH : ∀ e : even_indexed_pair_type g M, eval_even_pair τ e =
        (i' ∘ (construct_cone_data T R U).embed_option_sigma x E₀ e) ᵥ* Λ := by
      intro e
      show (fun j => rational_point_lattice_term {j} M τ 0 e.1) = _
      rw [hΛ e.1]
      congr 1
      funext j
      simp only [Function.comp_apply]
      change _ = i' (aeval x (T.D (Subtype.val ∘ Function.update E₀ j e)))
      rw [complex_sign_to_zmod2, hxD, Function.comp_update]
    have hP := (hPos g N hg2).2 M hM hd₃ τ hτ L' i' (algebraMap L L' ∘ y) hy₁ _ Λ hH D hD
    refine property_downward_closed_weighted_homogeneous_main_theorem hP ?_
    rw [hxh]
    have h_finrank_nonneg : (0 : ℝ) ≤ finrank ℚ L' := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hS h_finrank_nonneg]
  · set ζ := aeval x T.root with hζ
    have h_root_of_unity : i' ζ = root_of_unity_exponential M := by rw [hζ, complex_sign_to_zmod2, h_bound_65]
    have hζ1 : ζ ^ (8 * M ^ 2) = 1 := i'.injective (by rw [map_pow, h_root_of_unity, root_of_unity_power_weighted_homogeneous_main_theorem hM, map_one])
    have hb := hC L' (derivation_rank_kernel_structure g M) (T.cone.θ × (construct_cone_data T R U).E × (construct_cone_data T R U).E × T.cone.θ)
      s (8 * M ^ 2) ζ (algebraMap L L' ∘ y) (fun q => R (T.theta_equiv q.1) q.2.1 q.2.2.1 (T.theta_equiv q.2.2.2)) (by positivity)
      hζ1 (fun q => (hR _ _ _).1 _)
    have heq : (fun q : T.cone.θ × (construct_cone_data T R U).E × (construct_cone_data T R U).E × T.cone.θ =>
        aeval x ((construct_cone_data T R U).R q.1 q.2.1 q.2.2.1 q.2.2.2)) =
        fun q => aeval (fun o : Option (derivation_rank_kernel_structure g M) => o.elim ζ (algebraMap L L' ∘ y))
          (R (T.theta_equiv q.1) q.2.1 q.2.2.1 (T.theta_equiv q.2.2.2)) := by
      funext q
      change aeval x (aeval _ _) = _
      rw [aeval_composition_tangent_approximation_valuation_bounds]
      refine congrArg (fun F => aeval F _) (funext fun o => ?_)
      cases o with
      | none => rfl
      | some b => simp [x, Cone.cone_combined_map]
    rw [heq, hxh]
    have hsS : (s : ℝ) ≤ S := by
      have : s ≤ S := le_trans (by omega : s ≤ s + N) ((hL.1.lower_tail_sup (s + N)).le.trans hS1)
      exact_mod_cast this
    have h_finrank_nonneg : (0 : ℝ) ≤ finrank ℚ L' := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hsS h_finrank_nonneg]
  · have h_separation_5 : ∀ α i, T.cone.eqn α i ∈ Set.range f := fun α => (eventually_near_zero α).1
    choose n Δ' hn h_delta_bound iterate_sum_bound_2 h_det_formula h_deformation using fun α => (eventually_near_zero α).2
    have hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ' α := fun α => ⟨n α, by
      obtain ⟨a, ha⟩ := hn α
      intro h0
      rw [h0] at ha
      exact (pow_ne_zero a (Nat.factorial_ne_zero s)) (Nat.eq_zero_of_zero_dvd ha), h_delta_bound α⟩
    have hfh : ∀ j, ∃ d, (f j).IsWeightedHomogeneous T.cone.action_2 d := fun j => (hf j).2.2
    have hqs : ∀ j, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
        q.eval₂ (rename Sum.inl).toRingHom (X (.inr j)) ∈ Ideal.span (Set.range f) :=
      fun j => ⟨q j, hqm j, h_prod_mem j⟩
    have log_height_upper_bound_height_bounds_and_monotonicity := cone_extension_main_bound T f Δ' hfh hqs h_separation_5 hΔ h_det_formula h_deformation h_intro_var_41 (fun j => (hf j).2.1) iterate_sum_bound_2
      (fun j => ⟨q j, hqm j, h_choose_property j, h_prod_mem j⟩)
    have hk : dimension_formula_g g ≤ (s + 2) ^ 2 := bounded_by_square (by omega)
    have hsz' := bounded_by_monotone log_height_upper_bound_height_bounds_and_monotonicity (N' := 2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d)
      ((Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.le_add_right _ _))
    have h_deriv_degree_le : finrank ℚ L' ≤ 2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d := by
      rw [hfin]
      calc d * finrank L L' ≤ d * (s + 1) ^ s := Nat.mul_le_mul_left _ h_reg_cond
        _ = (s + 1) ^ s * d := Nat.mul_comm _ _
        _ ≤ _ := Nat.le_add_left _ _
    have hadj : IntermediateField.adjoin L (Set.range y') = ⊤ := by
      apply IntermediateField.lift_injective
      have h1 : Subtype.val '' Set.range y' = Set.range fun j => witt_index_inr_inr_inr_inl (Sum.inr j) := by
        rw [← Set.range_comp]
        rfl
      rw [IntermediateField.lift_adjoin, h1]
      ext z
      rw [IntermediateField.lift, IntermediateField.mem_map]
      exact ⟨fun hz => ⟨⟨z, hz⟩, IntermediateField.mem_top, rfl⟩, fun ⟨w, _, hw⟩ => hw ▸ w.2⟩
    have hrel : ∀ P ∈ (cone_extension_by_span T f Δ' hfh hqs h_separation_5 hΔ h_det_formula h_deformation).I,
        aeval ((cone_extension_by_span T f Δ' hfh hqs h_separation_5 hΔ h_det_formula h_deformation).cone_combined_map (y ∘ T.theta_equiv) y') P = 0 := by
      intro P hP
      have h2 : i' (aeval x P) = 0 := (complex_sign_to_zmod2 P).trans (hxI P (span_range_le_cone hP))
      exact (map_eq_zero_iff i' i'.injective).mp h2
    have hdisc := discriminant_bound_double_quadratic_result _ _ _ hsz' h_deriv_degree_le L L' le_rfl (y ∘ T.theta_equiv) y' hadj hrel
    have hA := log_discriminant_nonneg_height_bound_system L
    have hh := logHeight_nonneg (y ∘ T.theta_equiv)
    have h_finrank_le_s : (finrank L L' : ℝ) ≤ S := by
      have : finrank L L' ≤ S := h_reg_cond.trans ((Nat.le_mul_of_pos_right _ moller_column_decomposition).trans hS2)
      exact_mod_cast this
    have h_exists_f_3 : (bound_double_quadratic (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) : ℝ) * d ≤ S := by
      exact_mod_cast det_diophantine
    have hF : (bound_double_quadratic (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) : ℝ) ≤ S := by
      have : bound_double_quadratic (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) ≤ S :=
        (Nat.le_mul_of_pos_right _ moller_column_decomposition).trans det_diophantine
      exact_mod_cast this
    have e1 := mul_le_mul_of_nonneg_right h_finrank_le_s hA
    have e2 := mul_le_mul_of_nonneg_right hF hh
    have eval_rename_sum_inr_eq_aeval_map : (bound_double_quadratic (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) : ℝ) *
        (logHeight (y ∘ T.theta_equiv) + d) ≤ S * logHeight (y ∘ T.theta_equiv) + S := by
      rw [mul_add]
      exact add_le_add e2 h_exists_f_3
    calc _ ≤ _ := hdisc
      _ ≤ S * Real.log |(discr L : ℝ)| + (S * logHeight (y ∘ T.theta_equiv) + S) := add_le_add e1 eval_rename_sum_inr_eq_aeval_map
      _ = _ := by ring

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.weighted_homogeneous_main_theorem

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data

public theorem unconditional_quadruple_implication_result : weighted_homogeneous_main_theorem :=
  weighted_homogeneous_main_theorem.conditional_result_1_weighted_homogeneous_main_theorem weighted_homogeneous_main_theorem.weighted_homogeneous_log_height_bound_weighted_homogeneous_main_theorem_2 weighted_homogeneous_main_theorem.main_theorem_30

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
