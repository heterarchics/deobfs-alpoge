import Mathlib
import Proofs.curve_decomposition_monotone

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.K.smoothness_algebra

open Metric Set Module

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem zero_set_cardinality_bound_smoothness_algebra (h1 : adjoin_range_T) (h_abs_bound_3 : zero_bound_transfer) (h2b : implicit_function_bound) (c_lt_two_pow : frame_transfer_lift_frame_transfer) (inv_k_sq_cancel : local_diffeomorphism_consequences) (h_tower_rewrite : lift_extension_with_barrier) (h5 : finite_cover_by_lifts)
    (reduction_coordinate_height_dichotomy : floor_interval_norm_bounds) (C : matrix_inverse_data X) (M α K : ℕ) (b : ℕ → ℕ) (ξ : X → X →L[ℝ] X) (c : X → ℂ) (F : X → V)
    (Z : Finset X) (hM : 10 ≤ M) (hX : finrank ℝ X ≤ M) (hα2 : 2 ≤ α) (hα : α ≤ 3 * M ^ 2)
    (hb : Monotone b) (h_uniform_zero_bound : uniform_zero_bound C b) (hN : equidistribution_structure C α ξ) (hFI : complex_factorization C α ξ K c) (hF : weakly_constructible C α F)
    (hdim : finrank ℝ V + 2 = finrank ℝ X) (hH : local_diffeomorphism C.U (fun x => (F x, c x)))
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ x ∈ Z, x ∈ C.U ∧ (F x, c x) = 0) :
    (Z.card : ℝ) ≤ 2 * (16 * ((α : ℝ) * K + 3) + 4) * b (M ^ 9) := by
  classical
  have hS := hN.smooth
  obtain ⟨ρ, hρ, h_delta_bound_3, h_teichmuller_mem⟩ := hN.coannihilator_map_to_series
  set R₀ : ℝ := ∑ x ∈ Z, ρ x with hR₀
  have nonvanishing_jac : ∀ x ∈ Z, ρ x ≤ R₀ := fun x hx =>
    Finset.single_le_sum (f := ρ) (fun y hy => h_delta_bound_3 y (one_point_weighted_sum_probabilistic_independence_bounds y hy).1) hx
  set power_bound_property : Set X := {x | x ∈ C.U ∧ ρ x ≤ R₀ + 1} with hKc
  have hKU : power_bound_property ⊆ C.U := fun x hx => hx.1
  obtain ⟨ε, hε, cone_witt_cond⟩ := (inv_k_sq_cancel X _ _ _ hH).2.2 power_bound_property (h_teichmuller_mem _) hKU
  obtain ⟨B, hB⟩ := (h_teichmuller_mem (R₀ + 1)).exists_bound_of_continuousOn (f := c)
    (hFI.diff.continuousOn.mono hKU)
  have hcd : ∀ x ∈ C.U, DifferentiableAt ℝ c x := fun x hx =>
    (hFI.diff.differentiableOn one_ne_zero).differentiableAt (hS.1.mem_nhds hx)
  have hfd : ∀ x ∈ C.U, ∀ ζ, fderiv ℝ (fun y => (F y, c y)) x ζ = (fderiv ℝ F x ζ, fderiv ℝ c x ζ) := by
    intro x hx ζ
    rw [(smooth_implies_differentiable_smoothness_algebra h1 hS hF hx).fderiv_prodMk (hcd x hx)]; rfl
  set W : ℝ := 16 * ((α : ℝ) * K + 3) + 4 with hW
  have h_w_nonneg : 0 ≤ W := by positivity
  have key : ∀ G : ℕ, (G : ℝ) * Z.card ≤ b (M ^ 9) * (W * (2 * G + 16 * |B| / ε + 8)) := by
    intro G
    set d : Fin G → V × ℂ := fun g => (0, Complex.exp (((g : ℝ) / G : ℝ) * Complex.I)) with hd
    obtain ⟨R, -, valuation_compat, hex⟩ := h_tower_rewrite X _ C.U _ ρ R₀ (Z × Fin G) (fun i => i.1.1) (fun i => d i.2) hH
      ((h1 X C).1 hS ℝ α ρ (scalar_smooth_implies_vector_smooth h1 hρ)) h_teichmuller_mem fun i => ⟨(one_point_weighted_sum_probabilistic_independence_bounds _ i.1.2).1, nonvanishing_jac _ i.1.2, fun h =>
        Complex.exp_ne_zero _ (congrArg Prod.snd h)⟩
    choose τ σ hτ hL h0 h_rho_bound_5 ζ hζ1 choose_last using hex
    have hL' : ∀ i, Lift C.U (fun x => (F x, c x)) 0 (d i.2) 0 (τ i) (σ i) := fun i => by
      have := hL i
      simp only [(one_point_weighted_sum_probabilistic_independence_bounds _ i.1.2).2] at this
      exact this
    set e : Z × Fin G → X := fun i => σ i (τ i) with he
    have heU : ∀ i, e i ∈ C.U ∧ (F (e i), c (e i)) = τ i • d i.2 := fun i => by
      simpa using (hL' i).2 (τ i) ⟨(hτ i).le, le_rfl⟩
    have heF : ∀ i, F (e i) = 0 := fun i => by simpa [hd] using congrArg Prod.fst (heU i).2
    have h_all_e_in_k2 : ∀ i, e i ∈ power_bound_property := fun i => ⟨(heU i).1, by rw [h_rho_bound_5 i]; exact valuation_compat.le⟩
    have h_rho_bound : weakly_constructible C α (fun x => ρ x - R) :=
      scalar_smooth_implies_vector_smooth h1 (.congr (fun x _ => by ring) (.add hρ (.mono (Nat.zero_le _) (.const (-R)))))
    have h_fderiv_eq_3 : ∀ x ∈ C.U, ∀ z, fderiv ℝ (fun y => (F y, ρ y - R)) x z =
        (fderiv ℝ F x z, fderiv ℝ ρ x z) := by
      intro x hx z
      rw [(smooth_implies_differentiable_smoothness_algebra h1 hS hF hx).fderiv_prodMk (smooth_implies_differentiable_smoothness_algebra h1 hS h_rho_bound hx), fderiv_sub_const]; rfl
    obtain ⟨n, a, a', s, hn, hcov, h_intro_b⟩ := curve_decomposition_on_zero_set h1 h_abs_bound_3 h2b c_lt_two_pow inv_k_sq_cancel h5 C M α K b ξ c
      (fun x => (F x, ρ x - R)) (Finset.univ.image e) hM hX hα2 hα hb h_uniform_zero_bound hN hFI (pair_vector_smoothness hF h_rho_bound)
      (by rw [finrank_prod, finrank_self]; omega) power_bound_property (h_teichmuller_mem _) hKU
      (fun x hx h => ⟨hx, by have := congrArg Prod.snd h; simp only [Prod.snd_zero] at this; linarith⟩)
      (fun x hx z coordinate_satisfies_H hz2 => (hH.2.2 x hx).1 (by
        rw [h_fderiv_eq_3 x hx] at coordinate_satisfies_H
        rw [hfd x hx, map_zero, hz2, show fderiv ℝ F x z = 0 from congrArg Prod.fst coordinate_satisfies_H]; rfl))
      (fun x hx => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        refine ⟨(heU i).1, by rw [heF i, h_rho_bound_5 i, sub_self]; rfl, ?_⟩
        rintro ⟨v, r⟩
        obtain ⟨z, hz⟩ := (hH.2.2 _ (heU i).1).2 (v, 0)
        rw [hfd _ (heU i).1] at hz
        have matrix_right_inverse : fderiv ℝ F (e i) (ζ i) = 0 := by
          have := hζ1 i
          rw [hfd _ (heU i).1] at this
          exact congrArg Prod.fst this
        have matrix_left_inverse : fderiv ℝ ρ (e i) (ζ i) ≠ 0 := choose_last i
        refine ⟨z + ((r - fderiv ℝ ρ (e i) z) / fderiv ℝ ρ (e i) (ζ i)) • ζ i, ?_⟩
        rw [h_fderiv_eq_3 _ (heU i).1, map_add, map_add, map_smul, map_smul, matrix_right_inverse, smul_zero, add_zero,
          show fderiv ℝ F (e i) z = v from congrArg Prod.fst hz, smul_eq_mul]
        congr 1
        field_simp
        ring)
    choose pair_element tt h_norm_sq_nonneg hst using fun i => hcov (e i) (Finset.mem_image_of_mem e (Finset.mem_univ i))
    have hsep : ∀ (p p' : Z) (g : Fin G) (s' : V × ℂ → X),
        ContinuousOn s' (ball (F (e (p, g)), c (e (p, g))) ε) →
        s' (F (e (p, g)), c (e (p, g))) = e (p, g) →
        (∀ v ∈ ball (F (e (p, g)), c (e (p, g))) ε, s' v ∈ C.U ∧ (F (s' v), c (s' v)) = v) →
        (F (e (p', g)), c (e (p', g))) ∈ ball (F (e (p, g)), c (e (p, g))) ε →
        e (p', g) = s' (F (e (p', g)), c (e (p', g))) → p = p' := by
      intro p p' g s' q_bracket_bound pm_identity ev_negation_identity four_arg_typed_product field_extension_rational_function_closure
      have := inst_mem_setOf inv_k_sq_cancel hH (hτ (p, g)).le (hτ (p', g)).le (hL' (p, g)) (hL' (p', g)) s' q_bracket_bound pm_identity ev_negation_identity four_arg_typed_product field_extension_rational_function_closure
      rw [h0, h0] at this
      exact Subtype.ext this
    set E : Fin n → Fin G → Finset ℝ := fun j g =>
      (Finset.univ.filter fun p : Z => pair_element (p, g) = j).image fun p => tt (p, g) with hE
    have he_exists : ∀ j g, ∀ t ∈ E j g, ∃ p : Z, tt (p, g) = t ∧ t ∈ Ioo (a j) (a' j) ∧ s j t = e (p, g) := by
      intro j g t ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
      obtain rfl := (Finset.mem_filter.1 hp).2
      exact ⟨p, rfl, h_norm_sq_nonneg _, hst _⟩
    have hcard : ∀ g, ∑ j, (E j g).card = Z.card := by
      intro g
      have : ∀ j, (E j g).card = (Finset.univ.filter fun p : Z => pair_element (p, g) = j).card := by
        intro j
        refine Finset.card_image_of_injOn fun p hp p' hp' hpp => ?_
        have e1 := (Finset.mem_filter.1 hp).2
        have e2 := (Finset.mem_filter.1 hp').2
        have g_inverse_lipschitz : e (p', g) = e (p, g) := by
          rw [← hst (p, g), ← hst (p', g), e1, e2]; exact congrArg _ hpp.symm
        obtain ⟨s', q_bracket_bound, pm_identity, ev_negation_identity⟩ := cone_witt_cond _ (h_all_e_in_k2 (p, g))
        exact hsep p p' g s' q_bracket_bound pm_identity ev_negation_identity (by rw [g_inverse_lipschitz]; exact mem_ball_self hε) (by rw [g_inverse_lipschitz]; exact pm_identity.symm)
      simp only [this]
      rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)]
      simp
    have house_one_le_one_house_function_and_theta_polynomials : ∀ j, (∑ g, ((E j g).card : ℝ)) ≤ W * (2 * G + 16 * |B| / ε + 8) := by
      intro j
      obtain ⟨hc, hp, κ', type_var, Φ, Φ', hk⟩ := h_intro_b j
      have hF0 : ∀ t ∈ Icc (a j) (a' j), F (s j t) = 0 := fun t ht => congrArg Prod.fst (hp t ht).2
      refine reduction_coordinate_height_dichotomy (a j) (a' j) _ |B| ε G (fun t => c (s j t)) κ' type_var Φ Φ' (E j) hε (by positivity)
        (abs_nonneg _) (fun t ht => ?_) (fun g t ht => ?_) (fun g t ht t' ht' hlt => ?_)
      · obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span, bounded_isotropic_set_cardinality⟩ := hk t ht
        obtain ⟨u1, double_submodule_via_product⟩ := hp t (Ioo_subset_Icc_self ht)
        refine ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span, bounded_isotropic_set_cardinality, le_trans (hB _ ⟨u1, ?_⟩) (le_abs_self _)⟩
        have := congrArg Prod.snd double_submodule_via_product
        simp only [Prod.snd_zero] at this
        linarith
      · obtain ⟨p, -, u1, double_submodule_via_product⟩ := he_exists j g t ht
        refine ⟨u1, ?_⟩
        have triple_product_of_t_minus_one_is_zero : c (e (p, g)) = τ (p, g) • Complex.exp (((g : ℝ) / G : ℝ) * Complex.I) :=
          congrArg Prod.snd (heU (p, g)).2
        show (c (s j t) * _).im = 0
        rw [double_submodule_via_product, triple_product_of_t_minus_one_is_zero, Complex.real_smul, mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel]
        simp
      · by_contra hcon
        push Not at hcon
        obtain ⟨p, v0, v1, v2⟩ := he_exists j g t ht
        obtain ⟨p', w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity⟩ := he_exists j g t' ht'
        have hsub : Icc t t' ⊆ Icc (a j) (a' j) := Icc_subset_Icc v1.1.le w_of_EE_identity.2.le
        obtain ⟨s', q_bracket_bound, pm_identity, ev_negation_identity⟩ := cone_witt_cond _ (h_all_e_in_k2 (p, g))
        have hball : ∀ x ∈ Icc t t', (F (s j x), c (s j x)) ∈ ball (F (e (p, g)), c (e (p, g))) ε := by
          intro x hx
          rw [mem_ball, Prod.dist_eq, hF0 x (hsub hx), heF, dist_self, ← v2, dist_eq_norm]
          exact max_lt hε (hcon x hx)
        have hcont : ContinuousOn (fun x => (F (s j x), c (s j x))) (Icc t t') :=
          hH.2.1.continuousOn.comp (hc.mono hsub) fun x hx => (hp x (hsub hx)).1
        have := (inv_k_sq_cancel X _ _ _ hH).1 t t' (s j) (fun x => s' (F (s j x), c (s j x))) (hc.mono hsub)
          (q_bracket_bound.comp hcont hball)
          (fun x hx => ⟨(hp x (hsub hx)).1, (ev_negation_identity _ (hball x hx)).1, (ev_negation_identity _ (hball x hx)).2.symm⟩)
          ⟨t, ⟨le_rfl, hlt.le⟩, by show s j t = s' _; rw [v2]; exact pm_identity.symm⟩ t' ⟨hlt.le, le_rfl⟩
        have hpp := hsep p p' g s' q_bracket_bound pm_identity ev_negation_identity (by rw [← w_of_WEx_identity]; exact hball t' ⟨hlt.le, le_rfl⟩)
          (by rw [← w_of_WEx_identity]; exact this)
        rw [← v0, ← w_is_grade_zero, hpp] at hlt
        exact lt_irrefl _ hlt
    calc (G : ℝ) * Z.card = ∑ g : Fin G, ∑ j, ((E j g).card : ℝ) := by
          simp only [← Nat.cast_sum, hcard]; simp
      _ = ∑ j, ∑ g : Fin G, ((E j g).card : ℝ) := Finset.sum_comm
      _ ≤ ∑ _j : Fin n, W * (2 * G + 16 * |B| / ε + 8) := Finset.sum_le_sum fun j _ => house_one_le_one_house_function_and_theta_polynomials j
      _ = n * (W * (2 * G + 16 * |B| / ε + 8)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  by_contra hcon
  push Not at hcon
  obtain ⟨G, hG⟩ := exists_nat_gt (b (M ^ 9) * (W * (16 * |B| / ε + 8)) / (Z.card - 2 * W * b (M ^ 9)))
  rw [div_lt_iff₀ (by linarith)] at hG
  have := key G
  linarith

end bounded_height_finiteness.K.smoothness_algebra

namespace bounded_height_finiteness.K

open Module smoothness_algebra

theorem zero_set_cardinality_bound_lift_frame_transfer_3 (h1 : adjoin_range_T) (h_abs_bound_3 : zero_bound_transfer) (h2b : implicit_function_bound) (c_lt_two_pow : frame_transfer_lift_frame_transfer) (inv_k_sq_cancel : local_diffeomorphism_consequences) (h_tower_rewrite : lift_extension_with_barrier) (h5 : finite_cover_by_lifts)
    (reduction_coordinate_height_dichotomy : floor_interval_norm_bounds) : ackermann_lower_bound_7 := by
  intro X V _ _ _ _ _ _ C M K b ξ c F Z hM hK hX hb h_uniform_zero_bound hN hFI hF one_point_weighted_sum_probabilistic_independence_bounds
  rcases Z.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hS := hN.smooth
  have hdim : finrank ℝ (V × ℂ) = finrank ℝ X :=
    (LinearEquiv.ofBijective (fderiv ℝ (fun y => (F y, c y)) x₀).toLinearMap
      (one_point_weighted_sum_probabilistic_independence_bounds x₀ hx₀).2.2).finrank_eq.symm
  obtain ⟨μ, A, k, g, -, -, hμ, hA, -, -⟩ := hFI.ex
  obtain ⟨J, left_kernel_of_one_minus_eps, h_det_product_inverse⟩ := ((h1 X C).2.2.1 (V × ℂ) (M + M)
    (fun x => ((fderiv ℝ F x).prod (A x)).comp (ξ x))
    (fun e => pair_vector_smoothness (deriv_composition_smoothness h1 hN hF e) (vector_smoothness_degree_monotone (hA e) (by omega)))).1 hdim
  have hJ2 : hermitian_complex_structure C (2 * M ^ 2) J := .mono (by nlinarith) left_kernel_of_one_minus_eps
  have hiff : ∀ x ∈ C.U, J x ≠ 0 ↔ Function.Bijective (fderiv ℝ (fun y => (F y, c y)) x) := by
    intro x hx
    have hcd : DifferentiableAt ℝ c x :=
      (hFI.diff.differentiableOn one_ne_zero).differentiableAt (hS.1.mem_nhds hx)
    have e : ⇑(fderiv ℝ (fun y => (F y, c y)) x) =
        (Equiv.prodCongr (Equiv.refl V) (Equiv.mulLeft₀ (μ x) (hμ x hx).1)) ∘
          ((fderiv ℝ F x).prod (A x)) := by
      funext z
      rw [(smooth_implies_differentiable_smoothness_algebra h1 hS hF hx).fderiv_prodMk hcd]
      exact Prod.ext rfl ((hμ x hx).2 z)
    rw [h_det_product_inverse x, e, Equiv.comp_bijective]
    exact Function.Bijective.of_comp_iff (⇑((fderiv ℝ F x).prod (A x))) (hN.bij x hx)
  obtain ⟨hN1, h_second_component_3⟩ := (c_lt_two_pow X X C M ξ (by omega) hN).1 _ J hJ2
  have lam_ge_hundred : 100 ≤ M ^ 2 := by nlinarith
  have m_le_m_sq : 10 * M ≤ M ^ 2 := by nlinarith
  have log_bound_2 := zero_set_cardinality_bound_smoothness_algebra h1 h_abs_bound_3 h2b c_lt_two_pow inv_k_sq_cancel h_tower_rewrite h5 reduction_coordinate_height_dichotomy (C.unit_avoidance_subset J) M (M + 2 * M ^ 2 + 2) K
    (fun m => b (m + 2 * M ^ 2 + 3)) ξ c F Z hM hX (by omega) (by omega)
    (fun _ _ h => hb (by omega)) ((h2b X C b _ hS).2.1 J hJ2 h_uniform_zero_bound) hN1 (h_second_component_3 K c hFI)
    (fun l => scalar_mult_preserves_smoothness J (.mono (by omega) (hF l)))
    (by rw [← hdim, finrank_prod, Complex.finrank_real_complex])
    ⟨hN1.smooth.1, (((h1 X C).1 hS V M F hF).prodMk hFI.diff).mono fun x hx => hx.1,
      fun x hx => (hiff x hx.1).1 hx.2⟩
    fun x hx => ⟨⟨(one_point_weighted_sum_probabilistic_independence_bounds x hx).1, (hiff x (one_point_weighted_sum_probabilistic_independence_bounds x hx).1).2 (one_point_weighted_sum_probabilistic_independence_bounds x hx).2.2⟩, (one_point_weighted_sum_probabilistic_independence_bounds x hx).2.1⟩
  have logHeight_nat_bound : Z.card ≤ 2 * (16 * ((M + 2 * M ^ 2 + 2) * K + 3) + 4) * b (M ^ 9 + 2 * M ^ 2 + 3) := by
    exact_mod_cast log_bound_2
  have h_sub_ne_zero : M ^ 2 ≤ M ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have eval_sum_result : 10 * M ^ 9 ≤ M ^ 10 := by rw [pow_succ' M 9]; exact Nat.mul_le_mul_right _ hM
  refine logHeight_nat_bound.trans (Nat.mul_le_mul ?_ (hb (by omega)))
  have eventually_property_c_at_top : M ^ 4 = M ^ 2 * M ^ 2 := by ring
  have q_bracket_bound : (M + 2 * M ^ 2 + 2) * K ≤ 3 * M ^ 2 * K := Nat.mul_le_mul_right _ (by omega)
  have pm_identity : 100 * (M ^ 2 * K) ≤ K * M ^ 4 := by rw [eventually_property_c_at_top]; nlinarith [Nat.zero_le (M ^ 2 * K)]
  have ev_negation_identity : 100 ≤ M ^ 2 * K := by nlinarith
  nlinarith

end bounded_height_finiteness.K
