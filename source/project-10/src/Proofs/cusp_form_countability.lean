module
public import Proofs.modular_independence

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace modular_group_cusp_countability

lemma gamma1_subset_gamma0 {M N : ℕ} (hMN : M ∣ N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    γ ∈ Gamma0 M := by
  have h0 := Gamma1_in_Gamma0 N hγ
  rw [Gamma0_mem, CharP.intCast_eq_zero_iff (ZMod N) N] at h0
  rw [Gamma0_mem, CharP.intCast_eq_zero_iff (ZMod M) M]
  exact (Int.natCast_dvd_natCast.mpr hMN).trans h0

lemma in_gamma1 (N : ℕ) : lower_unipotent_matrix_valuation_height_bounds_5_3 N ∈ Gamma1 N := by
  rw [Gamma1_mem]
  simp [lower_unipotent_matrix_valuation_height_bounds_5_3]

lemma commutation_relation_modular_group_cusp_countability (N : ℕ) :
    lower_unipotent_matrix_valuation_height_bounds_5_3 N * ModularGroup.S = ModularGroup.S * ModularGroup.T ^ (-(N : ℤ)) := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S,
    ModularGroup.coe_T_zpow]
  simp only [lower_unipotent_matrix_valuation_height_bounds_5_3, Matrix.SpecialLinearGroup.coe_mk]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma j_invariant_periodic_under_scaling (hE : cusp_form_analyticity) {M N : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hM : 1 ≤ M) (hMN : M ∣ N) (hf : coeffs_match_qexpansion f a) (τ : ℍ) :
    period_function a (lower_unipotent_matrix_valuation_height_bounds_5_3 N • τ) = period_function a τ := by
  obtain ⟨-, -, hper, hlim⟩ := hE M f a hM hf
  have hg : lower_unipotent_matrix_valuation_height_bounds_5_3 N ∈ Gamma0 M := gamma1_subset_gamma0 hMN (in_gamma1 N)
  obtain ⟨l, hl⟩ := hlim ModularGroup.S
  have hT : Filter.Tendsto (fun τ' : ℍ => ModularGroup.T ^ (-(N : ℤ)) • τ') atImInfty atImInfty := by
    have hasFDeriv_im_of_hasDerivAt : (UpperHalfPlane.im ∘ fun τ' : ℍ => ModularGroup.T ^ (-(N : ℤ)) • τ') =
        UpperHalfPlane.im := by
      funext τ'
      rw [Function.comp_apply, modular_T_zpow_smul]
      simp
    rw [atImInfty, Filter.tendsto_comap_iff, hasFDeriv_im_of_hasDerivAt]
    exact Filter.tendsto_comap
  have hcomp : (fun τ' : ℍ => period_function a (lower_unipotent_matrix_valuation_height_bounds_5_3 N • ModularGroup.S • τ')) =
      (fun τ' : ℍ => period_function a (ModularGroup.S • τ')) ∘
        fun τ' : ℍ => ModularGroup.T ^ (-(N : ℤ)) • τ' := by
    funext τ'
    rw [Function.comp_apply, ← mul_smul, commutation_relation_modular_group_cusp_countability, mul_smul]
  have h1 : Filter.Tendsto (fun τ' : ℍ => period_function a (lower_unipotent_matrix_valuation_height_bounds_5_3 N • ModularGroup.S • τ') -
      period_function a (ModularGroup.S • τ')) atImInfty (nhds (l - l)) := by
    refine Filter.Tendsto.sub ?_ hl
    rw [hcomp]
    exact hl.comp hT
  have hconst : ∀ τ' : ℍ, period_function a (lower_unipotent_matrix_valuation_height_bounds_5_3 N • ModularGroup.S • τ') -
      period_function a (ModularGroup.S • τ') = period_function a (lower_unipotent_matrix_valuation_height_bounds_5_3 N • τ) - period_function a τ :=
    fun τ' => hper _ hg _ _
  simp only [hconst, sub_self] at h1
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h1)

lemma qparam_one_in_unit_ball (τ : ℍ) : Function.Periodic.qParam 1 (τ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ

lemma level_set_countable_in_ball (hE : cusp_form_analyticity) {M : ℕ} {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hf : coeffs_match_qexpansion f a) (ha : a 1 = 1) (c : ℂ) :
    ({q | formal_l_series a q = c} ∩ Metric.ball 0 1).Countable := by
  obtain ⟨han, homogeneous_poly_deriv_at_zero, -, -⟩ := hE M f a hM hf
  rcases han.eqOn_or_eventually_ne_of_preconnected analyticOnNhd_const
    (convex_ball (0 : ℂ) 1).isPreconnected with h | h
  · exfalso
    have house_zero_eq_zero_house_function_and_theta_polynomials : (f : ℍ → ℂ) = 0 := by
      funext τ
      have hd := homogeneous_poly_deriv_at_zero 1 τ
      have hc : (fun z : ℂ => period_function a ((1 : SL(2, ℤ)) • ofComplex z)) = fun _ => c := by
        funext z
        exact h (qparam_one_in_unit_ball _)
      rw [hc] at hd
      have h0 := hd.unique (hasDerivAt_const _ c)
      simpa [Real.pi_ne_zero, Complex.I_ne_zero] using h0
    have h1 := hf 1
    rw [house_zero_eq_zero_house_function_and_theta_polynomials, qExpansion_zero] at h1
    simp [ha] at h1
  · exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
      (isDiscrete_of_codiscreteWithin (s := {q | formal_l_series a q = c}) h)

lemma preimage_countable_under_sl2z (hE : cusp_form_analyticity) {M : ℕ} {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hf : coeffs_match_qexpansion f a) (ha : a 1 = 1) (σ : SL(2, ℤ)) {Z : Set ℂ}
    (morphism_evaluation_at_points : Z.Countable) : {τ : ℍ | period_function a (σ • τ) ∈ Z}.Countable := by
  have hS : ({q | formal_l_series a q ∈ Z} ∩ Metric.ball 0 1).Countable := by
    have hU : {q | formal_l_series a q ∈ Z} ∩ Metric.ball 0 1 =
        ⋃ c ∈ Z, ({q | formal_l_series a q = c} ∩ Metric.ball 0 1) := by
      ext q
      simp
    rw [hU]
    exact morphism_evaluation_at_points.biUnion fun c _ => level_set_countable_in_ball hE hM hf ha c
  have hinj : Function.Injective fun z : ℂ => 2 * π * Complex.I * z / 1 := by
    intro z w h
    simpa [Real.pi_ne_zero, Complex.I_ne_zero] using h
  have hC : ((fun τ : ℍ => Function.Periodic.qParam 1 (τ : ℂ)) ⁻¹'
      ({q | formal_l_series a q ∈ Z} ∩ Metric.ball 0 1)).Countable :=
    ((hS.preimage_cexp).preimage hinj).preimage UpperHalfPlane.coe_injective
  have hsub : {τ : ℍ | period_function a τ ∈ Z} ⊆ (fun τ : ℍ => Function.Periodic.qParam 1 (τ : ℂ)) ⁻¹'
      ({q | formal_l_series a q ∈ Z} ∩ Metric.ball 0 1) := fun τ hτ => ⟨hτ, qparam_one_in_unit_ball τ⟩
  exact (hC.mono hsub).preimage (MulAction.injective σ)

lemma equalization_set_countable (hE : cusp_form_analyticity) (hY : weierstrass_sigma_properties) {W : WeierstrassCurve ℂ}
    {L : PeriodPair} {M : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ} (hM : 1 ≤ M)
    (hf : coeffs_match_qexpansion f a) (ha : a 1 = 1) {γ γ' : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M)
    (hγ' : γ' ∈ Gamma0 M) (hl : period_function a (γ • I) - period_function a (γ' • I) ∉ L.lattice)
    (ρ : SL(2, ℤ)) :
    {τ : ℍ | elliptic_differential W L (period_function a ((γ * ρ) • τ)) =
      elliptic_differential W L (period_function a ((γ' * ρ) • τ))}.Countable := by
  obtain ⟨-, -, hper, -⟩ := hE M f a hM hf
  refine (preimage_countable_under_sl2z hE hM hf ha (γ' * ρ) ((hY W L).2.2 _ hl)).mono ?_
  intro τ hτ
  simp only [Set.mem_ofPred_eq] at hτ ⊢
  have key : period_function a ((γ * ρ) • τ) =
      period_function a ((γ' * ρ) • τ) + (period_function a (γ • I) - period_function a (γ' • I)) := by
    have h1 := hper γ hγ (ρ • τ) I
    have h2 := hper γ' hγ' (ρ • τ) I
    rw [mul_smul, mul_smul]
    linear_combination h1 - h2
  rwa [key] at hτ

lemma modular_parametrization_is_holomorphic (hE : cusp_form_analyticity) (hY : weierstrass_sigma_properties) (hH : q_series_convergence_property_valuation_height_bounds_5_4)
    {W : WeierstrassCurve ℤ} {L : PeriodPair} {M : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hΔ : W.Δ ≠ 0) (hL : period_pair_matches_invariants (W.map (Int.castRingHom ℂ)) L) (hM : 1 ≤ M)
    (hf : coeffs_match_qexpansion f a) (coeff_substitution : hecke_recurrence W a) :
    has_q_expansion_meromorphic fun τ => elliptic_differential (W.map (Int.castRingHom ℂ)) L (period_function a τ) := by
  obtain ⟨han, -, -, -⟩ := hE M f a hM hf
  obtain ⟨b, hb⟩ := hH W L a hΔ hL coeff_substitution
  exact ⟨elliptic_differential (W.map (Int.castRingHom ℂ)) L ∘ formal_l_series a, b,
    (hY _ L).1.comp_analyticOnNhd han, fun τ => rfl, hb⟩

end modular_group_cusp_countability

open modular_group_cusp_countability in
theorem main_theorem_modular_parametrization : modular_group_cusp_countability := by
  intro h_intro_16 h_transfer_2 valuation_bounds_3 hY hH hE
  obtain ⟨C, hC⟩ := h_intro_16
  refine ⟨16 * |C|, ?_⟩
  intro W L M N f a hΔ hL hN hMN coeff_substitution hf t δ hδ hinj
  have hM : 1 ≤ M := Nat.pos_of_dvd_of_pos hMN hN
  have ha : a 1 = 1 := coeff_substitution.2.1
  have h_delta_nonneg : ∀ i, δ i ∈ Gamma0 M := fun i => gamma1_subset_gamma0 hMN (hδ i)
  have holomorphic_result := modular_parametrization_is_holomorphic hE hY hH hΔ hL hM hf coeff_substitution
  have h_elliptic_diff_eq : ∀ τ : ℍ, elliptic_differential (W.map (Int.castRingHom ℂ)) L (period_function a (lower_unipotent_matrix_valuation_height_bounds_5_3 N • τ)) =
      elliptic_differential (W.map (Int.castRingHom ℂ)) L (period_function a τ) := fun τ => by
    rw [j_invariant_periodic_under_scaling hE hM hMN hf τ]
  have h_sl2_property : ∀ i j, i ≠ j → ∀ ρ : SL(2, ℤ),
      {τ : ℍ | elliptic_differential (W.map (Int.castRingHom ℂ)) L (period_function a ((δ i * ρ) • τ)) =
        elliptic_differential (W.map (Int.castRingHom ℂ)) L (period_function a ((δ j * ρ) • τ))}.Countable :=
    fun i j hij ρ => equalization_set_countable hE hY hM hf ha (h_delta_nonneg i) (h_delta_nonneg j)
      (fun h => hij (hinj i j h)) ρ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have nonvanishing_log_representation : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have h_log_bound_7 : C * (N : ℝ) ^ 2 * Real.log (2 * N) ≤ |C| * (N : ℝ) ^ 2 * Real.log (2 * N) := by
    have hpos : 0 ≤ (N : ℝ) ^ 2 * Real.log (2 * N) := by positivity
    have := mul_le_mul_of_nonneg_right (le_abs_self C) hpos
    linarith
  by_cases prime_ideal_div_tools : 5 ≤ N
  · obtain ⟨w, h_is_integral_adjoin, h_inv_in_o, h_result_7⟩ := h_transfer_2 N prime_ideal_div_tools
    obtain ⟨s, hs, h_exists_s⟩ := valuation_bounds_3 N hN
    have hbound := hC N w _ hN h_is_integral_adjoin holomorphic_result (fun τ => h_inv_in_o _ (in_gamma1 N) τ)
      h_elliptic_diff_eq (Fin t × s) (fun p => δ p.1 * p.2) ?_
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul] at hbound
      have hs' : (N : ℝ) ^ 2 ≤ 8 * s.card := by exact_mod_cast hs
      have e1 : (t : ℝ) * N ^ 2 ≤ 8 * ((t : ℝ) * s.card) := by
        have := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
        linarith
      have key : (t : ℝ) * N ^ 2 ≤ (8 * |C| * Real.log (2 * N)) * N ^ 2 := by linarith
      have ht := le_of_mul_le_mul_right key (by positivity)
      have := mul_nonneg (abs_nonneg C) nonvanishing_log_representation
      linarith
    · rintro ⟨i, σ⟩ ⟨j, σ'⟩ kernel_nonzero
      by_cases hσ : σ = σ'
      · subst hσ
        have hij : i ≠ j := fun h => kernel_nonzero (by rw [h])
        exact (h_sl2_property i j hij σ).mono fun τ hτ => hτ.2
      · have hρ : σ.1 * (σ'.1)⁻¹ ∉ Gamma1 N ∧ -(σ.1 * (σ'.1)⁻¹) ∉ Gamma1 N := by
          constructor
          · exact fun h => hσ (Subtype.ext (h_exists_s _ σ.2 _ σ'.2 (Or.inl h)))
          · exact fun h => hσ (Subtype.ext (h_exists_s _ σ.2 _ σ'.2 (Or.inr h)))
        refine ((h_result_7 _ hρ.1 hρ.2).preimage (MulAction.injective σ'.1)).mono fun τ hτ => ?_
        have h1 := hτ.1
        simp only [mul_smul, h_inv_in_o _ (hδ i), h_inv_in_o _ (hδ j)] at h1
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        rw [mul_smul, inv_smul_smul]
        exact h1
  · have ideal_power_membership_2 : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
    have hbound := hC N _ _ hN holomorphic_result holomorphic_result h_elliptic_diff_eq h_elliptic_diff_eq (Fin t) δ ?_
    · rw [Fintype.card_fin] at hbound
      have hsq : (N : ℝ) ^ 2 ≤ 16     := by nlinarith
      have := mul_le_mul_of_nonneg_right hsq (mul_nonneg (abs_nonneg C) nonvanishing_log_representation)
      linarith
    · intro i j hij
      exact (h_sl2_property i j hij 1).mono  fun τ hτ => by simpa using hτ.1

end valuation_height_bounds_4
