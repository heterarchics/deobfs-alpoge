import Mathlib
import Proofs.weierstrass_curve_parametrization_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open UpperHalfPlane ModularForm Filter Topology MatrixGroups SlashInvariantForm
  SlashInvariantFormClass Real Polynomial

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization

noncomputable section

def equiv_cone_units_to_ideal_torsion (L : PeriodPair) : (Fin 2 → ℤ) ≃ L.lattice :=
  (finTwoArrowEquiv ℤ).trans ((Equiv.prodComm ℤ ℤ).trans L.latticeEquivProd.symm.toEquiv)

lemma lattice_elem_as_complex_linear_combination (L : PeriodPair) (v : Fin 2 → ℤ) :
    ((equiv_cone_units_to_ideal_torsion L v : L.lattice) : ℂ) = (v 1 : ℂ) * L.ω₁ + (v 0 : ℂ) * L.ω₂ := by
  show ((L.latticeEquivProd.symm (v 1, v 0) : L.lattice) : ℂ) = _
  rw [PeriodPair.latticeEquiv_symm_apply]

lemma G_k_as_eisenstein_sum (L : PeriodPair) (τ : ℍ) (h1 : L.ω₁ = 1) (h2 : L.ω₂ = (τ : ℂ))
    (k : ℕ) : L.G k = ∑' v : Fin 2 → ℤ, EisensteinSeries.eisSummand k v τ := by
  rw [PeriodPair.G, ← (equiv_cone_units_to_ideal_torsion L).tsum_eq]
  refine tsum_congr fun v => ?_
  rw [lattice_elem_as_complex_linear_combination, h1, h2, EisensteinSeries.eisSummand, zpow_neg, zpow_natCast]
  congr 2
  ring

lemma E_k_as_eisenstein_series (k : ℕ) (hk : 3 ≤ k) (τ : ℍ) :
    ModularForm.E hk τ = (1 / 2 : ℂ) * _root_.eisensteinSeries (N := 1) 0 k τ := rfl

lemma G_k_equals_zeta_times_E_k (L : PeriodPair) (τ : ℍ) (h1 : L.ω₁ = 1) (h2 : L.ω₂ = (τ : ℂ)) (k : ℕ)
    (hk : 3 ≤ k) : L.G k = 2 * riemannZeta k * ModularForm.E hk τ := by
  rw [G_k_as_eisenstein_sum L τ h1 h2, tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk,
    E_k_as_eisenstein_series]
  ring

lemma g_homogeneous_in_gamma (L L' : PeriodPair) (s : ℂ) (h1 : L'.ω₁ = s * L.ω₁) (h2 : L'.ω₂ = s * L.ω₂)
    (k : ℕ) : L'.G k = (s ^ k)⁻¹ * L.G k := by
  let e : L.lattice ≃ L'.lattice :=
    L.latticeEquivProd.toEquiv.trans L'.latticeEquivProd.symm.toEquiv
  have he : ∀ l : L.lattice, ((e l : L'.lattice) : ℂ) = s * l := by
    intro l
    have hl := L.latticeEquiv_symm_apply (L.latticeEquivProd l)
    rw [LinearEquiv.symm_apply_apply] at hl
    show ((L'.latticeEquivProd.symm (L.latticeEquivProd l) : L'.lattice) : ℂ) = _
    rw [PeriodPair.latticeEquiv_symm_apply, h1, h2, hl]
    ring
  rw [PeriodPair.G, PeriodPair.G, ← e.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [he, mul_pow, mul_inv]

lemma E4_tends_to_one_at_infinity : Tendsto (fun z : ℍ => E₄ z) atImInfty (𝓝 1) := by
  have h_analytic_at_cusp := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hT := (h_analytic_at_cusp.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).congr
    (fun τ ↦ SlashInvariantFormClass.eq_cuspFunction E₄ τ one_mem_strictPeriods_SL one_ne_zero)
  have h0 := EisensteinSeries.E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩
  simp [UpperHalfPlane.qExpansion_coeff] at h0
  rw [h0] at hT
  exact hT

lemma e4_cubed_is_discriminant_multiple_eisenstein_series_modular_parametrization : elliptic_torsion_conjecture.weierstrass_period_bounds.U.e4_cubed_is_discriminant_multiple_weierstrass_curve_parametrization := by
  intro c
  by_contra h_measure_bound
  have kernel_nonzero : ∀ τ : ℍ, E₄ τ ^ 3 ≠ c * ModularForm.discriminant τ := fun τ h => h_measure_bound ⟨τ, h⟩
  let D : ModularForm 𝒮ℒ 12 :=
    ModularForm.mcast (by decide) (E₄.pow 3) - c • (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
  have hD : ∀ z, D z = E₄ z ^ 3 - c * ModularForm.discriminant z := by
    intro z
    have hp : (E₄.pow 3) z = E₄ z ^ 3 := by
      rw [ModularForm.coe_pow]
      rfl
    simp [D, CuspForm.coe_discriminant, hp]
  have h_d_nonempty : ∀ z, D z ≠ 0 := fun z => by rw [hD]; exact sub_ne_zero.mpr (kernel_nonzero z)
  have h_discriminant_div : ∀ γ : SL(2, ℤ), (fun z ↦ ModularForm.discriminant z / D z) ∣[(0:ℤ)] γ =
      fun z ↦ ModularForm.discriminant z / D z := by
    intro γ
    have hγ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
    change (⇑CuspForm.discriminant / ⇑D) ∣[(12:ℤ) - 12] γ = ⇑CuspForm.discriminant / ⇑D
    simp_rw [div_slash_SL2, SL_slash, slash_action_eqn _ _ hγ]
  have hΔ : Tendsto (fun z => ModularForm.discriminant z) atImInfty (𝓝 0) :=
    discriminant_isZeroAtImInfty
  have hD1 : Tendsto (fun z => D z) atImInfty (𝓝 1) := by
    simp_rw [hD]
    simpa using (E4_tends_to_one_at_infinity.pow 3).sub (hΔ.const_mul c)
  have htend : Tendsto (fun z ↦ ModularForm.discriminant z / D z) atImInfty (𝓝 0) := by
    have := hΔ.div hD1 one_ne_zero
    rw [zero_div] at this
    exact this
  let F : ModularForm 𝒮ℒ 0 :=
    { toFun z := ModularForm.discriminant z / D z
      slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ h_discriminant_div γ
      holo' := CuspForm.discriminant.holo'.div D.holo' h_d_nonempty
      bdd_at_cusps' {c'} hc := by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [h_discriminant_div γ]
        exact htend.isBigO_one ℝ }
  obtain ⟨k, hk⟩ := ModularFormClass.levelOne_weight_zero_const F
  have hF : Tendsto (⇑F) atImInfty (𝓝 0) := htend
  rw [hk] at hF
  have transition_matrix_existence : k = 0 := tendsto_const_nhds_iff.mp hF
  have h3 : ModularForm.discriminant UpperHalfPlane.I / D UpperHalfPlane.I = 0 := by
    have := congrFun hk UpperHalfPlane.I
    rw [transition_matrix_existence] at this
    exact this
  exact div_ne_zero (discriminant_ne_zero _) (h_d_nonempty _) h3

def mk_period_pair_of_upper_half_plane (a b : ℂ) (h : 0 < (b / a).im) : PeriodPair where
  ω₁ := a
  ω₂ := b
  indep := by
    have ha : a ≠ 0 := by
      rintro rfl
      simp at h
    refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
    have hst' : (s : ℂ) + (t : ℂ) * (b / a) = 0 := by
      rw [Complex.real_smul, Complex.real_smul] at hst
      field_simp
      linear_combination hst
    have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im hst'
    have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re hst'
    simp at hasFDeriv_im_of_hasDerivAt hasFDeriv_re_of_hasDerivAt
    have ht : t = 0 := by
      rcases hasFDeriv_im_of_hasDerivAt with h1 | h1
      · exact h1
      · exact absurd h1 h.ne'
    subst ht
    simpa using hasFDeriv_re_of_hasDerivAt

lemma omega1_nonzero_eisenstein_series_modular_parametrization (L : PeriodPair) : L.ω₁ ≠ 0 := by
  have := L.indep.ne_zero 0
  simpa using this

lemma omega2_over_omega1_has_nonzero_imaginary_part (L : PeriodPair) : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro h0
  have h1 := omega1_nonzero_eisenstein_series_modular_parametrization L
  have hr : L.ω₂ / L.ω₁ = ((L.ω₂ / L.ω₁).re : ℂ) := Complex.ext (by simp) (by simp [h0])
  have hω : L.ω₂ = ((L.ω₂ / L.ω₁).re : ℂ) * L.ω₁ := by
    rw [← hr]
    field_simp
  have := LinearIndependent.pair_iff.mp L.indep (L.ω₂ / L.ω₁).re (-1) (by
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    linear_combination -hω)
  norm_num at this

lemma period_pair_lattice_eq_of_sl2z (L L' : PeriodPair) (a b c d : ℤ) (differentiability_of_matrix_determinant : (a * d - b * c) ^ 2 = 1)
    (h1 : L'.ω₁ = c * L.ω₂ + d * L.ω₁) (h2 : L'.ω₂ = a * L.ω₂ + b * L.ω₁) :
    L'.lattice = L.lattice := by
  have hdet' : ((a : ℂ) * d - b * c) ^ 2 = 1 := by exact_mod_cast differentiability_of_matrix_determinant
  apply le_antisymm
  · rw [PeriodPair.lattice, Submodule.span_le]
    refine Set.insert_subset_iff.mpr ⟨?_, Set.singleton_subset_iff.mpr ?_⟩
    · exact PeriodPair.mem_lattice.mpr ⟨d, c, by rw [h1]; ring⟩
    · exact PeriodPair.mem_lattice.mpr ⟨b, a, by rw [h2]; ring⟩
  · rw [PeriodPair.lattice, Submodule.span_le]
    refine Set.insert_subset_iff.mpr ⟨?_, Set.singleton_subset_iff.mpr ?_⟩
    · refine PeriodPair.mem_lattice.mpr ⟨(a * d - b * c) * a, -((a * d - b * c) * c), ?_⟩
      rw [h1, h2]
      push_cast
      linear_combination L.ω₁ * hdet'
    · refine PeriodPair.mem_lattice.mpr ⟨-((a * d - b * c) * b), (a * d - b * c) * d, ?_⟩
      rw [h1, h2]
      push_cast
      linear_combination L.ω₂ * hdet'

lemma period_pair_normalized_exists (L : PeriodPair) : ∃ L' : PeriodPair, L'.lattice = L.lattice ∧
    0 < (L'.ω₂ / L'.ω₁).im := by
  rcases lt_or_gt_of_ne (omega2_over_omega1_has_nonzero_imaginary_part L) with h | h
  · have h' : 0 < (-L.ω₂ / L.ω₁).im := by
      rw [neg_div, Complex.neg_im]
      linarith
    refine ⟨mk_period_pair_of_upper_half_plane L.ω₁ (-L.ω₂) h', ?_, h'⟩
    exact period_pair_lattice_eq_of_sl2z L _ (-1) 0 0 1 (by norm_num) (by simp [mk_period_pair_of_upper_half_plane]) (by simp [mk_period_pair_of_upper_half_plane])
  · exact ⟨L, rfl, h⟩

lemma normalized_lattice_exists_eisenstein_series_modular_parametrization : elliptic_torsion_conjecture.weierstrass_period_bounds.U.normalized_lattice_exists_weierstrass_curve_parametrization := by
  intro h_zero_smul
  obtain ⟨L, hL, hpos⟩ := period_pair_normalized_exists h_zero_smul
  let τ : ℍ := ⟨L.ω₂ / L.ω₁, hpos⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
  have h1 := omega1_nonzero_eisenstein_series_modular_parametrization L
  have hcoe : ((g • τ : ℍ) : ℂ) = ((g 0 0 : ℂ) * L.ω₂ + g 0 1 * L.ω₁) /
      ((g 1 0 : ℂ) * L.ω₂ + g 1 1 * L.ω₁) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    show _ = _
    have e1 : (g 0 0 : ℂ) * L.ω₂ + g 0 1 * L.ω₁ = ((g 0 0 : ℂ) * (L.ω₂ / L.ω₁) + g 0 1) * L.ω₁ := by
      field_simp
    have e2 : (g 1 0 : ℂ) * L.ω₂ + g 1 1 * L.ω₁ = ((g 1 0 : ℂ) * (L.ω₂ / L.ω₁) + g 1 1) * L.ω₁ := by
      field_simp
    rw [e1, e2, mul_div_mul_right _ _ h1]
  have h_diag_im_lower_bound : 0 < (((g 0 0 : ℂ) * L.ω₂ + g 0 1 * L.ω₁) /
      ((g 1 0 : ℂ) * L.ω₂ + g 1 1 * L.ω₁)).im := by
    rw [← hcoe]
    exact (g • τ).im_pos
  refine ⟨mk_period_pair_of_upper_half_plane _ _ h_diag_im_lower_bound, ?_, ?_⟩
  · rw [← hL]
    refine period_pair_lattice_eq_of_sl2z L _ (g 0 0) (g 0 1) (g 1 0) (g 1 1) ?_ rfl rfl
    have := g.det_coe
    rw [Matrix.det_fin_two] at this
    rw [this]
    norm_num
  · show 0 < _ ∧ _ ∧ _
    change 0 < (((g 0 0 : ℂ) * L.ω₂ + g 0 1 * L.ω₁) /
      ((g 1 0 : ℂ) * L.ω₂ + g 1 1 * L.ω₁)).im ∧ |(((g 0 0 : ℂ) * L.ω₂ + g 0 1 * L.ω₁) /
      ((g 1 0 : ℂ) * L.ω₂ + g 1 1 * L.ω₁)).re| ≤ 1 / 2 ∧ 1 ≤ ‖((g 0 0 : ℂ) * L.ω₂ + g 0 1 * L.ω₁) /
      ((g 1 0 : ℂ) * L.ω₂ + g 1 1 * L.ω₁)‖
    rw [← hcoe]
    refine ⟨(g • τ).im_pos, hg.2, ?_⟩
    have hn := hg.1
    rw [Complex.normSq_eq_norm_sq] at hn
    nlinarith [norm_nonneg ((g • τ : ℍ) : ℂ)]

lemma period_pair_G_eq_of_lattice_eq_eisenstein_series_modular_parametrization (L L' : PeriodPair) (h : L.lattice = L'.lattice) (k : ℕ) : L.G k = L'.G k := by
  unfold PeriodPair.G
  rw [h]

lemma eisenstein_series_lattice_relation_eisenstein_series_modular_parametrization : elliptic_torsion_conjecture.weierstrass_period_bounds.U.eisenstein_series_lattice_relation_weierstrass_curve_parametrization := by
  intro L τ h1 h2
  exact ⟨G_k_equals_zeta_times_E_k L τ h1 h2 4 (by norm_num), G_k_equals_zeta_times_E_k L τ h1 h2 6 (by norm_num)⟩

lemma g_invariants_scaling_eisenstein_series_modular_parametrization : elliptic_torsion_conjecture.weierstrass_period_bounds.U.g_invariants_scaling_weierstrass_curve_parametrization := by
  intro L L' s _ h1 h2
  simp only [PeriodPair.g₂, PeriodPair.g₃, g_homogeneous_in_gamma L L' s h1 h2, inv_pow]
  constructor <;> ring

lemma bernoulli_six_eq_one_over_42_eisenstein_series_modular_parametrization : bernoulli' 6 = 1 / 42 := by
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd ⟨2, rfl⟩ (by norm_num)
  have c1 : Nat.choose 6 1 = 6 := by decide
  have c2 : Nat.choose 6 2 = 15 := by decide
  have abs_le_one_cases : Nat.choose 6 3 = 20 := by decide
  have main_result_step_three : Nat.choose 6 4 = 15 := by decide
  have linear_bound_coefficient : Nat.choose 6 5 = 6 := by decide
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two,
    bernoulli'_three, bernoulli'_four, h5, c1, c2, abs_le_one_cases, main_result_step_three, linear_bound_coefficient]

lemma riemann_zeta_six_eq_pi6_over_945 : riemannZeta 6 = (π : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  have hb : _root_.bernoulli 6 = 1 / 42 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num : (6 : ℕ) ≠ 1)]
    exact bernoulli_six_eq_one_over_42_eisenstein_series_modular_parametrization
  have e : (2 : ℂ) * ((3 : ℕ) : ℂ) = 6 := by norm_num
  rw [e] at h
  rw [h]
  norm_num [hb, Nat.factorial]
  ring

lemma cubic_scaling_existence (A B a b : ℂ) (hA : A ^ 3 ≠ 27 * B ^ 2) (ha : a ^ 3 ≠ 27 * b ^ 2)
    (hr : A ^ 3 * b ^ 2 = a ^ 3 * B ^ 2) :
    ∃ s : ℂ, s ≠ 0 ∧ s⁻¹ ^ 4 * A = a ∧ s⁻¹ ^ 6 * B = b := by
  have hμ : ∃ μ : ℂ, μ ≠ 0 ∧ μ ^ 2 * A = a ∧ μ ^ 3 * B = b := by
    by_cases ha0 : a = 0
    · subst ha0
      have corollary_Q : b ≠ 0 := fun h => ha (by rw [h]; ring)
      have h_poly_coeff_nonneg : A = 0 := by
        have : A ^ 3 * b ^ 2 = 0 := by rw [hr]; ring
        rcases mul_eq_zero.mp this with h | h
        · exact pow_eq_zero_iff (by norm_num) |>.mp h
        · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) corollary_Q
      subst h_poly_coeff_nonneg
      have hB0 : B ≠ 0 := fun h => hA (by rw [h]; ring)
      obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (b / B) (by norm_num : 0 < 3)
      refine ⟨μ, ?_, by ring, ?_⟩
      · rintro rfl
        simp [eq_comm, corollary_Q, hB0] at hμ
      · rw [hμ]
        field_simp
    by_cases corollary_Q : b = 0
    · subst corollary_Q
      have hB0 : B = 0 := by
        have : a ^ 3 * B ^ 2 = 0 := by rw [← hr]; ring
        rcases mul_eq_zero.mp this with h | h
        · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) ha0
        · exact pow_eq_zero_iff (by norm_num) |>.mp h
      subst hB0
      have h_poly_coeff_nonneg : A ≠ 0 := fun h => hA (by rw [h]; ring)
      obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (a / A) (by norm_num : 0 < 2)
      refine ⟨μ, ?_, ?_, by ring⟩
      · rintro rfl
        simp [eq_comm, ha0, h_poly_coeff_nonneg] at hμ
      · rw [hμ]
        field_simp
    have h_poly_coeff_nonneg : A ≠ 0 := by
      rintro rfl
      have : a ^ 3 * B ^ 2 = 0 := by rw [← hr]; ring
      rcases mul_eq_zero.mp this with h | h
      · exact ha0 (pow_eq_zero_iff (by norm_num) |>.mp h)
      · exact hA (by rw [pow_eq_zero_iff (by norm_num) |>.mp h]; ring)
    have hB0 : B ≠ 0 := by
      rintro rfl
      have : A ^ 3 * b ^ 2 = 0 := by rw [hr]; ring
      rcases mul_eq_zero.mp this with h | h
      · exact h_poly_coeff_nonneg (pow_eq_zero_iff (by norm_num) |>.mp h)
      · exact corollary_Q (pow_eq_zero_iff (by norm_num) |>.mp h)
    have h_sq_eq : B * a ≠ 0 := mul_ne_zero hB0 ha0
    refine ⟨b * A / (B * a), div_ne_zero (mul_ne_zero corollary_Q h_poly_coeff_nonneg) h_sq_eq, ?_, ?_⟩
    · rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 h_sq_eq)]
      linear_combination hr
    · rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 3 h_sq_eq)]
      linear_combination b * B * hr
  obtain ⟨μ, hμ0, h2, h3⟩ := hμ
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq μ (by norm_num : 0 < 2)
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [eq_comm, hμ0] at hx
  refine ⟨x⁻¹, inv_ne_zero hx0, ?_, ?_⟩
  · rw [inv_inv, show x ^ 4 = (x ^ 2) ^ 2 by ring, hx, h2]
  · rw [inv_inv, show x ^ 6 = (x ^ 2) ^ 3 by ring, hx, h3]

lemma inverse_problem_nonzero_discriminant_eisenstein_series_modular_parametrization : elliptic_torsion_conjecture.weierstrass_period_bounds.U.beta_representation_prop := by
  intro g2 eta2_over_eta3_cubed hdisc
  have hd : g2 ^ 3 - 27 * eta2_over_eta3_cubed ^ 2 ≠ 0 := sub_ne_zero.mpr hdisc
  set c : ℂ := 1728 * g2 ^ 3 / (g2 ^ 3 - 27 * eta2_over_eta3_cubed ^ 2) with h_c_def_4
  have hc : c * (g2 ^ 3 - 27 * eta2_over_eta3_cubed ^ 2) = 1728 * g2 ^ 3 := by
    rw [h_c_def_4]
    field_simp
  obtain ⟨τ, hτ⟩ := e4_cubed_is_discriminant_multiple_eisenstein_series_modular_parametrization c
  have reduction_coordinate_height_dichotomy : E₆ τ ^ 2 = E₄ τ ^ 3 - 1728 * ModularForm.discriminant τ := by
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  have hΔ := discriminant_ne_zero τ
  set α : ℂ := 60 * (2 * riemannZeta 4) with h_alpha_def
  set β : ℂ := 140 * (2 * riemannZeta 6) with h_degree_bound_31
  have hα : α ^ 3 = 27 * β ^ 2 := by
    rw [h_alpha_def, h_degree_bound_31, riemannZeta_four, riemann_zeta_six_eq_pi6_over_945]
    ring
  have hβ : β ≠ 0 := by
    rw [h_degree_bound_31, riemann_zeta_six_eq_pi6_over_945]
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (div_ne_zero (pow_ne_zero 6 hπ)
      (by norm_num)))
  have hτ1 : 0 < ((τ : ℂ) / 1).im := by
    rw [div_one]
    exact τ.im_pos
  let h_zero_smul : PeriodPair := mk_period_pair_of_upper_half_plane 1 τ hτ1
  have hG := eisenstein_series_lattice_relation_eisenstein_series_modular_parametrization h_zero_smul τ rfl rfl
  have hA : h_zero_smul.g₂ = α * E₄ τ := by
    rw [PeriodPair.g₂, hG.1, h_alpha_def]
    ring
  have hB : h_zero_smul.g₃ = β * E₆ τ := by
    rw [PeriodPair.g₃, hG.2, h_degree_bound_31]
    ring
  have hAB : (α * E₄ τ) ^ 3 ≠ 27 * (β * E₆ τ) ^ 2 := by
    intro h
    apply mul_ne_zero (mul_ne_zero (by norm_num : (27 * 1728 : ℂ) ≠ 0) (pow_ne_zero 2 hβ)) hΔ
    linear_combination h - E₄ τ ^ 3 * hα + 27 * β ^ 2 * reduction_coordinate_height_dichotomy
  have hrel : (α * E₄ τ) ^ 3 * eta2_over_eta3_cubed ^ 2 = g2 ^ 3 * (β * E₆ τ) ^ 2 := by
    linear_combination eta2_over_eta3_cubed ^ 2 * E₄ τ ^ 3 * hα - β ^ 2 * (g2 ^ 3 - 27 * eta2_over_eta3_cubed ^ 2) * hτ -
      β ^ 2 * ModularForm.discriminant τ * hc - g2 ^ 3 * β ^ 2 * reduction_coordinate_height_dichotomy
  obtain ⟨s, hs, pfaffian_as_determinant_of_submatrix, h_unit_valuation⟩ := cubic_scaling_existence _ _ g2 eta2_over_eta3_cubed hAB hdisc hrel
  have h_tendsto_12 : 0 < ((s * τ) / (s * 1)).im := by
    rw [mul_div_mul_left _ _ hs, div_one]
    exact τ.im_pos
  let L1 : PeriodPair := mk_period_pair_of_upper_half_plane (s * 1) (s * τ) h_tendsto_12
  have eval2_homogeneous_scaling_compatible_embedding_lifting := g_invariants_scaling_eisenstein_series_modular_parametrization h_zero_smul L1 s hs rfl rfl
  obtain ⟨L, hL, h_main_bound_2⟩ := normalized_lattice_exists_eisenstein_series_modular_parametrization L1
  refine ⟨L, ?_, ?_, h_main_bound_2⟩
  · rw [PeriodPair.g₂, period_pair_G_eq_of_lattice_eq_eisenstein_series_modular_parametrization L L1 hL, ← PeriodPair.g₂, eval2_homogeneous_scaling_compatible_embedding_lifting.1, hA, pfaffian_as_determinant_of_submatrix]
  · rw [PeriodPair.g₃, period_pair_G_eq_of_lattice_eq_eisenstein_series_modular_parametrization L L1 hL, ← PeriodPair.g₃, eval2_homogeneous_scaling_compatible_embedding_lifting.2, hB, h_unit_valuation]

lemma cubic_polynomial_factorization_eisenstein_series_modular_parametrization (l r P Q : ℂ) (hr : 3 * r = -(1 + l)) (hP : P = 3 * r ^ 2 - l)
    (hQ : Q = l * r - 2 * r ^ 3) :
    (X + C r) ^ 3 - C P * (X + C r) - C Q = X * (X - 1) * (X - C l) := by
  subst hP hQ
  have h3 : (3 : ℂ[X]) * C r = -(1 + C l) := by
    have := congrArg (C : ℂ → ℂ[X]) hr
    simp only [map_mul, map_neg, map_add, map_one] at this
    have g_inverse_lipschitz : (C 3 : ℂ[X]) = 3 := map_ofNat C 3
    rw [g_inverse_lipschitz] at this
    exact this
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  linear_combination X ^ 2 * h3

lemma modular_parametrization_lemma : elliptic_torsion_conjecture.weierstrass_period_bounds.U.modular_parametrization_property := by
  intro l h_last_bound_4 l_ne_one
  set r : ℂ := a_le_t_minus_invR_times_J_t_eq_one l / 3 with h_def_3
  have hr : 3 * r = -(1 + l) := by
    rw [h_def_3, a_le_t_minus_invR_times_J_t_eq_one]
    ring
  set P : ℂ := 3 * r ^ 2 - l with hP
  set Q : ℂ := l * r - 2 * r ^ 3 with hQ
  have hdisc : (4 * P) ^ 3 - 27 * (4 * Q) ^ 2 = 16 * l ^ 2 * (l - 1) ^ 2 := by
    have hr' : r = -(1 + l) / 3 := by linear_combination hr / 3
    rw [hP, hQ, hr']
    ring
  have kernel_nonzero : (4 * P) ^ 3 ≠ 27 * (4 * Q) ^ 2 := by
    intro h
    have : 16 * l ^ 2 * (l - 1) ^ 2 = 0 := by rw [← hdisc, h]; ring
    have h_l_ne_one : l - 1 ≠ 0 := sub_ne_zero.mpr l_ne_one
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h_last_bound_4)) (pow_ne_zero 2 h_l_ne_one) this
  obtain ⟨L, h2, h3, h_main_bound_2⟩ := inverse_problem_nonzero_discriminant_eisenstein_series_modular_parametrization (4 * P) (4 * Q) kernel_nonzero
  refine ⟨L, h_main_bound_2, ?_⟩
  rw [elliptic_torsion_conjecture.weierstrass_period_bounds.trace_nilpotency_bound, h2, h3, f]
  have e1 : 4 * P / 4 = P := by ring
  have e2 : 4 * Q / 4 = Q := by ring
  rw [e1, e2]
  exact cubic_polynomial_factorization_eisenstein_series_modular_parametrization l r P Q hr hP hQ

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization

theorem e4_cubed_discriminant_multiple_theorem : elliptic_torsion_conjecture.weierstrass_period_bounds.U.e4_cubed_is_discriminant_multiple_weierstrass_curve_parametrization := e4_cubed_is_discriminant_multiple_eisenstein_series_modular_parametrization

theorem eisenstein_series_lattice_relation_theorem : elliptic_torsion_conjecture.weierstrass_period_bounds.U.eisenstein_series_lattice_relation_weierstrass_curve_parametrization := eisenstein_series_lattice_relation_eisenstein_series_modular_parametrization

theorem g_invariants_scaling_theorem : elliptic_torsion_conjecture.weierstrass_period_bounds.U.g_invariants_scaling_weierstrass_curve_parametrization := g_invariants_scaling_eisenstein_series_modular_parametrization

theorem normalized_lattice_existence_theorem : elliptic_torsion_conjecture.weierstrass_period_bounds.U.normalized_lattice_exists_weierstrass_curve_parametrization := normalized_lattice_exists_eisenstein_series_modular_parametrization

theorem subfield_containment_holds : elliptic_torsion_conjecture.weierstrass_period_bounds.U.beta_representation_prop := inverse_problem_nonzero_discriminant_eisenstein_series_modular_parametrization

theorem u_modular_parametrization_property_theorem : elliptic_torsion_conjecture.weierstrass_period_bounds.U.modular_parametrization_property := modular_parametrization_lemma

end elliptic_torsion_conjecture.weierstrass_period_bounds
