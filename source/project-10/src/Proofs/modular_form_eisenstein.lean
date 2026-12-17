module
public import Proofs.newform_cusp_height_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold

private abbrev gamma1_adjoin_neg_one (M : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  ((Gamma1 M : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).adjoinNegOne

private noncomputable def e4_pow_a_e6_pow_b (a b d : ℕ) (hab : 4 * a + 6 * b = d) :
    ModularForm 𝒮ℒ (d : ℤ) :=
  ModularForm.mcast (by rw [← hab]; push_cast; ring)
    ((ModularForm.E₄.pow a).mul (ModularForm.E₆.pow b))

private theorem e4_e6_product_coeq (a b d : ℕ) (hab : 4 * a + 6 * b = d) :
    ⇑(e4_pow_a_e6_pow_b a b d hab) = ⇑ModularForm.E₄ ^ a * ⇑ModularForm.E₆ ^ b := by
  simp [e4_pow_a_e6_pow_b]

private theorem e4_e6_constant_coeff_one (a b d : ℕ) (hab : 4 * a + 6 * b = d) :
    (qExpansion 1 (e4_pow_a_e6_pow_b a b d hab)).coeff 0 = 1 := by
  have h4 := EisensteinSeries.E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩
  have reduction_coordinate_height_dichotomy := EisensteinSeries.E_qExpansion_coeff_zero (by norm_num : 3 ≤ 6) ⟨3, rfl⟩
  simp only [PowerSeries.coeff_zero_eq_constantCoeff] at h4 reduction_coordinate_height_dichotomy ⊢
  rw [e4_pow_a_e6_pow_b, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, map_mul, map_pow, map_pow]
  simp [h4, reduction_coordinate_height_dichotomy]

private theorem monomial_weighted_homogeneous_valuation_height_bounds_5 (c : ℂ) (a b d : ℕ) (hab : 4 * a + 6 * b = d) :
    (MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b :
      MvPolynomial (Fin 3) ℂ).IsWeightedHomogeneous ![4, 6, 4] d := by
  have h := ((MvPolynomial.isWeightedHomogeneous_C (![4, 6, 4] : Fin 3 → ℕ) c).mul
    ((MvPolynomial.isWeightedHomogeneous_X ℂ (![4, 6, 4] : Fin 3 → ℕ) 0).pow a)).mul
    ((MvPolynomial.isWeightedHomogeneous_X ℂ (![4, 6, 4] : Fin 3 → ℕ) 1).pow b)
  convert h using 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  omega

private theorem modular_form_polynomial_representation_valuation_height_bounds_5 (d : ℕ) (f : ModularForm 𝒮ℒ (d : ℤ)) :
    ∃ P : MvPolynomial (Fin 3) ℂ, P.IsWeightedHomogeneous ![4, 6, 4] d ∧
      ∀ (τ : ℍ) (w : ℂ), MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, w] P = f τ := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  have house_zero_eq_zero_house_function_and_theta_polynomials : ⇑f = 0 → ∃ P : MvPolynomial (Fin 3) ℂ, P.IsWeightedHomogeneous ![4, 6, 4] d ∧
      ∀ (τ : ℍ) (w : ℂ), MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, w] P = f τ :=
    fun h ↦ ⟨0, MvPolynomial.isWeightedHomogeneous_zero _ _ _, fun τ w ↦ by simp [h]⟩
  rcases Nat.even_or_odd d with homogeneous_form_eval_diophantine_approximation_main_2 | hodd
  swap
  · apply house_zero_eq_zero_house_function_and_theta_polynomials
    rw [ModularForm.levelOne_odd_weight_eq_zero ((Int.odd_coe_nat d).mpr hodd) f]
    rfl
  rcases (show d = 0 ∨ d = 2 ∨ 4 ≤ d by rcases homogeneous_form_eval_diophantine_approximation_main_2 with ⟨m, rfl⟩; omega) with rfl | rfl | hd
  · obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const
      (ModularForm.mcast (by simp) f : ModularForm 𝒮ℒ 0)
    refine ⟨MvPolynomial.C c, MvPolynomial.isWeightedHomogeneous_C _ _, fun τ w ↦ ?_⟩
    have := congr_fun hc τ
    simp only [ModularForm.coe_mcast, Function.const_apply] at this
    simp [this]
  · apply house_zero_eq_zero_house_function_and_theta_polynomials
    have h0 := rank_zero_iff_forall_zero.mp ModularForm.levelOne_weight_two_rank_zero
      (ModularForm.mcast (by simp) f : ModularForm 𝒮ℒ 2)
    have := congrArg DFunLike.coe h0
    simpa using this
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, 4 * a + 6 * b = d := by
    obtain ⟨m, rfl⟩ := homogeneous_form_eval_diophantine_approximation_main_2
    rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨j, 0, by ring⟩
    · exact ⟨j - 1, 1, by omega⟩
  have hcusp := (ModularForm.isCuspForm_iff_coeffZero_eq_zero
    (f - (qExpansion 1 f).coeff 0 • e4_pow_a_e6_pow_b a b d hab)).mp
      (ModularForm.sub_smul_isCuspForm f _ (e4_e6_constant_coeff_one a b d hab))
  obtain ⟨h, v_le_bound_expr⟩ : ∃ h : ModularForm 𝒮ℒ ((d : ℤ) - 12), ∀ τ : ℍ,
      ModularForm.discriminant τ * h τ =
        f τ - (qExpansion 1 f).coeff 0 * e4_pow_a_e6_pow_b a b d hab τ :=
    ⟨CuspForm.discriminantEquiv (ModularForm.toCuspForm _ hcusp), fun τ ↦ by
      rw [ModularForm.discriminant_mul_discriminantEquiv_apply]
      simp⟩
  obtain ⟨R, hR, mul_inv_cancel_3⟩ : ∃ R : MvPolynomial (Fin 3) ℂ, R.IsWeightedHomogeneous ![4, 6, 4] d ∧
      ∀ (τ : ℍ) (w : ℂ), MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, w] R =
        ModularForm.discriminant τ * h τ := by
    rcases lt_or_ge d 12 with h_f1_ne_f2 | h_f1_ne_f2
    · refine ⟨0, MvPolynomial.isWeightedHomogeneous_zero _ _ _, fun τ w ↦ ?_⟩
      have := ModularFormClass.levelOne_neg_weight_eq_zero (by omega : (d : ℤ) - 12 < 0) h
      simp [congr_fun this τ]
    · obtain ⟨Q, hQ, h_q_exists_3⟩ := ih (d - 12) (by omega)
        (ModularForm.mcast (by push_cast [Nat.cast_sub h_f1_ne_f2]; ring) h)
      refine ⟨MvPolynomial.C (1 / 1728 : ℂ) * (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1 ^ 2) * Q,
        ?_, fun τ w ↦ ?_⟩
      · have h12 : (MvPolynomial.C (1 / 1728 : ℂ) * (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1 ^ 2) :
            MvPolynomial (Fin 3) ℂ).IsWeightedHomogeneous ![4, 6, 4] 12 := by
          have e1 := monomial_weighted_homogeneous_valuation_height_bounds_5 (1 / 1728 : ℂ) 3 0 12 rfl
          have e2 := monomial_weighted_homogeneous_valuation_height_bounds_5 (1 / 1728 : ℂ) 0 2 12 rfl
          convert e1.sub e2 using 1
          simp only [pow_zero, mul_one]
          ring
        convert h12.mul hQ using 1
        omega
      · have := h_q_exists_3 τ w
        simp only [ModularForm.mcast_apply] at this
        simp only [map_mul, MvPolynomial.eval_C, map_sub, map_pow, MvPolynomial.eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, this,
          ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ]
        ring
  refine ⟨MvPolynomial.C ((qExpansion 1 f).coeff 0) * MvPolynomial.X 0 ^ a *
    MvPolynomial.X 1 ^ b + R,
    (monomial_weighted_homogeneous_valuation_height_bounds_5 _ a b d hab).add hR, fun τ w ↦ ?_⟩
  have hm := congr_fun (e4_e6_product_coeq a b d hab) τ
  simp only [Pi.mul_apply, Pi.pow_apply] at hm
  simp only [map_add, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_inv_cancel_3, v_le_bound_expr, hm]
  ring

private def sl2z_row_vector_action_equiv (γ : SL(2, ℤ)) : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun v := Matrix.vecMul v (γ : Matrix (Fin 2) (Fin 2) ℤ)
  invFun v := Matrix.vecMul v ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
  left_inv v := by
    simp only [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one]
  right_inv v := by
    simp only [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one]

private theorem eis_summand_local_uniform_convergence (s : Set (Fin 2 → ℤ)) :
    TendstoLocallyUniformly (fun (t : Finset s) ↦ (∑ x ∈ t, EisensteinSeries.eisSummand 4 x ·))
      (fun z ↦ ∑' v : s, EisensteinSeries.eisSummand 4 v z) Filter.atTop := by
  have hk' : (2 : ℝ) < ((4 : ℤ) : ℝ) := by norm_num
  have primrec_rel_case_split : Summable fun x : s ↦ ‖x.val‖ ^ (-(4 : ℤ)) :=
    mod_cast (EisensteinSeries.summable_one_div_norm_rpow hk').subtype s
  simp only [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨A, B, hB, h_vertical_strip⟩ := subset_verticalStrip_of_isCompact hK
  refine (tendstoUniformlyOn_tsum
    (hu := primrec_rel_case_split.mul_left <| EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(4 : ℤ) : ℝ))
    (fun p z hz ↦ ?_)).mono h_vertical_strip
  simpa only [EisensteinSeries.eisSummand, one_div, ← zpow_neg, norm_zpow, ← Real.rpow_intCast,
    Int.cast_neg] using
    EisensteinSeries.summand_bound_of_mem_verticalStrip (by positivity) p.1 hB hz

private theorem eis_summand_series_mdifferentiable (s : Set (Fin 2 → ℤ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ ↦ ∑' v : s, EisensteinSeries.eisSummand 4 v z) := by
  intro τ
  suffices DifferentiableAt ℂ (↑ₕ(fun z : ℍ ↦ ∑' v : s, EisensteinSeries.eisSummand 4 v z)) τ.1 by
    convert!
      MDifferentiableAt.comp τ (DifferentiableAt.mdifferentiableAt this) τ.mdifferentiable_coe
    simp [Function.comp_apply, ofComplex_apply]
  refine DifferentiableOn.differentiableAt ?_ (isOpen_upperHalfPlaneSet.mem_nhds τ.2)
  have h := (eis_summand_local_uniform_convergence s)
  have h' : TendstoLocallyUniformlyOn (fun (t : Finset s) ↦
      ↑ₕ(fun (z : ℍ) ↦ ∑ x ∈ t, EisensteinSeries.eisSummand 4 x z))
      (↑ₕ(fun z : ℍ ↦ ∑' v : s, EisensteinSeries.eisSummand 4 v z))
      Filter.atTop {z : ℂ | 0 < z.im} := by
    rw [← upperHalfPlaneSet, ← range_coe, ← Set.image_univ]
    apply TendstoLocallyUniformlyOn.comp (s := ⊤) _ _ _
      (OpenPartialHomeomorph.continuousOn_symm _)
    · simp only [Set.top_eq_univ, tendstoLocallyUniformlyOn_univ]
      exact h
    · simp only [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, Set.top_eq_univ,
        Set.mapsTo_range_iff, Set.mem_univ, forall_const]
  exact h'.differentiableOn (Filter.Eventually.of_forall fun t ↦ DifferentiableOn.fun_sum
    fun _ _ ↦ EisensteinSeries.eisSummand_extension_differentiableOn _ _) isOpen_upperHalfPlaneSet

private theorem eisenstein_series_mdifferentiable (M : ℕ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (weight4_eisenstein_series M) :=
  eis_summand_series_mdifferentiable {v | v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}

private theorem eisenstein_series_slash_norm_bound (M : ℕ) (γ : SL(2, ℤ)) (z : ℍ) :
    ‖(weight4_eisenstein_series M ∣[(4 : ℤ)] γ) z‖ ≤
      ∑' x : Fin 2 → ℤ, ‖EisensteinSeries.eisSummand 4 x z‖ := by
  set s : Set (Fin 2 → ℤ) := {v | v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}
  have hsum : Summable fun x : Fin 2 → ℤ ↦ ‖EisensteinSeries.eisSummand 4 x z‖ :=
    EisensteinSeries.summable_norm_eisSummand (by norm_num) z
  have hsum' : Summable fun v : Fin 2 → ℤ ↦ ‖EisensteinSeries.eisSummand 4 (sl2z_row_vector_action_equiv γ v) z‖ :=
    (sl2z_row_vector_action_equiv γ).summable_iff.mpr hsum
  have heq : (weight4_eisenstein_series M ∣[(4 : ℤ)] γ) z =
      ∑' v : s, EisensteinSeries.eisSummand 4 (sl2z_row_vector_action_equiv γ v) z := by
    rw [ModularForm.SL_slash_apply]
    change (∑' v : s, EisensteinSeries.eisSummand 4 v (γ • z)) * _ = _
    simp_rw [EisensteinSeries.eisSummand_SL2_apply, tsum_mul_left]
    rw [mul_comm, ← mul_assoc, ← zpow_add₀ (denom_ne_zero γ z), neg_add_cancel, zpow_zero,
      one_mul]
    rfl
  rw [heq]
  refine (norm_tsum_le_tsum_norm (hsum'.subtype s)).trans ?_
  refine (Summable.tsum_subtype_le (fun v ↦ ‖EisensteinSeries.eisSummand 4 (sl2z_row_vector_action_equiv γ v) z‖)
    s (fun _ ↦ norm_nonneg _) hsum').trans (le_of_eq ?_)
  exact (sl2z_row_vector_action_equiv γ).tsum_eq (fun x ↦ ‖EisensteinSeries.eisSummand 4 x z‖)

private theorem eis_summand_norm_T_invariant (n : ℤ) (z : ℍ) :
    ∑' x : Fin 2 → ℤ, ‖EisensteinSeries.eisSummand 4 x (ModularGroup.T ^ n • z)‖ =
      ∑' x : Fin 2 → ℤ, ‖EisensteinSeries.eisSummand 4 x z‖ := by
  have hx : ∀ x : Fin 2 → ℤ, EisensteinSeries.eisSummand 4 x (ModularGroup.T ^ n • z) =
      EisensteinSeries.eisSummand 4 (sl2z_row_vector_action_equiv (ModularGroup.T ^ n) x) z := by
    intro x
    simp only [EisensteinSeries.eisSummand, ModularGroup.coe_T_zpow_smul_eq, sl2z_row_vector_action_equiv,
      Equiv.coe_fn_mk, ModularGroup.coe_T_zpow]
    congr 1
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  simp_rw [hx]
  exact (sl2z_row_vector_action_equiv (ModularGroup.T ^ n)).tsum_eq (fun x ↦ ‖EisensteinSeries.eisSummand 4 x z‖)

private theorem eisenstein_series_slash_bounded_at_cusp (M : ℕ) (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty (weight4_eisenstein_series M ∣[(4 : ℤ)] γ) := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  refine ⟨∑' x : Fin 2 → ℤ,
    EisensteinSeries.r ⟨⟨1, 2⟩, Nat.ofNat_pos⟩ ^ (-(4 : ℤ)) * ‖x‖ ^ (-(4 : ℤ)), 2, ?_⟩
  intro z hz
  obtain ⟨n, hn⟩ := ModularGroup_T_zpow_mem_verticalStrip z (N := 1) one_pos
  refine (eisenstein_series_slash_norm_bound M γ z).trans ?_
  rw [← eis_summand_norm_T_invariant (1 * n) z]
  have hk' : (2 : ℝ) < ((4 : ℤ) : ℝ) := by norm_num
  apply (EisensteinSeries.summable_norm_eisSummand (by norm_num) _).tsum_le_tsum _
  · exact_mod_cast (EisensteinSeries.summable_one_div_norm_rpow hk').mul_left <|
      EisensteinSeries.r ⟨⟨1, 2⟩, Nat.ofNat_pos⟩ ^ (-(4 : ℤ))
  · intro x
    simp_rw [EisensteinSeries.eisSummand, norm_zpow]
    have h := EisensteinSeries.summand_bound_of_mem_verticalStrip (k := 4) (by norm_num) x
      two_pos (verticalStrip_anti_right (1 : ℕ) hz hn)
    rw [show (-(4 : ℝ)) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, Real.rpow_intCast,
      Real.rpow_intCast] at h
    convert h using 3
    simp

private theorem slash_action_neg_g_eq_g (f : ℍ → ℂ) (g : GL (Fin 2) ℝ) :
    f ∣[(4 : ℤ)] (-g) = f ∣[(4 : ℤ)] g := by
  ext τ
  simp [ModularForm.slash_def, UpperHalfPlane.denom_neg, Matrix.det_neg]
  left
  ring

private theorem gl2_decomposition_gamma1 {M : ℕ} {g : GL (Fin 2) ℝ} (hg : g ∈ gamma1_adjoin_neg_one M) :
    ∃ γ ∈ Gamma1 M, g = Matrix.SpecialLinearGroup.mapGL ℝ γ ∨
      g = -Matrix.SpecialLinearGroup.mapGL ℝ γ := by
  rcases Subgroup.mem_adjoinNegOne_iff.mp hg with ⟨γ, hγ, h⟩ | ⟨γ, hγ, h⟩
  · exact ⟨γ, hγ, Or.inl h.symm⟩
  · exact ⟨γ, hγ, Or.inr (by rw [h, neg_neg])⟩

private noncomputable def eisenstein_as_modular_form (M : ℕ) (hM : 5 ≤ M) (hS : eisenstein_series_bounds) :
    ModularForm (gamma1_adjoin_neg_one M) 4 where
  toFun := weight4_eisenstein_series M
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ, rfl | rfl⟩ := gl2_decomposition_gamma1 hg
    · have h := (hS M hM γ).mpr (Or.inl hγ)
      rw [ModularForm.SL_slash] at h
      exact h
    · have h := (hS M hM γ).mpr (Or.inl hγ)
      rw [ModularForm.SL_slash] at h
      rw [slash_action_neg_g_eq_g]
      exact h
  holo' := eisenstein_series_mdifferentiable M
  bdd_at_cusps' {c} hc := by
    have : NeZero M := ⟨by omega⟩
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    exact fun γ _ ↦ eisenstein_series_slash_bounded_at_cusp M γ

private noncomputable def restrict_modular_form_to_larger_group (M : ℕ) (hM : 5 ≤ M) (g : ModularForm (Gamma1 M) 4) :
    ModularForm (gamma1_adjoin_neg_one M) 4 where
  toFun := g
  slash_action_eq' h hh := by
    obtain ⟨γ, hγ, rfl | rfl⟩ := gl2_decomposition_gamma1 hh
    · exact g.slash_action_eq' _ ⟨γ, hγ, rfl⟩
    · rw [slash_action_neg_g_eq_g]
      exact g.slash_action_eq' _ ⟨γ, hγ, rfl⟩
  holo' := g.holo'
  bdd_at_cusps' {c} hc := by
    have : NeZero M := ⟨by omega⟩
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z,
      ← Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z ((Gamma1 M : Subgroup SL(2, ℤ)) :
        Subgroup (GL (Fin 2) ℝ))] at hc
    exact g.bdd_at_cusps' hc

open Polynomial in
private theorem coeff_one_of_product_linear {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℂ) :
    (∏ i ∈ s, (C (a i) + C (b i) * X)).coeff 1 = ∑ i ∈ s, b i * ∏ j ∈ s.erase i, a j := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; rw [Polynomial.coeff_one]; simp
  | insert i s hi ih =>
    have h0 : (∏ i ∈ s, (C (a i) + C (b i) * X)).coeff 0 = ∏ j ∈ s, a j := by
      rw [coeff_zero_eq_eval_zero]; simp [eval_prod]
    have hs : ∑ x ∈ s, b x * ∏ j ∈ (insert i s).erase x, a j =
        a i * ∑ x ∈ s, b x * ∏ j ∈ s.erase x, a j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxi : i ≠ x := fun h => hi (h ▸ hx)
      rw [Finset.erase_insert_of_ne hxi,
        Finset.prod_insert fun h => hi (Finset.mem_of_mem_erase h)]
      ring
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.erase_insert hi, hs, ← ih, ← h0,
      add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul]
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_X_mul]
    ring

private theorem coeff_membership_in_submodule (V : Submodule ℂ (ℍ → ℂ)) (N : ℕ)
    (Φ : ℍ → Polynomial ℂ) (total_coeff_degree : ∀ τ, (Φ τ).natDegree ≤ N)
    (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ t : ℂ, (fun τ => (Φ τ).eval t) ∈ V) (m : ℕ) : (fun τ => (Φ τ).coeff m) ∈ V := by
  classical
  have hinj : Set.InjOn (fun i : ℕ => (i : ℂ)) (Finset.range (N + 1) : Set ℕ) :=
    fun i _ j _ h => by simpa using h
  have key : (fun τ => (Φ τ).coeff m) = ∑ i ∈ Finset.range (N + 1),
      ((Lagrange.basis (Finset.range (N + 1)) (fun i : ℕ => (i : ℂ)) i).coeff m) •
        (fun τ => (Φ τ).eval (i : ℂ)) := by
    funext τ
    have hlt : (Φ τ).degree < (Finset.range (N + 1)).card := by
      rw [Finset.card_range]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree
        (by exact_mod_cast Nat.lt_succ_of_le (total_coeff_degree τ))
    conv_lhs => rw [Lagrange.eq_interpolate hinj hlt]
    rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
    simp [Finset.sum_apply, mul_comm]
  rw [key]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (homogeneous_form_eval_diophantine_approximation_main_2 _)

open Polynomial in
private theorem lagrange_interp_natDegree_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ℂ)
    (G h : ι → ℂ) :
    (∑ q, C (h q) * ∏ q' ∈ Finset.univ.erase q, (C a * X - C (G q'))).natDegree ≤
      Fintype.card ι - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun q _ => ?_
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun q' _ => (natDegree_sub_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))).trans ?_
  simp [Finset.card_erase_of_mem]

open Polynomial in
private theorem lagrange_interp_evaluation_identity {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) (a x : ℂ)
    (G h : ι → ℂ) (hx : G i₀ = x) :
    ∑ m ∈ Finset.range (Fintype.card ι + 1),
      (∑ q, C (h q) * ∏ q' ∈ Finset.univ.erase q, (C a * X - C (G q'))).coeff m * x ^ m *
        a ^ (Fintype.card ι - m) =
      a ^ Fintype.card ι * (h i₀ * ∏ q' ∈ Finset.univ.erase i₀, (x - G q')) := by
  set P := ∑ q, C (h q) * ∏ q' ∈ Finset.univ.erase q, (C a * X - C (G q')) with hP
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have total_coeff_degree := lagrange_interp_natDegree_bound a G h
  rw [← hP] at total_coeff_degree
  by_cases ha : a = 0
  · rw [ha, zero_pow hcard.ne', zero_mul]
    refine Finset.sum_eq_zero fun m hm => ?_
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) with hlt | rfl
    · rw [zero_pow (by omega), mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, zero_mul]
  · have homogeneous_form_eval_diophantine_approximation_main_2 : P.eval (x / a) = h i₀ * ∏ q' ∈ Finset.univ.erase i₀, (x - G q') := by
      rw [hP, eval_finsetSum, Finset.sum_eq_single i₀]
      · simp [eval_prod, mul_div_cancel₀ _ ha]
      · intro q _ hq
        simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
        rw [Finset.prod_eq_zero (i := i₀) (Finset.mem_erase.mpr ⟨Ne.symm hq, Finset.mem_univ _⟩)
          (by rw [hx, mul_div_cancel₀ _ ha, sub_self]), mul_zero]
      · simp
    rw [← homogeneous_form_eval_diophantine_approximation_main_2, eval_eq_sum_range' (n := Fintype.card ι + 1) (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ Fintype.card ι := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← pow_sub_mul_pow a hm', div_pow]
    field_simp

private theorem weighted_homogeneous_sum_degree (n : ℕ) (P : ℕ → MvPolynomial (Fin 3) ℂ)
    (hP : ∀ m, (P m).IsWeightedHomogeneous ![4, 6, 4] (4 * n)) :
    (∑ m ∈ Finset.range (n + 1), P m * MvPolynomial.X 2 ^ m *
      MvPolynomial.X 0 ^ (n - m)).IsWeightedHomogeneous ![4, 6, 4] (8 * n) := by
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun m hm => ?_
  have hm' : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have := ((hP m).mul ((MvPolynomial.isWeightedHomogeneous_X ℂ ![4, 6, 4] 2).pow m)).mul
    ((MvPolynomial.isWeightedHomogeneous_X ℂ ![4, 6, 4] 0).pow (n - m))
  convert this using 1
  simp
  omega

private noncomputable def E4_as_modular_form (M : ℕ) (hM : 5 ≤ M) : ModularForm (gamma1_adjoin_neg_one M) 4 where
  toFun := ModularForm.E₄
  slash_action_eq' h hh := by
    obtain ⟨γ, -, rfl | rfl⟩ := gl2_decomposition_gamma1 hh
    · exact ModularForm.E₄.slash_action_eq' _ ⟨γ, rfl⟩
    · rw [slash_action_neg_g_eq_g]
      exact ModularForm.E₄.slash_action_eq' _ ⟨γ, rfl⟩
  holo' := ModularForm.E₄.holo'
  bdd_at_cusps' {c} hc := by
    have : NeZero M := ⟨by omega⟩
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    exact ModularForm.E₄.bdd_at_cusps' hc

private theorem quotient_func_representative_exists (M : ℕ) (q : 𝒮ℒ ⧸ (gamma1_adjoin_neg_one M).subgroupOf 𝒮ℒ) :
    ∃ γ : SL(2, ℤ), (∀ f : ModularForm (gamma1_adjoin_neg_one M) 4,
      SlashInvariantForm.quotientFunc f q = ⇑f ∣[(4 : ℤ)] γ) ∧
      ((γ ∈ Gamma1 M ∨ -γ ∈ Gamma1 M) → q = ((1 : 𝒮ℒ) : 𝒮ℒ ⧸ (gamma1_adjoin_neg_one M).subgroupOf 𝒮ℒ)) := by
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨δ, hδ⟩ := r.2
  refine ⟨δ⁻¹, fun f => ?_, fun hγ => ?_⟩
  · rw [ModularForm.SL_slash]
    change _ = ⇑f ∣[(4 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ δ⁻¹)
    rw [map_inv, hδ]
    rfl
  · have hmem : (r : GL (Fin 2) ℝ) ∈ gamma1_adjoin_neg_one M := by
      rw [← hδ]
      rcases hγ with hγ | hγ
      · exact Or.inl ⟨δ, by simpa using inv_mem hγ, rfl⟩
      · refine Or.inr ⟨-δ, ?_, by ext i j; simp [Matrix.SpecialLinearGroup.mapGL]⟩
        have h2 : (-δ⁻¹)⁻¹ = -δ := inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, inv_mul_cancel])
        simpa [h2] using inv_mem hγ
    refine QuotientGroup.eq.mpr ?_
    rw [Subgroup.mem_subgroupOf]
    simpa using inv_mem hmem

open Polynomial in
theorem eisenstein_stabilizer_polynomial_relation_main : implies_polynomial_relation := by
  intro hS M g hM
  classical
  have : NeZero M := ⟨by omega⟩
  let Q := 𝒮ℒ ⧸ (gamma1_adjoin_neg_one M).subgroupOf 𝒮ℒ
  let : Fintype Q := Fintype.ofFinite Q
  set n := Fintype.card Q
  set E := E4_as_modular_form M hM
  set G := eisenstein_as_modular_form M hM hS
  set h := restrict_modular_form_to_larger_group M hM g
  choose γ hγ h_gamma_bound_3 using quotient_func_representative_exists M
  set q0 : Q := ((1 : 𝒮ℒ) : Q)
  have zero_character_bounded_denominator : ∀ f : ModularForm (gamma1_adjoin_neg_one M) 4, ⇑f ∣[(4 : ℤ)] γ q0 = ⇑f := fun f => by
    rw [← hγ q0 f]
    show ⇑f ∣[(4 : ℤ)] ((1 : 𝒮ℒ) : GL (Fin 2) ℝ)⁻¹ = ⇑f
    simp
  have hE : ∀ q, ⇑ModularForm.E₄ ∣[(4 : ℤ)] γ q = ⇑ModularForm.E₄ := fun q => by
    rw [ModularForm.SL_slash]
    exact ModularForm.E₄.slash_action_eq' _ ⟨γ q, rfl⟩
  let V : Submodule ℂ (ℍ → ℂ) :=
    { carrier := {φ | ∃ f : ModularForm 𝒮ℒ ((4 * n : ℕ) : ℤ), ⇑f = φ}
      add_mem' := by
        rintro _ _ ⟨f, rfl⟩ ⟨f', rfl⟩
        exact ⟨f + f', by simp⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c _ ⟨f, rfl⟩
        exact ⟨c • f, by simp⟩ }
  have hnorm : ∀ (h' : ModularForm (gamma1_adjoin_neg_one M) 4) (t s : ℂ),
      (fun τ => ∏ q, (t * ModularForm.E₄ τ - (⇑G ∣[(4 : ℤ)] γ q) τ +
        s * (⇑h' ∣[(4 : ℤ)] γ q) τ)) ∈ V := by
    intro h' t s
    refine ⟨ModularForm.mcast (by rw [Nat.card_eq_fintype_card]; push_cast; ring)
      (ModularForm.norm 𝒮ℒ (t • E - G + s • h')), ?_⟩
    funext τ
    rw [ModularForm.coe_mcast, ModularForm.coe_norm, Finset.prod_apply]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [hγ q]
    have e1 := congrFun (hE q) τ
    rw [ModularForm.SL_slash_apply] at e1
    simp only [ModularForm.SL_slash_apply, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (⇑E : ℍ → ℂ) = ModularForm.E₄ from rfl, ← e1]
    ring
  have h_deg : ∀ (h' : ModularForm (gamma1_adjoin_neg_one M) 4) (m : ℕ),
      (fun τ => (∑ q, C ((⇑h' ∣[(4 : ℤ)] γ q) τ) * ∏ q' ∈ Finset.univ.erase q,
        (C (ModularForm.E₄ τ) * X - C ((⇑G ∣[(4 : ℤ)] γ q') τ))).coeff m) ∈ V := by
    intro h' m
    refine coeff_membership_in_submodule V n _
      (fun τ => (lagrange_interp_natDegree_bound _ _ _).trans (Nat.sub_le _ _)) (fun t => ?_) m
    have total_coeff_degree : ∀ τ : ℍ, (∏ q, (C (t * ModularForm.E₄ τ - (⇑G ∣[(4 : ℤ)] γ q) τ) +
        C ((⇑h' ∣[(4 : ℤ)] γ q) τ) * X)).natDegree ≤ n := by
      intro τ
      refine (natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_sum fun q _ => (natDegree_add_le _ _).trans
        (max_le ((natDegree_C _).le.trans zero_le_one)
          ((natDegree_C_mul_le _ _).trans natDegree_X_le))).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      exact le_rfl
    have h1 := coeff_membership_in_submodule V n _ total_coeff_degree (fun s => by
      convert hnorm h' t s using 1
      funext τ
      rw [eval_prod]
      refine Finset.prod_congr rfl fun q _ => ?_
      simp only [eval_add, eval_C, eval_mul, eval_X]
      ring) 1
    convert h1 using 1
    funext τ
    rw [coeff_one_of_product_linear, eval_finsetSum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    congr 1
    refine Finset.prod_congr rfl fun q' _ => ?_
    ring
  have coefficients_realizable_as_mvpolynomials : ∀ (h' : ModularForm (gamma1_adjoin_neg_one M) 4) (m : ℕ), ∃ P : MvPolynomial (Fin 3) ℂ,
      P.IsWeightedHomogeneous ![4, 6, 4] (4 * n) ∧ ∀ τ : ℍ, ∀ w : ℂ,
        MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, w] P =
          (∑ q, C ((⇑h' ∣[(4 : ℤ)] γ q) τ) * ∏ q' ∈ Finset.univ.erase q,
            (C (ModularForm.E₄ τ) * X - C ((⇑G ∣[(4 : ℤ)] γ q') τ))).coeff m := by
    intro h' m
    obtain ⟨f, hf⟩ := h_deg h' m
    obtain ⟨P, hP, hP'⟩ := modular_form_polynomial_representation_valuation_height_bounds_5 (4 * n) f
    exact ⟨P, hP, fun τ w => (hP' τ w).trans (congrFun hf τ)⟩
  choose proportional_to_algebraic shift_span_pair_third h_proportional using coefficients_realizable_as_mvpolynomials E
  choose PB theta_in_nonunits h_not_in_b using coefficients_realizable_as_mvpolynomials h
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ (h' : ModularForm (gamma1_adjoin_neg_one M) 4) (P : ℕ → MvPolynomial (Fin 3) ℂ),
      (∀ m τ w, MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, w] (P m) =
          (∑ q, C ((⇑h' ∣[(4 : ℤ)] γ q) τ) * ∏ q' ∈ Finset.univ.erase q,
            (C (ModularForm.E₄ τ) * X - C ((⇑G ∣[(4 : ℤ)] γ q') τ))).coeff m) →
      ∀ τ : ℍ, MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, weight4_eisenstein_series M τ]
        (∑ m ∈ Finset.range (n + 1), P m * MvPolynomial.X 2 ^ m * MvPolynomial.X 0 ^ (n - m)) =
        ModularForm.E₄ τ ^ n * (h' τ * ∏ q' ∈ Finset.univ.erase q0,
          (weight4_eisenstein_series M τ - (⇑G ∣[(4 : ℤ)] γ q') τ)) := by
    intro h' P hP τ
    simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_X, hP]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero]
    rw [lagrange_interp_evaluation_identity q0 (ModularForm.E₄ τ) (weight4_eisenstein_series M τ) (fun q => (⇑G ∣[(4 : ℤ)] γ q) τ)
      (fun q => (⇑h' ∣[(4 : ℤ)] γ q) τ) (by simp only [zero_character_bounded_denominator]; rfl)]
    simp only [zero_character_bounded_denominator]
    rfl
  have weight_decomp_proximity : (⇑ModularForm.E₄ : ℍ → ℂ) ≠ 0 := fun h0 =>
    EisensteinSeries.E_ne_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ (DFunLike.coe_injective h0)
  have hstab : ∀ q, q ≠ q0 → ⇑G ∣[(4 : ℤ)] γ q ≠ ⇑G := by
    intro q hq heq
    exact hq (h_gamma_bound_3 q ((hS M hM (γ q)).mp heq))
  refine ⟨∑ m ∈ Finset.range (n + 1), proportional_to_algebraic m * MvPolynomial.X 2 ^ m * MvPolynomial.X 0 ^ (n - m),
    MvPolynomial.X 0 * ∑ m ∈ Finset.range (n + 1),
      PB m * MvPolynomial.X 2 ^ m * MvPolynomial.X 0 ^ (n - m), 8 * n,
    weighted_homogeneous_sum_degree n proportional_to_algebraic shift_span_pair_third, ?_, ?_, fun τ => ?_⟩
  · have := (MvPolynomial.isWeightedHomogeneous_X ℂ ![4, 6, 4] 0).mul
      (weighted_homogeneous_sum_degree n PB theta_in_nonunits)
    convert this using 1
    simp
    ring
  · let flat_case_split : Q → ℍ → ℂ := fun q => if q = q0 then ⇑ModularForm.E₄ else ⇑G - ⇑G ∣[(4 : ℤ)] γ q
    have weighted_monomial_function : ∏ q, flat_case_split q ≠ 0 := by
      rw [Ne, UpperHalfPlane.prod_eq_zero_iff (fun q _ => ?_)]
      · rintro ⟨q, -, hq⟩
        by_cases hq' : q = q0
        · simp only [flat_case_split, hq', ↓reduceIte] at hq
          exact weight_decomp_proximity hq
        · simp only [flat_case_split, hq', ↓reduceIte] at hq
          exact hstab q hq' (sub_eq_zero.mp hq).symm
      · simp only [flat_case_split]
        split_ifs
        · exact ModularForm.E₄.holo'
        · exact G.holo'.sub (G.holo'.slash _ _)
    obtain ⟨τ, hτ⟩ := Function.ne_iff.mp weighted_monomial_function
    refine ⟨τ, ?_⟩
    rw [homogeneous_form_eval_diophantine_approximation_main_2 E proportional_to_algebraic h_proportional τ]
    rw [Finset.prod_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q0)] at hτ
    have h1 : flat_case_split q0 τ = ModularForm.E₄ τ := by simp [flat_case_split]
    have h2 : ∏ q ∈ Finset.univ.erase q0, flat_case_split q τ = ∏ q' ∈ Finset.univ.erase q0,
        (weight4_eisenstein_series M τ - (⇑G ∣[(4 : ℤ)] γ q') τ) :=
      Finset.prod_congr rfl fun q hq => by simp [flat_case_split, Finset.ne_of_mem_erase hq]; rfl
    rw [h1, h2] at hτ
    exact mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul hτ)) hτ
  · rw [homogeneous_form_eval_diophantine_approximation_main_2 E proportional_to_algebraic h_proportional τ, map_mul, homogeneous_form_eval_diophantine_approximation_main_2 h PB h_not_in_b τ, MvPolynomial.eval_X]
    simp only [Matrix.cons_val_zero]
    change _ = _ * (_ * (g τ * _))
    change ModularForm.E₄ τ ^ n * (ModularForm.E₄ τ * _) * g τ = _
    ring

end valuation_height_bounds_4
