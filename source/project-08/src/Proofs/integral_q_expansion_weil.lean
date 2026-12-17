module
public import Proofs.modular_form_height_bound

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 UpperHalfPlane Matrix CongruenceSubgroup Function Filter
open scoped MatrixGroups ModularForm Manifold

namespace group_action_and_integral_q_expansion

variable {p : ℕ} [Fact p.Prime]

theorem sl2_action_composition (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (h g : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : weil_tensor_action ρ h (weil_tensor_action ρ g φ) = weil_tensor_action ρ (h * g) φ := by
  funext x
  simp only [weil_tensor_action, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  simp_rw [map_mul, Matrix.mul_apply, Fintype.prod_sum, ← Finset.prod_mul_distrib]

theorem rep_commutes_scalar_mult (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    weil_tensor_action ρ g (fun y => φ y * c) x = weil_tensor_action ρ g φ x * c := by
  simp only [weil_tensor_action, Finset.sum_mul, mul_assoc]

theorem orbit_sum_expansion (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) :
    orbit_sum_weil_action ρ J φ x = ∑ g ∈ stabilizer_orbit_set J, weil_tensor_action ρ g φ x := by
  simp [orbit_sum_weil_action, Finset.sum_apply]

def integral_q_expansion_condition (p : ℕ) [Fact p.Prime] (f : ℍ → ℂ) : Prop :=
  AnalyticAt ℂ (cuspFunction p f) 0 ∧ IsBoundedAtImInfty f ∧
    ∀ m, (qExpansion p f).coeff m ∈ cyclotomic_subring p

theorem integral_q_expansion_sufficient {f : ℍ → ℂ} (c : ℕ → ℂ) (hc : ∀ m, c m ∈ cyclotomic_subring p)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hs : ∀ τ : ℍ, HasSum (fun m => c m * Periodic.qParam p τ ^ m) (f τ)) :
    integral_q_expansion_condition p f := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs' : ∀ τ : ℍ, HasSum (fun m => c m • Periodic.qParam p τ ^ m) (f τ) := by
    simpa [smul_eq_mul] using hs
  have hper : Periodic (f ∘ ofComplex) p := periodic_comp_ofComplex fun τ => by
    have hq : Periodic.qParam p ↑((p : ℝ) +ᵥ τ) = Periodic.qParam p τ := by
      have hp' : ((p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      rw [coe_vadd]
      simp only [Periodic.qParam]
      rw [mul_add, add_div, Complex.exp_add, mul_div_assoc (2 * ↑Real.pi * Complex.I) ((p : ℝ) : ℂ),
        div_self hp', mul_one, Complex.exp_two_pi_mul_I, one_mul]
    exact (hs ((p : ℝ) +ᵥ τ)).unique (by rw [hq]; exact hs τ)
  have hbdd := isBoundedAtImInfty_of_hasSum_qExpansion hp hs'
  have han := analyticAt_cuspFunction_zero hp hper hf hbdd
  refine ⟨han, hbdd, fun m => ?_⟩
  have h1 := (hasFPowerSeriesOnBall_cuspFunction hp han hs').hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction p f)
      (FormalMultilinearSeries.ofScalars ℂ fun m => (qExpansion p f).coeff m) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  have h3 := congr_arg (FormalMultilinearSeries.coeff · m) (h1.eq_formalMultilinearSeries h2)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at h3
  rw [← h3]
  exact hc m

theorem integral_q_expansion_condition.mul {f g : ℍ → ℂ} (hf : integral_q_expansion_condition p f) (hg : integral_q_expansion_condition p g) :
    integral_q_expansion_condition p (f * g) := by
  refine ⟨?_, Filter.BoundedAtFilter.mul hf.2.1 hg.2.1, fun m => ?_⟩
  · rw [cuspFunction_mul hf.1.continuousAt hg.1.continuousAt]
    exact hf.1.mul hg.1
  · rw [qExpansion_mul hf.1 hg.1, PowerSeries.coeff_mul]
    exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hf.2.2 _) (hg.2.2 _)

theorem integral_q_expansion_condition.add {f g : ℍ → ℂ} (hf : integral_q_expansion_condition p f) (hg : integral_q_expansion_condition p g) :
    integral_q_expansion_condition p (f + g) := by
  refine ⟨?_, Filter.BoundedAtFilter.add hf.2.1 hg.2.1, fun m => ?_⟩
  · rw [cuspFunction_add hf.1.continuousAt hg.1.continuousAt]
    exact hf.1.add hg.1
  · rw [qExpansion_add hf.1 hg.1, map_add]
    exact Subring.add_mem _ (hf.2.2 _) (hg.2.2 _)

theorem integral_q_expansion_condition.smul {f : ℍ → ℂ} (hf : integral_q_expansion_condition p f) {c : ℂ}
    (hc : c ∈ cyclotomic_subring p) : integral_q_expansion_condition p (c • f) := by
  refine ⟨?_, Filter.BoundedAtFilter.smul c hf.2.1, fun m => ?_⟩
  · rw [cuspFunction_smul hf.1.continuousAt]
    exact hf.1.const_smul
  · rw [qExpansion_smul hf.1, PowerSeries.coeff_smul, smul_eq_mul]
    exact Subring.mul_mem _ hc (hf.2.2 _)

theorem integral_q_expansion_zero : integral_q_expansion_condition p 0 :=
  integral_q_expansion_sufficient 0 (fun _ => Subring.zero_mem _)
    (mdifferentiable_const : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun _ : ℍ => (0 : ℂ)) fun _ => by simp [hasSum_zero]

theorem integral_q_expansion_condition.pow {f : ℍ → ℂ} (hf : integral_q_expansion_condition p f) (m : ℕ) :
    integral_q_expansion_condition p (f ^ (m + 1)) := by
  induction m with
  | zero => simpa using hf
  | succ m ih => rw [_root_.pow_succ]; exact ih.mul hf

theorem finset_sum_preserves_p_property {ι : Type} (s : Finset ι) (f : ι → ℍ → ℂ)
    (hf : ∀ i ∈ s, integral_q_expansion_condition p (f i)) : integral_q_expansion_condition p (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ ha hb => ha.add hb) integral_q_expansion_zero hf

theorem mdifferentiable_mul {f g : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f * g) := by
  rw [UpperHalfPlane.mdifferentiable_iff] at *
  exact hf.mul hg

theorem mdifferentiable_finset_sum_smul {ι : Type} (s : Finset ι) (c : ι → ℂ) (f : ι → ℍ → ℂ)
    (hf : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f i)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (∑ i ∈ s, c i • f i) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h := fun i => (UpperHalfPlane.mdifferentiable_iff.mp (hf i)).const_smul (c i)
  convert DifferentiableOn.sum (u := s) fun i _ => h i using 1
  funext w
  simp [Finset.sum_apply]

theorem mdifferentiable_pow {f : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (m : ℕ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f ^ m) := by
  rw [UpperHalfPlane.mdifferentiable_iff] at *
  exact hf.pow m

omit [Fact p.Prime] in
theorem weight_index_relation {n s k : ℕ} (hT : is_admissible_triple_valuation_height_bounds_5 p n s k) : 24 * k = 36 + 12 * s := by
  rcases hT.2.2 with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> norm_num

theorem qparam_periodicity_24 (τ : ℂ) : Periodic.qParam (24 * p) τ ^ 24 = Periodic.qParam p τ := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [Periodic.qParam]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem eta_transform_under_sl2z (γ : SL(2, ℤ)) (τ : ℍ) :
    ModularForm.eta ↑(γ • τ) ^ 24 = denom γ τ ^ 12 * ModularForm.eta ↑τ ^ 24 := by
  have h := congrFun (CuspForm.discriminant.slash_action_eq' _ ⟨γ, rfl⟩) τ
  have h' : ModularForm.discriminant (γ • τ) * denom γ τ ^ (-12 : ℤ) = ModularForm.discriminant τ := by
    rw [← ModularForm.SL_slash_apply]
    exact h
  simp only [ModularForm.discriminant] at h'
  have hd : denom γ τ ≠ 0 := denom_ne_zero γ τ
  rw [_root_.zpow_neg, show ((12 : ℤ)) = ((12 : ℕ) : ℤ) from rfl, zpow_natCast] at h'
  field_simp at h'
  linear_combination h'

end group_action_and_integral_q_expansion

open group_action_and_integral_q_expansion in
theorem main_result_modular_form_existence : group_action_and_integral_q_expansion := by
  intro alt_path_symplectic term_ljdlln p n s k _ κ ρ J x hp_lower_bound hT hS hW
  obtain ⟨h_discriminant_div, exp_nilpotent_intertiner⟩ := alt_path_symplectic p n s k κ ρ hp_lower_bound hT hS hW
  choose f hf _ _ _ using term_ljdlln p n s k κ ρ hp_lower_bound hT hS hW
  choose a b hab _ using exp_nilpotent_intertiner
  obtain ⟨c, hc⟩ : ∃ c : SL(2, ℤ) → (Fin 3 → ZMod p) → ℂ, ∀ γ z, c γ z =
      ∑ h ∈ stabilizer_orbit_set J,
        ∏ i, ρ (h * SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (x i) (z i) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : (Fin 3 → ZMod p) → ℍ → ℂ, ∀ z τ,
      B z τ = theta_series_mod_p κ τ z / Periodic.qParam (24 * p) τ ^ n := ⟨_, fun _ _ => rfl⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : ℍ → ℂ, ∀ τ,
      g₀ τ = (p : ℂ) ^ 144 * orbit_sum_weil_action ρ J (theta_series_mod_p κ τ) x ^ 24 := ⟨_, fun _ => rfl⟩
  have hη : ∀ τ : ℍ, ModularForm.eta τ ≠ 0 := fun τ => ModularForm.eta_ne_zero τ.2
  have h_sl2_action : ∀ (γ : SL(2, ℤ)) (τ : ℍ), (g₀ ∣[((12 * 3 : ℕ) : ℤ)] γ) τ =
      (p : ℂ) ^ 144 * (∑ z, c γ z * theta_series_mod_p κ τ z) ^ 24 := by
    intro γ τ
    rw [ModularForm.SL_slash_apply, hg₀]
    have hd : denom γ τ ≠ 0 := denom_ne_zero γ τ
    have discrete_gaussian_lattice : eta_power_theta_series κ s (γ • τ) = fun y => weil_tensor_action ρ
        (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
        (fun y => theta_series_mod_p κ τ y * ModularForm.eta τ ^ s) y * denom γ τ ^ k := by
      funext y
      have h := h_discriminant_div γ τ y
      rw [ModularForm.SL_slash_apply] at h
      rw [show (fun y => theta_series_mod_p κ τ y * ModularForm.eta τ ^ s) = eta_power_theta_series κ s τ from rfl, ← h,
        _root_.zpow_neg, zpow_natCast]
      field_simp
    have hC : orbit_sum_weil_action ρ J (theta_series_mod_p κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s =
        (∑ z, c γ z * theta_series_mod_p κ τ z) * ModularForm.eta τ ^ s * denom γ τ ^ k := by
      have L : orbit_sum_weil_action ρ J (theta_series_mod_p κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s =
          orbit_sum_weil_action ρ J (eta_power_theta_series κ s (γ • τ)) x := by
        rw [orbit_sum_expansion, orbit_sum_expansion, Finset.sum_mul]
        exact Finset.sum_congr rfl fun h _ => (rep_commutes_scalar_mult ρ h _ _ x).symm
      rw [L, discrete_gaussian_lattice, orbit_sum_expansion]
      simp_rw [rep_commutes_scalar_mult, sl2_action_composition]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      simp only [weil_tensor_action, hc, Finset.sum_mul]
      exact Finset.sum_comm
    have hΔ := eta_transform_under_sl2z γ τ
    have hw := weight_index_relation hT
    have key : orbit_sum_weil_action ρ J (theta_series_mod_p κ (γ • τ)) x ^ 24 *
        (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s)) =
        (∑ z, c γ z * theta_series_mod_p κ τ z) ^ 24 * denom γ τ ^ 36 *
        (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s)) := by
      calc orbit_sum_weil_action ρ J (theta_series_mod_p κ (γ • τ)) x ^ 24 *
            (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s))
          = orbit_sum_weil_action ρ J (theta_series_mod_p κ (γ • τ)) x ^ 24 *
            (denom γ τ ^ 12 * ModularForm.eta τ ^ 24) ^ s := by ring
        _ = orbit_sum_weil_action ρ J (theta_series_mod_p κ (γ • τ)) x ^ 24 * (ModularForm.eta ↑(γ • τ) ^ 24) ^ s := by
          rw [hΔ]
        _ = (orbit_sum_weil_action ρ J (theta_series_mod_p κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s) ^ 24 := by ring
        _ = ((∑ z, c γ z * theta_series_mod_p κ τ z) * ModularForm.eta τ ^ s * denom γ τ ^ k) ^ 24 := by
          rw [hC]
        _ = (∑ z, c γ z * theta_series_mod_p κ τ z) ^ 24 * ModularForm.eta τ ^ (24 * s) *
            denom γ τ ^ (24 * k) := by ring
        _ = _ := by rw [hw]; ring
    have h_sq_le_pow4 := mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ (hη τ))) key
    rw [h_sq_le_pow4, _root_.zpow_neg, zpow_natCast]
    field_simp
  have h_cont_diff_3 : ∀ τ, orbit_sum_weil_action ρ J (theta_series_mod_p κ τ) x = ∑ z, c 1 z * theta_series_mod_p κ τ z := by
    intro τ
    rw [orbit_sum_expansion]
    simp only [hc, map_one, mul_one, weil_tensor_action, Finset.sum_mul]
    exact Finset.sum_comm
  have p_pow_144_eq : ∀ (γ : SL(2, ℤ)) (τ : ℍ), (p : ℂ) ^ 144 * (∑ z, c γ z * theta_series_mod_p κ τ z) ^ 24 =
      Periodic.qParam p τ ^ n * (∑ z, ((p : ℂ) ^ 6 * c γ z) * B z τ) ^ 24 := by
    intro γ τ
    have hq : Periodic.qParam (24 * p) τ ≠ 0 := Periodic.qParam_ne_zero _
    have h2 : ∑ z, c γ z * theta_series_mod_p κ τ z =
        Periodic.qParam (24 * p) τ ^ n * ∑ z, c γ z * B z τ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hB]
      field_simp
    have h3 : ∑ z, ((p : ℂ) ^ 6 * c γ z) * B z τ = (p : ℂ) ^ 6 * ∑ z, c γ z * B z τ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [h2, h3, ← qparam_periodicity_24]
    ring
  have h_sum_elim_eq : ∀ γ : SL(2, ℤ), (g₀ ∣[((12 * 3 : ℕ) : ℤ)] γ) =
      (fun τ : ℍ => Periodic.qParam p τ ^ n) * (∑ z, ((p : ℂ) ^ 6 * c γ z) • B z) ^ 24 := by
    intro γ
    funext τ
    rw [h_sl2_action, p_pow_144_eq]
    simp only [Pi.mul_apply, Pi.pow_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hcR : ∀ γ z, (p : ℂ) ^ 6 * c γ z ∈ cyclotomic_subring p := by
    intro γ z
    rw [hc, Finset.mul_sum]
    refine Subring.sum_mem _ fun h _ => ?_
    rw [show (p : ℂ) ^ 6 = ∏ _i : Fin 3, (p : ℂ) ^ 2 by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul], ← Finset.prod_mul_distrib]
    exact Subring.prod_mem _ fun i _ => hW.2.1 _ _ _
  have q_param_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ => Periodic.qParam p τ ^ n) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (((Periodic.differentiable_qParam (h := (p : ℝ))).pow n).differentiableOn).congr fun w hw => by
      simp [ofComplex_apply_of_im_pos hw]
  have h_differentiable : ∀ z, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (B z) := by
    intro z
    rw [UpperHalfPlane.mdifferentiable_iff]
    have h1 := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo (f z))
    have h2 : DifferentiableOn ℂ (fun w => ModularForm.eta w ^ s * Periodic.qParam (24 * p) w ^ n)
        {w : ℂ | 0 < w.im} := fun w hw =>
      (((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hw).pow s).mul
        ((Periodic.differentiable_qParam w).pow n)).differentiableWithinAt
    refine (h1.div h2 fun w hw => mul_ne_zero (pow_ne_zero _ (ModularForm.eta_ne_zero hw))
      (pow_ne_zero _ (Periodic.qParam_ne_zero _))).congr fun w hw => ?_
    have e1 := ModularForm.eta_ne_zero hw
    have e2 : Periodic.qParam (24 * p) w ≠ 0 := Periodic.qParam_ne_zero _
    simp only [Pi.div_apply, Function.comp_apply, ofComplex_apply_of_im_pos hw, hB, hf, eta_power_theta_series]
    field_simp
  have hint : ∀ γ : SL(2, ℤ), integral_q_expansion_condition p (g₀ ∣[((12 * 3 : ℕ) : ℤ)] γ) := by
    intro γ
    rw [h_sum_elim_eq γ]
    have hq : integral_q_expansion_condition p (fun τ : ℍ => Periodic.qParam p τ ^ n) :=
      integral_q_expansion_sufficient (fun m => if m = n then 1 else 0)
        (fun m => by split_ifs; exacts [Subring.one_mem _, Subring.zero_mem _]) q_param_mdifferentiable fun τ => by
          convert hasSum_ite_eq n (Periodic.qParam p τ ^ n) using 1
          funext m
          split_ifs with h <;> simp [h]
    have hBint : ∀ z, integral_q_expansion_condition p (B z) := fun z =>
      integral_q_expansion_sufficient (fun m => (b z m : ℂ)) (fun m => intCast_mem _ _) (h_differentiable z)
        fun τ => by rw [hB]; exact (hab z τ).2
    exact hq.mul ((finset_sum_preserves_p_property _ _ fun z _ => (hBint z).smul (hcR γ z)).pow 23)
  have h_half_dim : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₀ := by
    have e : g₀ = (fun τ : ℍ => Periodic.qParam p τ ^ n) *
        (∑ z, ((p : ℂ) ^ 6 * c 1 z) • B z) ^ 24 := by
      rw [← h_sum_elim_eq 1]
      funext τ
      rw [h_sl2_action, hg₀, h_cont_diff_3]
    rw [e]
    exact mdifferentiable_mul q_param_mdifferentiable (mdifferentiable_pow (mdifferentiable_finset_sum_smul _ _ _ h_differentiable) 24)
  refine ⟨{ toFun := g₀
            slash_action_eq' := ?_
            holo' := h_half_dim
            bdd_at_cusps' := fun hc' => ?_ }, hg₀, fun γ i => (hint γ).2.2 i⟩
  · intro A hA
    obtain ⟨γ, hγ, rfl⟩ := hA
    have hγ' : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ = 1 := Gamma_mem'.mp hγ
    funext τ
    have e := h_sl2_action γ τ
    rw [ModularForm.SL_slash] at e
    refine e.trans ?_
    rw [hg₀, h_cont_diff_3]
    simp only [hc, hγ', map_one]
  · rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc'
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc']
    exact fun γ _ => (hint γ).2.1

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
