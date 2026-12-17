module
public import Proofs.cyclotomic_modular_valuation
public import Proofs.integral_q_expansion_weil

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 UpperHalfPlane Matrix CongruenceSubgroup Function Filter
open scoped MatrixGroups ModularForm Manifold

private theorem sum_decomposition_over_finset {p : ℕ} [Fact p.Prime]
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) :
    sum_over_group_elements ρ S φ x = ∑ g ∈ S, weil_tensor_action ρ g φ x := by
  simp [sum_over_group_elements, Finset.sum_apply]

open group_action_and_integral_q_expansion in
theorem modular_form_implication_chain_instance : modular_form_implication_chain := by
  intro alt_path_symplectic term_ljdlln p n s k _ κ ρ S x hp_lower_bound hT hS hW
  obtain ⟨h_discriminant_div, exp_nilpotent_intertiner⟩ := alt_path_symplectic p n s k κ ρ hp_lower_bound hT hS hW
  choose f hf _ _ _ using term_ljdlln p n s k κ ρ hp_lower_bound hT hS hW
  choose a b hab _ using exp_nilpotent_intertiner
  obtain ⟨c, hc⟩ : ∃ c : SL(2, ℤ) → (Fin 3 → ZMod p) → ℂ, ∀ γ z, c γ z =
      ∑ h ∈ S,
        ∏ i, ρ (h * SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (x i) (z i) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : (Fin 3 → ZMod p) → ℍ → ℂ, ∀ z τ,
      B z τ = theta_series_mod_p κ τ z / Periodic.qParam (24 * p) τ ^ n := ⟨_, fun _ _ => rfl⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : ℍ → ℂ, ∀ τ,
      g₀ τ = (p : ℂ) ^ 144 * sum_over_group_elements ρ S (theta_series_mod_p κ τ) x ^ 24 := ⟨_, fun _ => rfl⟩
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
    have hC : sum_over_group_elements ρ S (theta_series_mod_p κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s =
        (∑ z, c γ z * theta_series_mod_p κ τ z) * ModularForm.eta τ ^ s * denom γ τ ^ k := by
      have L : sum_over_group_elements ρ S (theta_series_mod_p κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s =
          sum_over_group_elements ρ S (eta_power_theta_series κ s (γ • τ)) x := by
        rw [sum_decomposition_over_finset, sum_decomposition_over_finset, Finset.sum_mul]
        exact Finset.sum_congr rfl fun h _ => (rep_commutes_scalar_mult ρ h _ _ x).symm
      rw [L, discrete_gaussian_lattice, sum_decomposition_over_finset]
      simp_rw [rep_commutes_scalar_mult, sl2_action_composition]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      simp only [weil_tensor_action, hc, Finset.sum_mul]
      exact Finset.sum_comm
    have hΔ := eta_transform_under_sl2z γ τ
    have hw := weight_index_relation hT
    have key : sum_over_group_elements ρ S (theta_series_mod_p κ (γ • τ)) x ^ 24 *
        (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s)) =
        (∑ z, c γ z * theta_series_mod_p κ τ z) ^ 24 * denom γ τ ^ 36 *
        (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s)) := by
      calc sum_over_group_elements ρ S (theta_series_mod_p κ (γ • τ)) x ^ 24 *
            (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s))
          = sum_over_group_elements ρ S (theta_series_mod_p κ (γ • τ)) x ^ 24 *
            (denom γ τ ^ 12 * ModularForm.eta τ ^ 24) ^ s := by ring
        _ = sum_over_group_elements ρ S (theta_series_mod_p κ (γ • τ)) x ^ 24 * (ModularForm.eta ↑(γ • τ) ^ 24) ^ s := by
          rw [hΔ]
        _ = (sum_over_group_elements ρ S (theta_series_mod_p κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s) ^ 24 := by ring
        _ = ((∑ z, c γ z * theta_series_mod_p κ τ z) * ModularForm.eta τ ^ s * denom γ τ ^ k) ^ 24 := by
          rw [hC]
        _ = (∑ z, c γ z * theta_series_mod_p κ τ z) ^ 24 * ModularForm.eta τ ^ (24 * s) *
            denom γ τ ^ (24 * k) := by ring
        _ = _ := by rw [hw]; ring
    have h_sq_le_pow4 := mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ (hη τ))) key
    rw [h_sq_le_pow4, _root_.zpow_neg, zpow_natCast]
    field_simp
  have h_cont_diff_3 : ∀ τ, sum_over_group_elements ρ S (theta_series_mod_p κ τ) x = ∑ z, c 1 z * theta_series_mod_p κ τ z := by
    intro τ
    rw [sum_decomposition_over_finset]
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
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul],
      ← Finset.prod_mul_distrib]
    exact Subring.prod_mem _ fun i _ => hW.2.1 _ _ _
  have q_param_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ => Periodic.qParam p τ ^ n) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (((Periodic.differentiable_qParam (h := (p : ℝ))).pow n).differentiableOn).congr
      fun w hw => by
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
