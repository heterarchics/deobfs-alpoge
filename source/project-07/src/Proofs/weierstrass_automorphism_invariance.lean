module
public import Proofs.weierstrass_sigma_pairing
public import Proofs.weierstrass_torsion_map
public import Proofs.algebraic_fixed_point
public import Proofs.weierstrass_algebraicity
public import Proofs.weierstrass_lattice_hom
public import Proofs.j_invariant_height_bounds
public import Proofs.elliptic_invariants_lattice
public import Proofs.period_pair_multipliers
public import Proofs.period_lattice_relation
public import Proofs.ring_aut_lattice_scalar
public import Proofs.weierstrass_curve_action
public import Proofs.galois_isogeny_triviality
public import Proofs.field_embedding_action
public import Proofs.galois_quadratic_fixed_element
public import Proofs.j_invariant_integral
public import Proofs.bounded_field_containing_root
public import Proofs.weierstrass_point_lifting
public import Proofs.weierstrass_curve_prime

@[expose] public section

namespace valuation_height_bounds_4

open Module

private theorem weierstrass_map_invariant_under_automorphism {F : Type} [Field F] (W : WeierstrassCurve F) {σ : F →+* ℂ}
    {τ : ℂ ≃+* ℂ} (hτ : (τ : ℂ →+* ℂ).comp σ = σ) : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
  rw [WeierstrassCurve.map_map, hτ]

private theorem galois_inv_fixes_sigma {F : Type} [Field F] {σ : F →+* ℂ} {τ : ℂ ≃+* ℂ}
    (hτ : (τ : ℂ →+* ℂ).comp σ = σ) : (τ.symm : ℂ →+* ℂ).comp σ = σ := by
  ext x
  have hx : τ (σ x) = σ x := RingHom.congr_fun hτ x
  simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply]
  rw [← hx, RingEquiv.symm_apply_apply, hx]

private theorem map_commutes_with_j_invariant {K K' : Type} [Field K] [Field K'] (W : WeierstrassCurve K)
    (f : K →+* K') :
    j_invariant_variant (W.map f) = f (j_invariant_variant W) := by
  simp only [j_invariant_variant, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]

theorem isogeny_from_period_ratio (hU : existence_of_period_pair_valuation_height_bounds_5_2) (hF : weierstrass_p_surjectivity_and_fiber_structure)
    (hS : prime_bound_from_scalar_weil_pairing) (abs_fp_eq_fp : fixed_point_integrality_valuation_height_bounds_5_2) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) {F : Type} [Field F]
    [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0) (delta_ne_zero : W₂.Δ ≠ 0) {p : ℕ}
    (hp : p.Prime) (h_vanishing_graded : 144 * 480 * finrank ℚ F + 1 < p) (hcong : weierstrass_curves_isogenous_at_prime W₁ W₂ p)
    (σ : F →+* ℂ) {L₁ L₂ : PeriodPair} (hL₁ : period_pair_matches_invariants (W₁.map σ) L₁)
    (hL₂ : period_pair_matches_invariants (W₂.map σ) L₂) {α : ℂ} (hα : α ∈ cocycle_hom_subgroup L₁ L₂) (hα0 : α ≠ 0)
    (preservation : ¬ has_complex_multiplication W₁ σ) : weierstrass_curves_analytically_isogenous W₁ W₂ := by
  have := Fact.mk hp
  obtain ⟨ω, t, n, h_orthogonal_nilpotent_2, omega2_eq, ht, h_moller_result⟩ :=
    quadratic_multiplier_existence (non_cm_implies_noninteger_multiplier hL₁ preservation)
  have h_closure_2 : ∀ β ∈ cocycle_hom_subgroup L₁ L₂, β * ω ∈ cocycle_hom_subgroup L₁ L₂ := fun β hβ z hz ↦ by
    rw [mul_assoc]
    exact hβ _ (h_orthogonal_nilpotent_2 z hz)
  obtain ⟨e₁, e₂, he₁, he₂, hc⟩ := weierstrass_torsion_isomorphism_compat hU hF W₁ W₂ hΔ₁ delta_ne_zero σ hp hcong
  have hH : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ →
      ∀ β ∈ cocycle_hom_subgroup L₁ L₂, τ β ∈ cocycle_hom_subgroup L₁ L₂ := fun τ hτ β hβ ↦
    galois_preserves_lattice_membership_valuation_height_bounds_5 (τ := τ) hF (weierstrass_map_invariant_under_automorphism W₁ hτ) (weierstrass_map_invariant_under_automorphism W₂ hτ) hL₁ hL₂ hβ
  have hω : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω ∨ τ ω = t - ω := by
    intro τ hτ
    have h2 : τ ω ^ 2 = t * τ ω - n := by
      have := congrArg τ omega2_eq
      simpa only [map_pow, map_sub, map_mul, map_intCast] using this
    have h0 : (τ ω - ω) * (τ ω - (t - ω)) = 0 := by linear_combination h2 - omega2_eq
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  obtain ⟨N, valuation_bound_submodule_2, h_ratio_in_oval⟩ := period_pair_lattice_relation h_moller_result hα hα0
  have bounded_integral_power_and_root : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω →
      ∃ u : ℂ, u ^ 12 = 1 ∧ ∀ β ∈ cocycle_hom_subgroup L₁ L₂, τ β = u * β := fun τ hτ weight_extension_exists ↦
    ring_aut_of_lattice_is_scalar_mult hα hα0 valuation_bound_submodule_2 h_ratio_in_oval τ weight_extension_exists (hH τ hτ)
      (hH τ.symm (galois_inv_fixes_sigma hτ))
  obtain ⟨h_add_hom, h_proj_equiv⟩ := weierstrass_lattice_hom_induced_by_scalar hF hL₁ hL₁ h_orthogonal_nilpotent_2
  have hN := weierstrass_curve_omega_action_nonzero hF hL₁ he₁ omega2_eq ht h_moller_result h_proj_equiv
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  by_cases hA : ∀ β ∈ cocycle_hom_subgroup L₁ L₂,
      ∀ Ψ : (W₁.map σ).toAffine.Point →+ (W₂.map σ).toAffine.Point,
      (∀ z, Ψ (weierstrass_point_map _ L₁ z) = weierstrass_point_map _ L₂ (β * z)) →
        ∃ a b : ZMod p, torsion_embedding_matrix e₁ e₂ Ψ = a • 1 + b • torsion_embedding_matrix e₁ e₁ h_add_hom
  ·
    have hp3 : 3 ≤ p := by omega
    have posDef_trivial_identity : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω →
        ∀ β ∈ cocycle_hom_subgroup L₁ L₂, τ β = β := by
      intro τ hτ weight_extension_exists
      obtain ⟨u, hu, huH⟩ := bounded_integral_power_and_root τ hτ weight_extension_exists
      exact galois_action_triviality hF hL₁ hL₂ hp3 he₁ he₂ h_orthogonal_nilpotent_2 h_proj_equiv hA τ
        (weierstrass_map_invariant_under_automorphism W₁ hτ) (weierstrass_map_invariant_under_automorphism W₂ hτ) (hc τ _ _ hτ) weight_extension_exists hα hα0 hu huH
    obtain ⟨x, hx, hx0, h_stabilizer_2⟩ := fixed_element_in_period_pair σ omega2_eq ht h_closure_2 hα hα0 hH hω posDef_trivial_identity
    have halg : IsAlgebraic ℚ x :=
      schanuel_conjecture_lattice_algebraicity_valuation_height_bounds_5_2 hU hF F W₁ W₂ σ x hΔ₁ delta_ne_zero ⟨L₁, L₂, hL₁, hL₂, hx⟩
    obtain ⟨a, rfl⟩ := RingHom.mem_range.mp (algebraic_fixed_point_in_range σ halg h_stabilizer_2)
    refine ⟨σ, L₁, L₂, a, hL₁, hL₂, ?_, hx⟩
    rintro rfl
    exact hx0 (map_zero σ)
  ·
    push Not at hA
    obtain ⟨β₁, hβ₁, Ψ₁, h_next_bound, hX⟩ := hA
    have h_is_algebraic : IsAlgebraic ℚ α :=
      schanuel_conjecture_lattice_algebraicity_valuation_height_bounds_5_2 hU hF F W₁ W₂ σ α hΔ₁ delta_ne_zero ⟨L₁, L₂, hL₁, hL₂, hα⟩
    have h12 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω → τ (α ^ 12) = α ^ 12 := by
      intro τ hτ weight_extension_exists
      obtain ⟨u, hu, huH⟩ := bounded_integral_power_and_root τ hτ weight_extension_exists
      rw [map_pow, huH α hα, mul_pow, hu, one_mul]
    obtain ⟨K, h_finite_dim_2, h_cover_prop_3, h_sigma_6, co_intertwining_map, h_is_integral_6⟩ := bounded_field_containing_omega_beta σ omega2_eq h_is_algebraic h12
    have : NumberField K := @NumberField.mk _ _ inferInstance h_finite_dim_2
    let f : F →+* K := σ.codRestrict K h_sigma_6
    have hf : (algebraMap K ℂ).comp f = σ := RingHom.ext fun _ ↦ rfl
    have hfix : ∀ τ : ℂ ≃+* ℂ, (∀ x : K, τ (algebraMap K ℂ x) = algebraMap K ℂ x) →
        (τ : ℂ →+* ℂ).comp σ = σ ∧ τ ω = ω ∧ ∀ β ∈ cocycle_hom_subgroup L₁ L₂, τ β = β := by
      intro τ hK
      have hτ : (τ : ℂ →+* ℂ).comp σ = σ := RingHom.ext fun x ↦ hK ⟨σ x, h_sigma_6 x⟩
      have weight_extension_exists : τ ω = ω := hK ⟨ω, co_intertwining_map⟩
      have h_tau_ne_zero_2 : τ α = α := hK ⟨α, h_is_integral_6⟩
      obtain ⟨u, -, huH⟩ := bounded_integral_power_and_root τ hτ weight_extension_exists
      have hu1 : u = 1 :=
        mul_right_cancel₀ hα0 ((huH α hα).symm.trans (h_tau_ne_zero_2.trans (one_mul α).symm))
      exact ⟨hτ, weight_extension_exists, fun β hβ ↦ by rw [huH β hβ, hu1, one_mul]⟩
    have h_zero_locus_prop : galois_scalar_action_on_weil_pairing (W₁.map f) p :=
      reduction_mod_p_surjectivity hU hF W₁ hΔ₁ σ (algebraMap K ℂ) f hf hp he₁ fun τ h hK ↦ by
        obtain ⟨hτ, weight_extension_exists, h_tau_map⟩ := hfix τ hK
        exact field_embedding_scalar_action hF hL₁ hL₂ he₁ he₂ h_orthogonal_nilpotent_2 h_proj_equiv hN hβ₁ h_next_bound hX τ h
          (weierstrass_map_invariant_under_automorphism W₂ hτ) (hc τ _ _ hτ) weight_extension_exists (h_tau_map β₁ hβ₁)
    have flat_section : (W₁.map f).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero f).mpr hΔ₁
    have hj : IsIntegral ℤ (j_invariant_variant (W₁.map f)) := by
      rw [map_commutes_with_j_invariant]
      exact (j_invariant_integral_when_no_cm abs_fp_eq_fp left_kernel_of_one_minus_eps W₁ σ hL₁ preservation).map f.toIntAlgHom
    have hle := weierstrass_curve_prime_bound hS (W₁.map f) flat_section hp hj h_zero_locus_prop
    omega

end valuation_height_bounds_4
