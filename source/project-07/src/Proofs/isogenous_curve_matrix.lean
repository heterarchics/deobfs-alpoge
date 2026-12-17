module
public import Proofs.weierstrass_sigma_pairing
public import Proofs.hom_space_cyclic_module
public import Proofs.sl2_commutation_scalar
public import Proofs.weierstrass_torsion_map
public import Proofs.weierstrass_point_lifting_2
public import Proofs.algebraic_fixed_point
public import Proofs.weierstrass_algebraicity
public import Proofs.weierstrass_lattice_hom

@[expose] public section

namespace valuation_height_bounds_4

open scoped MatrixGroups

section Helpers

variable {W W' : WeierstrassCurve ℂ} {p : ℕ} [Fact p.Prime]
  {e : (Fin 2 → ZMod p) →+ W.toAffine.Point} {e' : (Fin 2 → ZMod p) →+ W'.toAffine.Point}

private lemma matrix_from_point_homomorphism (coroot_commutes_with_other_e : is_full_p_torsion_embedding W' p e')
    (f : W.toAffine.Point →+ W'.toAffine.Point) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : ∀ v, f (e v) = e' (M.mulVec v)) : torsion_embedding_matrix e e' f = M := by
  ext i j
  have := congrFun (coroot_commutes_with_other_e.1 ((isomorphism_matrix_commutes (e₁ := e) coroot_commutes_with_other_e f (Pi.single j 1)).trans (h _))) i
  simpa [Matrix.mulVec_single] using this

private lemma matrix_negation (coroot_commutes_with_other_e : is_full_p_torsion_embedding W' p e')
    (f : W.toAffine.Point →+ W'.toAffine.Point) :
    torsion_embedding_matrix e e' (-f) = -torsion_embedding_matrix e e' f := by
  refine matrix_from_point_homomorphism coroot_commutes_with_other_e _ _ fun v ↦ ?_
  rw [Matrix.neg_mulVec, map_neg, isomorphism_matrix_commutes coroot_commutes_with_other_e, AddMonoidHom.neg_apply]

end Helpers

theorem isogenous_curves_analytic_isomorphism (hU : existence_of_period_pair_valuation_height_bounds_5_2) (hF : weierstrass_p_surjectivity_and_fiber_structure) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0) (delta_ne_zero : W₂.Δ ≠ 0)
    {p : ℕ} (hp : p.Prime) (p_ge_five : 5 ≤ p) (hcong : weierstrass_curves_isogenous_at_prime W₁ W₂ p) (σ : F →+* ℂ)
    {L₁ L₂ : PeriodPair} (hL₁ : period_pair_matches_invariants (W₁.map σ) L₁) (hL₂ : period_pair_matches_invariants (W₂.map σ) L₂)
    {α : ℂ} (hα : α ∈ cocycle_hom_subgroup L₁ L₂) (hα0 : α ≠ 0) (preservation : has_complex_multiplication W₁ σ)
    (h_det_norm_lower_bound : galois_equivariant_torsion_embedding W₁ p) : weierstrass_curves_analytically_isogenous W₁ W₂ := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨β₀, hβ₀, h_beta_nonzero, hgen⟩ := homomorphism_space_is_cyclic (preservation L₁ hL₁) hα hα0
  have hfix : ∀ (W : WeierstrassCurve F) (τ : ℂ ≃+* ℂ), (τ : ℂ →+* ℂ).comp σ = σ →
      (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := fun W τ hτ ↦ by
    rw [WeierstrassCurve.map_map, hτ]
  have bounded_dep_constant : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ β₀ = β₀ ∨ τ β₀ = -β₀ := by
    intro τ hτ
    have hτ' : ((τ.symm : ℂ ≃+* ℂ) : ℂ →+* ℂ).comp σ = σ := by
      ext x
      have := RingHom.congr_fun hτ x
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom] at this ⊢
      rw [RingEquiv.symm_apply_eq]
      exact this.symm
    obtain ⟨m, hm⟩ := hgen (τ β₀)
      (galois_preserves_lattice_membership_valuation_height_bounds_5 τ hF (hfix W₁ τ hτ) (hfix W₂ τ hτ) hL₁ hL₂ hβ₀)
    obtain ⟨m', hm'⟩ := hgen (τ.symm β₀)
      (galois_preserves_lattice_membership_valuation_height_bounds_5 τ.symm hF (hfix W₁ τ.symm hτ') (hfix W₂ τ.symm hτ') hL₁ hL₂ hβ₀)
    have e := congrArg τ.symm hm
    rw [RingEquiv.symm_apply_apply, map_mul, map_intCast, hm'] at e
    have h1 : ((m * m' : ℤ) : ℂ) = 1 :=
      mul_right_cancel₀ h_beta_nonzero (by push_cast; linear_combination (-1 : ℂ) * e)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (by exact_mod_cast h1 : m * m' = 1) with rfl | rfl
    · left
      simpa using hm
    · right
      simpa using hm
  obtain ⟨e₁, e₂, he₁, he₂, hcon⟩ := weierstrass_torsion_isomorphism_compat hU hF W₁ W₂ hΔ₁ delta_ne_zero σ hp hcong
  obtain ⟨Ψ, hΨ⟩ := weierstrass_lattice_hom_induced_by_scalar hF hL₁ hL₂ hβ₀
  have hu0 : torsion_embedding_matrix e₁ e₂ Ψ ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := hgen _ ((weierstrass_sigma_vanishing_iff_rational hF hL₁ hL₂ he₁ hΨ).1
      ((pairing_vanishes_iff_each_zero he₂ Ψ).1 h0))
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have e : β₀ = (n * p) * β₀ := by
      rw [show (n : ℂ) * p * β₀ = n * β₀ * p by ring, ← hn, div_mul_cancel₀ _ hp0]
    have h1 : (((p : ℤ) * n : ℤ) : ℂ) = 1 :=
      mul_right_cancel₀ h_beta_nonzero (by push_cast; linear_combination (-1 : ℂ) * e)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (by exact_mod_cast h1 : (p : ℤ) * n = 1) with h | h
      <;> omega
  have hrel : ∀ (τ : ℂ ≃+* ℂ) (hτ : (τ : ℂ →+* ℂ).comp σ = σ),
      (τ β₀ = β₀ → torsion_embedding_matrix e₁ e₂ Ψ * torsion_embedding_matrix e₁ e₁ (point_map_of_curve_eq (τ : ℂ →+* ℂ)
        (hfix W₁ τ hτ)) = torsion_embedding_matrix e₁ e₁ (point_map_of_curve_eq (τ : ℂ →+* ℂ) (hfix W₁ τ hτ)) *
          torsion_embedding_matrix e₁ e₂ Ψ) ∧
      (τ β₀ = -β₀ → -torsion_embedding_matrix e₁ e₂ Ψ * torsion_embedding_matrix e₁ e₁ (point_map_of_curve_eq (τ : ℂ →+* ℂ)
        (hfix W₁ τ hτ)) = torsion_embedding_matrix e₁ e₁ (point_map_of_curve_eq (τ : ℂ →+* ℂ) (hfix W₁ τ hτ)) *
          torsion_embedding_matrix e₁ e₂ Ψ) := by
    intro τ hτ
    have h_bound_43 := hcon τ (hfix W₁ τ hτ) (hfix W₂ τ hτ) hτ
    constructor
    · intro h
      have injectivity_proof : ∀ z, Ψ (weierstrass_point_map (W₁.map σ) L₁ z) = weierstrass_point_map (W₂.map σ) L₂ (τ β₀ * z) :=
        fun z ↦ by rw [h]; exact hΨ z
      exact weil_pairing_compatibility_under_automorphism hF τ (hfix W₁ τ hτ) (hfix W₂ τ hτ) hL₁ hL₂ he₁ he₂ h_bound_43 hβ₀ hΨ injectivity_proof
    · intro h
      have injectivity_proof : ∀ z, (-Ψ) (weierstrass_point_map (W₁.map σ) L₁ z) =
          weierstrass_point_map (W₂.map σ) L₂ (τ β₀ * z) := fun z ↦ by
        rw [h, AddMonoidHom.neg_apply, hΨ, neg_mul]
        exact (map_neg (add_monoid_hom_to_points hF hL₂) (β₀ * z)).symm
      have := weil_pairing_compatibility_under_automorphism hF τ (hfix W₁ τ hτ) (hfix W₂ τ hτ) hL₁ hL₂ he₁ he₂ h_bound_43 hβ₀ hΨ injectivity_proof
      rwa [matrix_negation he₂] at this
  obtain ⟨e, he, h_torsion_action⟩ := weierstrass_curve_torsion_SL2_action hU hF W₁ hΔ₁ σ hp h_det_norm_lower_bound
  have hQP :
      torsion_embedding_matrix e₁ e (AddMonoidHom.id _) * torsion_embedding_matrix e e₁ (AddMonoidHom.id _) = 1 := by
    rw [← pairing_composition_multiplicative he₁ he]
    exact matrix_from_point_homomorphism he _ 1 fun v ↦ by simp
  have hcomm : ∀ g : SL(2, ZMod p), Commute (torsion_embedding_matrix e₁ e₂ Ψ)
      ((torsion_embedding_matrix e e₁ (AddMonoidHom.id _) * (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *
        torsion_embedding_matrix e₁ e (AddMonoidHom.id _)) ^ 2) := by
    intro g
    obtain ⟨τ, tau_le_bound, h_tau_fixes_map, hact⟩ := h_torsion_action g
    have hR : torsion_embedding_matrix e₁ e₁ (point_map_of_curve_eq (τ : ℂ →+* ℂ) (hfix W₁ τ h_tau_fixes_map)) =
        torsion_embedding_matrix e e₁ (AddMonoidHom.id _) * (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *
          torsion_embedding_matrix e₁ e (AddMonoidHom.id _) := by
      have h1 : point_map_of_curve_eq (τ : ℂ →+* ℂ) (hfix W₁ τ h_tau_fixes_map) = (AddMonoidHom.id _).comp
          ((point_map_of_curve_eq (τ : ℂ →+* ℂ) tau_le_bound).comp (AddMonoidHom.id _)) := rfl
      rw [h1, pairing_composition_multiplicative he he₁, pairing_composition_multiplicative he he,
        matrix_from_point_homomorphism he _ _ hact, Matrix.mul_assoc]
    rw [← hR]
    set R := torsion_embedding_matrix e₁ e₁ (point_map_of_curve_eq (τ : ℂ →+* ℂ) (hfix W₁ τ h_tau_fixes_map))
    set u := torsion_embedding_matrix e₁ e₂ Ψ
    change u * R ^ 2 = R ^ 2 * u
    rcases bounded_dep_constant τ h_tau_fixes_map with h | h
    · have h' := (hrel τ h_tau_fixes_map).1 h
      rw [sq, ← mul_assoc, h', mul_assoc, h', mul_assoc]
    · have h' : u * R = -(R * u) := by rw [← (hrel τ h_tau_fixes_map).2 h, neg_mul, neg_neg]
      calc u * R ^ 2 = u * R * R := by rw [sq, mul_assoc]
        _ = -(R * u) * R := by rw [h']
        _ = -(R * (u * R)) := by rw [neg_mul, mul_assoc]
        _ = -(R * -(R * u)) := by rw [h']
        _ = R ^ 2 * u := by rw [mul_neg, neg_neg, sq, mul_assoc]
  obtain ⟨c, hc⟩ := scalar_matrix_from_SL2_commutation hp2 hQP hcomm
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hu0 (by rw [hc, zero_smul])
  have h_pow_le_pow_7 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd two_pos hd
    omega
  have h_tau_fixes_beta : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ β₀ = β₀ := by
    intro τ hτ
    rcases bounded_dep_constant τ hτ with h | h
    · exact h
    exfalso
    have h2 := (hrel τ hτ).2 h
    set R := torsion_embedding_matrix e₁ e₁ (point_map_of_curve_eq (τ : ℂ →+* ℂ) (hfix W₁ τ hτ))
    rw [hc, neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at h2
    have mul_bound : (2 * c) • R = 0 := by
      rw [mul_smul, two_smul]
      nth_rw 1 [← h2]
      exact neg_add_cancel _
    have r_nonneg : R = 0 := (smul_eq_zero.1 mul_bound).resolve_left (mul_ne_zero h_pow_le_pow_7 hc0)
    have existence_of_differentiable_determinant_function := (pairing_vanishes_iff_each_zero he₁ _).1 r_nonneg (Pi.single 0 1)
    have existence_special_eigenvector : e₁ (Pi.single 0 1) = e₁ 0 := by
      rw [map_zero]
      exact point_map_injective_valuation_height_bounds_5_3 (τ : ℂ →+* ℂ) (hfix W₁ τ hτ) (by rw [existence_of_differentiable_determinant_function, map_zero])
    have := congrFun (he₁.1 existence_special_eigenvector) 0
    simp at this
  have halg := schanuel_conjecture_lattice_algebraicity_valuation_height_bounds_5_2 hU hF F W₁ W₂ σ β₀ hΔ₁ delta_ne_zero ⟨L₁, L₂, hL₁, hL₂, hβ₀⟩
  obtain ⟨a, ha⟩ := RingHom.mem_range.1 (algebraic_fixed_point_in_range σ halg h_tau_fixes_beta)
  refine ⟨σ, L₁, L₂, a, hL₁, hL₂, ?_, ?_⟩
  · rintro rfl
    exact h_beta_nonzero (by rw [← ha, map_zero])
  · rw [ha]
    exact hβ₀

end valuation_height_bounds_4
