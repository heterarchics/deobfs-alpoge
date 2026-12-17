import Proofs.diophantine_parametrization

namespace abelian_variety_computability.torque_structure

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial valuation_height_bounds_3.derivation_height_main

theorem polynomial_parametrization_to_main_existence_chain : chain_to_opaque_conclusion := by
  intro ext embeds h_witt_vector_5 torsor_construction K _ G
  obtain ⟨r, n, ρ, T, X, ψ, hρ, eventually_near_zero_2, hψ⟩ := ext K G
  obtain ⟨r', n', ρ', T', φ, o, e, ω, h, h_one_le_rho, hφ, h0, hΛ, norm_bound_exp⟩ := embeds K r (Fin n) ρ hρ T eventually_near_zero_2 G.t X
  obtain ⟨H, span, closed, hH⟩ := h_witt_vector_5 K r' (Fin n') ρ' h_one_le_rho T' o e h0 ω h hΛ norm_bound_exp
  let ψ' : ∀ (R : Type) [CommRing R] [Algebra K R],
      T'.tree_truncation_data R ≃+ Additive (Over.mk (spec_map_of_ring_hom_abelian_variety_computability (algebraMap K R)) ⟶ G.X) := fun R _ _ => (φ R).symm.trans (ψ R)
  have hψ' : ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T'.tree_truncation_data R),
      (ψ' S (T'.map f P)).toMul.left = spec_map_of_ring_hom_abelian_variety_computability (f : R →+* S) ≫ (ψ' R P).toMul.left := by
    intro R S _ _ _ _ f P
    obtain ⟨Q, rfl⟩ := (φ R).surjective P
    simp only [ψ', AddEquiv.trans_apply]
    rw [← hφ, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    exact hψ R S f Q
  obtain ⟨⟨c, hc, hypothesis_name⟩, h_k_g_snd⟩ := torsor_construction K G r' (Fin n') ρ' T' ψ' hψ'
  obtain ⟨eL, h_cast_ne_zero⟩ := hH hypothesis_bundle_discriminant_height_main
  refine ⟨r', n', c, ρ', ω, H, (ψ' hypothesis_bundle_discriminant_height_main).symm.trans eL, h_one_le_rho, span, closed,
    fun o => (hΛ o).trans (hc o).symm, fun P y => ?_, fun X hX => ?_⟩
  · rw [AddEquiv.trans_apply, h_cast_ne_zero, hypothesis_name, AddEquiv.apply_symm_apply]
    rfl
  · obtain ⟨n'', σ, h_total_coeff_4, hσ⟩ := h_k_g_snd X hX
    refine ⟨n'', σ, h_total_coeff_4, fun P => ?_⟩
    have hQ := (h_cast_ne_zero ((ψ' hypothesis_bundle_discriminant_height_main).symm (.ofMul P)) _).1
      ⟨(eL ((ψ' hypothesis_bundle_discriminant_height_main).symm (.ofMul P))).1.rep_nonzero, (eL ((ψ' hypothesis_bundle_discriminant_height_main).symm (.ofMul P))).1.mk_rep⟩
    have key := hσ _ _ hQ
    rw [AddEquiv.apply_symm_apply] at key
    exact key

end abelian_variety_computability.torque_structure
