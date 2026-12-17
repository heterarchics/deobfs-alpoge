import Proofs.prime_difference_implication
import Proofs.fg_preserved_group_iso

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial valuation_height_bounds_3.derivation_height_main implies_opaque_from_opaque
  implies_opaque_via_namespace

namespace torsion_and_empty_locus

theorem empty_locus_property {k : Type} [Field k] {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) k}
    {ω : gluing_data_structure_derivation_height_main ρ} (G : ω.group_structure_data) (hΛ : ∀ b, ω.Λ b = ∅) : G.valuation_transfer_property_derivation_height_main_3 := by
  refine ⟨∅, fun L _ _ O _ n P x y _ hx _ _ => ?_⟩
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (x l)) Finset.univ_nonempty
  have hxb : x b ≠ 0 := by
    intro h0
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
    have h1 := hb l (Finset.mem_univ _)
    rw [h0, map_zero, le_zero_iff, map_eq_zero] at h1
    exact hl h1
  refine ⟨b, hΛ b, hxb, fun l => ?_⟩
  rw [← O.valuation_le_one_iff, div_eq_mul_inv, map_mul, map_inv₀]
  calc O.valuation (x l) * (O.valuation (x b))⁻¹ ≤ O.valuation (x b) * (O.valuation (x b))⁻¹ :=
        mul_le_mul_left (hb l (Finset.mem_univ _)) _
    _ = 1 := mul_inv_cancel₀ ((map_ne_zero _).2 hxb)

theorem torsion_preservation_under_iso {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) {Γ Γ₀ : Subgroup M}
    (h : ∀ Q ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ Q ^ n ∈ Γ₀) :
    ∀ v ∈ Γ.toAddSubgroup.map f.toAddMonoidHom, ∃ n : ℕ, n ≠ 0 ∧ n • v ∈ Γ₀.toAddSubgroup.map f.toAddMonoidHom := by
  rintro _ ⟨Q, hQ, rfl⟩
  obtain ⟨n, hn, h_intro_59⟩ := h (Additive.toMul Q) hQ
  refine ⟨n, hn, ⟨.ofMul (Additive.toMul Q ^ n), h_intro_59, ?_⟩⟩
  change f (.ofMul (Additive.toMul Q ^ n)) = n • f Q
  rw [ofMul_pow, ofMul_toMul, map_nsmul]

end torsion_and_empty_locus

open torsion_and_empty_locus in
theorem main_result_173 : torsion_and_empty_locus := by
  intro torsor_construction model_bounded_2 cut presentation convolution_shift_identity_witt_vector_measure K _ A X hX Γ Γ₀ h_gamma gauss_valuation_on_polynomials
  obtain ⟨m, ⟨c⟩⟩ := torsor_construction K A
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (map_ne_zero_2 c)
  obtain ⟨n', σ, h_total_coeff_4, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := existence_of_polynomial_model model_bounded_2 presentation c
  haveI : IsAlgClosure K hypothesis_bundle_discriminant_height_main := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := convolution_shift_identity_witt_vector_measure K r (Fin n) (Fin n') ρ hρ ω G span closed (empty_locus_property G hΛ) hypothesis_bundle_discriminant_height_main
    (fun i => map (algebraMap K hypothesis_bundle_discriminant_height_main) (σ i)) (fun i => (h_total_coeff_4 i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map f.toAddMonoidHom) (Γ₀.toAddSubgroup.map f.toAddMonoidHom) (fg_preserved_under_group_iso f h_gamma)
    (torsion_preservation_under_iso f gauss_valuation_on_polynomials)
  classical
  refine ⟨s.image fun a => ((f.symm a.1).toMul, preimage_indices f a.2), fun P => ?_⟩
  have on : (f (.ofMul P)).is_pull_family (fun i => map (algebraMap K hypothesis_bundle_discriminant_height_main) (σ i)) ↔ Set.range P.left ⊆ X := by
    rw [← membership_iff_range_subset hf hσ P]
    simp only [gluing_data_structure_derivation_height_main.pointed_stalk_hom.is_pull_family, aeval_map_algebraMap]
  have mem : f (.ofMul P) ∈ Γ.toAddSubgroup.map f.toAddMonoidHom ↔ P ∈ Γ := by
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
    rfl
  rw [← mem, ← on, hs]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, (coset_membership_equiv f a P).2 h⟩
  · rintro ⟨_, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha, (coset_membership_equiv f a P).1 h⟩

namespace torque_structure

open torsion_and_empty_locus in
theorem main_result_173 : torsion_and_empty_locus := by
  intro ext embeds h_witt_vector_5 torsor_construction sat convolution_shift_identity_witt_vector_measure K _ G X hX Γ Γ₀ h_gamma gauss_valuation_on_polynomials
  obtain ⟨r, n, ρ, T, E, ψ, hρ, eventually_near_zero_2, hψ⟩ := ext K G
  obtain ⟨r', n', ρ', T', φ, o, e, ω, h, h_one_le_rho, hφ, h0, hΛ, norm_bound_exp⟩ := embeds K r (Fin n) ρ hρ T eventually_near_zero_2 G.t E
  obtain ⟨H, span, closed, hH⟩ := h_witt_vector_5 K r' (Fin n') ρ' h_one_le_rho T' o e h0 ω h hΛ norm_bound_exp
  have countable_intersection_nonempty : H.valuation_transfer_property_derivation_height_main_3 :=
    sat K r (Fin n) ρ hρ T eventually_near_zero_2 G.t E r' (Fin n') ρ' h_one_le_rho T' φ hφ ω H hΛ hH
  let ψ' : ∀ (R : Type) [CommRing R] [Algebra K R],
      T'.tree_truncation_data R ≃+ Additive (Over.mk (spec_map_of_ring_hom_abelian_variety_computability (algebraMap K R)) ⟶ G.X) := fun R _ _ => (φ R).symm.trans (ψ R)
  have hψ' : ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T'.tree_truncation_data R),
      (ψ' S (T'.map f P)).toMul.left = spec_map_of_ring_hom_abelian_variety_computability (f : R →+* S) ≫ (ψ' R P).toMul.left := by
    intro R S _ _ _ _ f P
    obtain ⟨Q, rfl⟩ := (φ R).surjective P
    simp only [ψ', AddEquiv.trans_apply]
    rw [← hφ, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    exact hψ R S f Q
  obtain ⟨-, h_k_g_snd⟩ := torsor_construction K G r' (Fin n') ρ' T' ψ' hψ'
  obtain ⟨eL, h_cast_ne_zero⟩ := hH hypothesis_bundle_discriminant_height_main
  let f : Additive G.pointed_stalk_hom ≃+ H.pointed_stalk_hom hypothesis_bundle_discriminant_height_main := (ψ' hypothesis_bundle_discriminant_height_main).symm.trans eL
  obtain ⟨n'', σ, h_total_coeff_4, hσ⟩ := h_k_g_snd X hX
  have on : ∀ P : G.pointed_stalk_hom, (f (.ofMul P)).is_pull_family (fun i => map (algebraMap K hypothesis_bundle_discriminant_height_main) (σ i)) ↔
      Set.range P.left ⊆ X := by
    intro P
    have hQ := (h_cast_ne_zero ((ψ' hypothesis_bundle_discriminant_height_main).symm (.ofMul P)) _).1
      ⟨(eL ((ψ' hypothesis_bundle_discriminant_height_main).symm (.ofMul P))).1.rep_nonzero, (eL ((ψ' hypothesis_bundle_discriminant_height_main).symm (.ofMul P))).1.mk_rep⟩
    have key := hσ _ _ hQ
    rw [AddEquiv.apply_symm_apply, toMul_ofMul] at key
    rw [key]
    simp only [f, AddEquiv.trans_apply, gluing_data_structure_derivation_height_main.pointed_stalk_hom.is_pull_family, aeval_map_algebraMap]
  haveI : IsAlgClosure K hypothesis_bundle_discriminant_height_main := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := convolution_shift_identity_witt_vector_measure K r' (Fin n') (Fin n'') ρ' h_one_le_rho ω H span closed countable_intersection_nonempty hypothesis_bundle_discriminant_height_main
    (fun i => map (algebraMap K hypothesis_bundle_discriminant_height_main) (σ i)) (fun i => (h_total_coeff_4 i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map f.toAddMonoidHom) (Γ₀.toAddSubgroup.map f.toAddMonoidHom) (fg_preserved_under_group_iso f h_gamma)
    (torsion_preservation_under_iso f gauss_valuation_on_polynomials)
  classical
  refine ⟨s.image fun a => ((f.symm a.1).toMul, preimage_indices f a.2), fun P => ?_⟩
  have mem : f (.ofMul P) ∈ Γ.toAddSubgroup.map f.toAddMonoidHom ↔ P ∈ Γ := by
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
    rfl
  rw [← mem, ← on, hs]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, (coset_membership_equiv f a P).2 h⟩
  · rintro ⟨_, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha, (coset_membership_equiv f a P).1 h⟩

theorem main_result_257 : single_implication_to_special_subvariety := by
  intro convolution_shift_identity_witt_vector_measure K _ G X hX
  letI : IsCommMonObj G.X := G.comm
  obtain ⟨s, hs⟩ := convolution_shift_identity_witt_vector_measure K G X hX (CommGroup.torsion G.pointed_stalk_hom) ⊥
    ⟨∅, by rw [Finset.coe_empty, Subgroup.closure_empty]⟩ fun Q (hQ : IsOfFinOrder Q) =>
      ⟨orderOf Q, hQ.orderOf_pos.ne', by rw [pow_orderOf_eq_one]; exact Subgroup.one_mem _⟩
  exact ⟨s, hs⟩

end torque_structure
end abelian_variety_computability
