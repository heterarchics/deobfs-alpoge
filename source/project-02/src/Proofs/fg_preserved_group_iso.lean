import Proofs.additive_subgroup_transfer

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial valuation_height_bounds_3.derivation_height_main implies_opaque_from_opaque

namespace implies_opaque_via_namespace

theorem coset_membership_equiv {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) (a : N × AddSubgroup N)
    (P : M) : (f.symm a.1).toMul⁻¹ * P ∈ preimage_indices f a.2 ↔ f (.ofMul P) - a.1 ∈ a.2 := by
  rw [mem_preimage_iff_x, ofMul_mul, ofMul_inv, ofMul_toMul, map_add, map_neg, f.apply_symm_apply, neg_add_eq_sub]

theorem fg_preserved_under_group_iso {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) {Γ : Subgroup M} (hΓ : Γ.FG) :
    (Γ.toAddSubgroup.map f.toAddMonoidHom).FG := by
  obtain ⟨S, hS⟩ := (Subgroup.fg_iff_add_fg Γ).1 hΓ
  classical
  exact ⟨S.image f, by rw [Finset.coe_image, ← hS, AddMonoidHom.map_closure]; rfl⟩

end implies_opaque_via_namespace

open implies_opaque_via_namespace in
theorem fg_preserved_under_group_iso_alias : implies_opaque_via_namespace := by
  intro torsor_construction model_bounded_2 cut presentation projective K _ A X hX Γ hΓ
  obtain ⟨m, ⟨c⟩⟩ := torsor_construction K A
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (map_ne_zero_2 c)
  obtain ⟨n', σ, h_total_coeff_4, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := existence_of_polynomial_model model_bounded_2 presentation c
  haveI : IsAlgClosure K hypothesis_bundle_discriminant_height_main := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := projective K r (Fin n) (Fin n') ρ hρ ω G span closed hΛ hypothesis_bundle_discriminant_height_main
    (fun i => map (algebraMap K hypothesis_bundle_discriminant_height_main) (σ i)) (fun i => (h_total_coeff_4 i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map f.toAddMonoidHom) (fg_preserved_under_group_iso f hΓ)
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

end abelian_variety_computability
