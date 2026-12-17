import Proofs.diophantine_parametrization
import Proofs.fg_preserved_group_iso

namespace abelian_variety_computability.torque_structure

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial valuation_height_bounds_3.derivation_height_main
  abelian_variety_computability.implies_opaque_from_opaque abelian_variety_computability.implies_opaque_via_namespace

theorem fg_preserved_under_group_iso_alias : implies_opaque_via_namespace := by
  intro diophantine_approximation_statement_diophantine_geometry_main_3 convolution_shift_identity_witt_vector_measure K _ G X hX Γ hΓ
  obtain ⟨r, n, c, ρ, ω, H, e, hρ, span, closed, -, -, h_k_g_snd⟩ := diophantine_approximation_statement_diophantine_geometry_main_3 K G
  obtain ⟨n', σ, h_total_coeff_4, hσ⟩ := h_k_g_snd X hX
  haveI : IsAlgClosure K hypothesis_bundle_discriminant_height_main := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := convolution_shift_identity_witt_vector_measure K r (Fin n) (Fin n') ρ hρ ω H span closed trivial hypothesis_bundle_discriminant_height_main
    (fun i => map (algebraMap K hypothesis_bundle_discriminant_height_main) (σ i)) (fun i => (h_total_coeff_4 i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map e.toAddMonoidHom) (fg_preserved_under_group_iso e hΓ)
  classical
  refine ⟨s.image fun a => ((e.symm a.1).toMul, preimage_indices e a.2), fun P => ?_⟩
  have on : (e (.ofMul P)).is_pull_family (fun i => map (algebraMap K hypothesis_bundle_discriminant_height_main) (σ i)) ↔ Set.range P.left ⊆ X := by
    rw [hσ P]
    simp only [gluing_data_structure_derivation_height_main.pointed_stalk_hom.is_pull_family, aeval_map_algebraMap]
  have mem : e (.ofMul P) ∈ Γ.toAddSubgroup.map e.toAddMonoidHom ↔ P ∈ Γ := by
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
    rfl
  rw [← mem, ← on, hs]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, (coset_membership_equiv e a P).2 h⟩
  · rintro ⟨_, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha, (coset_membership_equiv e a P).1 h⟩

end abelian_variety_computability.torque_structure
