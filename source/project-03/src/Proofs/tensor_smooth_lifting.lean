module
public import Proofs.localization_transfer

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open bounded_height_framework.graded_localization_algebra TensorProduct

theorem tensor_equiv_implies_smooth_lifting_valuation_ring_division_transfer_3 : tensor_equiv_implies_smooth_lifting_valuation_ring_division_transfer_2 := by
  intro hloc A B K ι _ _ _ _ _ _ _ M _ y
  refine ⟨fun c _ ↦ ?_, fun L _ _ _ _ hreg a c ↦ ?_, fun L _ c x e he ↦ ?_⟩
  · exact Algebra.Smooth.of_equiv (hloc A B K ι M y c).choose
  · obtain ⟨f, hf⟩ := hloc A B K ι M y c
    let g : L ⊗[B] adjoin_subalgebra B y c ≃ₐ[B] L ⊗[A] adjoin_subalgebra A y c :=
      (Algebra.TensorProduct.congr AlgEquiv.refl f.symm).trans
        (Algebra.TensorProduct.cancelBaseChange A B B L _)
    have h_ratio_in_oval : f.symm ⟨_, ratio_in_valuation_ring_graded_localization_algebra y a c⟩ = (1 : B) ⊗ₜ ⟨_, ratio_in_valuation_ring_graded_localization_algebra y a c⟩ := by
      rw [AlgEquiv.symm_apply_eq]
      exact Subtype.ext (hf ⟨_, ratio_in_valuation_ring_graded_localization_algebra y a c⟩).symm
    have hg : g.symm ((1 : L) ⊗ₜ ⟨_, ratio_in_valuation_ring_graded_localization_algebra y a c⟩) =
        (1 : L) ⊗ₜ[B] (⟨_, ratio_in_valuation_ring_graded_localization_algebra y a c⟩ : adjoin_subalgebra B y c) := by
      rw [AlgEquiv.symm_apply_eq]
      simp [g, h_ratio_in_oval]
    rw [← hg, ← MulEquivClass.map_nonZeroDivisors g.symm]
    exact Submonoid.mem_map_of_mem _ (hreg a c)
  · obtain ⟨f, -⟩ := hloc A B K ι M y c
    let : Algebra A L := (x.comp (algebraMap A B)).toAlgebra
    let xA : B →ₐ[A] L := { x with commutes' := fun _ ↦ rfl }
    let eA : adjoin_subalgebra A y c →ₐ[A] L := { e with commutes' := he }
    refine ⟨(Algebra.TensorProduct.productMap xA eA).toRingHom.comp f.symm.toRingHom,
      fun b ↦ ?_⟩
    simp [Algebra.TensorProduct.algebraMap_apply, xA, eA]

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
