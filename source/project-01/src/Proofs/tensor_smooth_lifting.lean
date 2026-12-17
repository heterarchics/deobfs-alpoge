module
public import Proofs.localization_transfer

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_ring_division_transfer

open bounded_height_framework_2.graded_localization_algebra TensorProduct

theorem tensor_equiv_implies_smooth_lifting_valuation_ring_division_transfer_3 : tensor_equiv_implies_smooth_lifting_valuation_ring_division_transfer_2 := by
  intro hloc A B K ι _ _ _ _ _ _ _ M _ y
  refine ⟨fun c _ ↦ ?_, fun L _ _ _ _ hreg a c ↦ ?_, fun L _ c x e he ↦ ?_⟩
  · exact Algebra.Smooth.of_equiv (hloc A B K ι M y c).choose
  · obtain ⟨f, hf⟩ := hloc A B K ι M y c
    let g : L ⊗[B] fin2_decompose B y c ≃ₐ[B] L ⊗[A] fin2_decompose A y c :=
      (Algebra.TensorProduct.congr AlgEquiv.refl f.symm).trans
        (Algebra.TensorProduct.cancelBaseChange A B B L _)
    have h_ratio_in_oval : f.symm ⟨_, div_x_b_mem_fractional_ideal y a c⟩ = (1 : B) ⊗ₜ ⟨_, div_x_b_mem_fractional_ideal y a c⟩ := by
      rw [AlgEquiv.symm_apply_eq]
      exact Subtype.ext (hf ⟨_, div_x_b_mem_fractional_ideal y a c⟩).symm
    have hg : g.symm ((1 : L) ⊗ₜ ⟨_, div_x_b_mem_fractional_ideal y a c⟩) =
        (1 : L) ⊗ₜ[B] (⟨_, div_x_b_mem_fractional_ideal y a c⟩ : fin2_decompose B y c) := by
      rw [AlgEquiv.symm_apply_eq]
      simp [g, h_ratio_in_oval]
    rw [← hg, ← MulEquivClass.map_nonZeroDivisors g.symm]
    exact Submonoid.mem_map_of_mem _ (hreg a c)
  · obtain ⟨f, -⟩ := hloc A B K ι M y c
    let : Algebra A L := (x.comp (algebraMap A B)).toAlgebra
    let xA : B →ₐ[A] L := { x with commutes' := fun _ ↦ rfl }
    let eA : fin2_decompose A y c →ₐ[A] L := { e with commutes' := he }
    refine ⟨(Algebra.TensorProduct.productMap xA eA).toRingHom.comp f.symm.toRingHom,
      fun b ↦ ?_⟩
    simp [Algebra.TensorProduct.algebraMap_apply, xA, eA]

end bounded_height_framework_2.gaussian_theta_transformations.valuation_ring_division_transfer
