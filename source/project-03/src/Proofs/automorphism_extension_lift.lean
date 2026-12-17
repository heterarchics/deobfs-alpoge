module
public import Proofs.galois_descent_chain
import Mathlib.FieldTheory.LinearDisjoint

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open scoped TensorProduct

private theorem extend_automorphism {K L E E' : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E')
    (hsq : φ.comp (algebraMap K E) = (algebraMap L E').comp (algebraMap K L))
    (hli : ∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (φ ∘ x))
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) = ⊤)
    (γ : L ≃ₐ[K] L) : ∃ Γ : E' ≃+* E', (∀ x, Γ (φ x) = φ x) ∧
      ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a) := by
  let _ : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L E' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let φK : E →ₐ[K] E' := { φ with commutes' := fun r => RingHom.congr_fun hsq r }
  let A := φK.fieldRange
  let matrix_dim := Module.Basis.ofVectorSpace K E
  let index_map_fin2_to_fin7 : Module.Basis _ K A := matrix_dim.map (AlgEquiv.ofInjectiveField φK).toLinearEquiv
  have hab : ∀ i, A.val (index_map_fin2_to_fin7 i) = φ (matrix_dim i) := fun i => rfl
  have h_linear_map_3 : LinearIndependent L (φ ∘ matrix_dim) := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    have h := hli s.card (matrix_dim ∘ Subtype.val ∘ s.equivFin.symm)
      (matrix_dim.linearIndependent.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))
    exact (linearIndependent_equiv s.equivFin.symm).1 h
  have hdis : A.LinearDisjoint L := by
    refine IntermediateField.LinearDisjoint.of_basis_left index_map_fin2_to_fin7 ?_
    convert h_linear_map_3 using 1
    exact funext hab
  let liftability_property_galois_lattice_torsion := (IsScalarTower.toAlgHom K L E').fieldRange
  have spectral_diophantine_witness : FiniteDimensional K liftability_property_galois_lattice_torsion :=
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K L E')).toLinearEquiv.finiteDimensional
  have a_sup_morphism_eq_top : A ⊔ liftability_property_galois_lattice_torsion = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) :=
      nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat ▸ Subfield.mem_top y
    refine (Subfield.closure_le (t := (A ⊔ liftability_property_galois_lattice_torsion).toSubfield)).2 ?_ hy
    rintro y (⟨a, rfl⟩ | ⟨x, rfl⟩)
    · exact (le_sup_right : liftability_property_galois_lattice_torsion ≤ A ⊔ liftability_property_galois_lattice_torsion) ⟨a, rfl⟩
    · exact (le_sup_left : A ≤ A ⊔ liftability_property_galois_lattice_torsion) ⟨x, rfl⟩
  have hsup : A.toSubalgebra ⊔ (IsScalarTower.toAlgHom K L E').range = ⊤ := by
    rw [← AlgHom.fieldRange_toSubalgebra, ← IntermediateField.sup_toSubalgebra_of_isAlgebraic_right,
      a_sup_morphism_eq_top, IntermediateField.top_toSubalgebra]
  let Φ := hdis.mulMapLeftOfSupEqTop hsup
  have hΦ : ∀ (u : A.toSubalgebra) (v : (IsScalarTower.toAlgHom K L E').range),
      Φ (u ⊗ₜ[K] v) = (u : E') * v := fun _ _ => rfl
  let eL := AlgEquiv.ofInjective (IsScalarTower.toAlgHom K L E') (algebraMap L E').injective
  let e_comp := eL.symm.trans (γ.trans eL)
  let T := Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[K] A) e_comp
  refine ⟨Φ.symm.toRingEquiv.trans (T.toRingEquiv.trans Φ.toRingEquiv), fun x => ?_, fun a => ?_⟩
  · have h1 : Φ.symm (φ x) =
        (⟨φ x, x, rfl⟩ : A) ⊗ₜ[K] (1 : (IsScalarTower.toAlgHom K L E').range) := by
      rw [AlgEquiv.symm_apply_eq, hΦ]
      simp
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv, h1]
    simp only [T, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    rw [hΦ]
    simp
  · have h1 : Φ.symm (algebraMap L E' a) = (1 : A) ⊗ₜ[K] eL a := by
      rw [AlgEquiv.symm_apply_eq, hΦ]
      simp only [OneMemClass.coe_one, one_mul]
      rfl
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv, h1]
    simp only [T, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    rw [hΦ]
    simp [e_comp, eL]
    rfl


theorem extension_lift_property_holds : extension_lift_property := by
  intro K L E E' _ _ _ _ _ _ _ _ φ h γ
  obtain ⟨hsq, hli, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := h
  refine extend_automorphism φ hsq ?_ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat γ
  intro n x hx
  have e1 : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
  have e2 : (algebraMap L E').toAlgebra = ‹Algebra L E'› := Algebra.algebra_ext _ _ fun _ => rfl
  have h := hli n x
  rw [e1, e2] at h
  exact h hx

end bounded_height_framework.gaussian_theta_transformations
