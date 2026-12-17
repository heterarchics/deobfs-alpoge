import Mathlib
import Proofs.derivation_extension_norms

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.G.formally_etale_derivation_extension

open KaehlerDifferential

theorem formally_unramified_derivation_uniqueness (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.FormallyUnramified A B] (D₁ D₂ : Derivation R B B)
    (h : ∀ a : A, D₁ (algebraMap A B a) = D₂ (algebraMap A B a)) : D₁ = D₂ := by
  let E : Derivation A B B :=
    { toFun := fun x => D₁ x - D₂ x
      map_add' := fun x y => by simp only [map_add]; abel
      map_smul' := fun a x => by
        simp only [Algebra.smul_def, RingHom.id_apply, Derivation.leibniz, h a]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        ring
      map_one_eq_zero' := by simp
      leibniz' := fun x y => by
        simp only [Derivation.leibniz, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk]
        ring }
  ext x
  have hE : E x = 0 := by
    rw [← Derivation.liftKaehlerDifferential_comp_D E x, Subsingleton.elim (D A B x) 0, map_zero]
  exact sub_eq_zero.mp hE

theorem formally_etale_derivation_extension_2 (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.FormallyEtale A B] (D : Derivation R A A) :
    ∃ D' : Derivation R B B, ∀ a : A, D' (algebraMap A B a) = algebraMap A B (D a) := by
  let f : Ω[A⁄R] →ₗ[A] B := Algebra.linearMap A B ∘ₗ D.liftKaehlerDifferential
  let g : Ω[B⁄R] →ₗ[B] B :=
    f.liftBaseChange B ∘ₗ (tensorKaehlerEquivOfFormallyEtale R A B).symm.toLinearMap
  refine ⟨g.compDer (KaehlerDifferential.D R B), fun a => ?_⟩
  simp [g, f, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

theorem formally_etale_derivation_extension_unique (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.FormallyEtale A B] (D : Derivation R A A) :
    ∃! D' : Derivation R B B, ∀ a : A, D' (algebraMap A B a) = algebraMap A B (D a) := by
  obtain ⟨D', hD'⟩ := formally_etale_derivation_extension_2 R A B D
  exact ⟨D', hD', fun D'' h'' =>
    formally_unramified_derivation_uniqueness R A B D'' D' fun a => by rw [h'', hD']⟩

end elliptic_torsion_conjecture.G.formally_etale_derivation_extension

namespace elliptic_torsion_conjecture.G

theorem derivation_extension_localization_result : elliptic_torsion_conjecture.G.unique_extension_of_derivation_localization := by
  unfold elliptic_torsion_conjecture.G.unique_extension_of_derivation_localization
  intro R A B _ _ _ _ _ _ _ M _ D
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := B) M
  exact formally_etale_derivation_extension.formally_etale_derivation_extension_unique R A B D

theorem derivation_uniqueness_finite_dim_result : elliptic_torsion_conjecture.G.unique_extension_of_derivation_finite_dim := by
  unfold elliptic_torsion_conjecture.G.unique_extension_of_derivation_finite_dim
  intro R K L _ _ _ _ _ _ _ _ _ D
  have : Algebra.IsSeparable K L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have := Algebra.FormallyEtale.of_isSeparable K L
  exact formally_etale_derivation_extension.formally_etale_derivation_extension_unique R K L D

end elliptic_torsion_conjecture.G
