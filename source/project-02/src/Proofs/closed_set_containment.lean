import Proofs.homogeneous_vanishing_chain

namespace abelian_variety_computability

namespace liouville_zero_set_property

open CategoryTheory AlgebraicGeometry

variable {K : setup_hypotheses_bundle} {A : proper_integral_group_scheme K}

theorem closed_set_containment_via_points {Y Z : Set A.X.left} (hY : IsClosed Y) (morphism_evaluation_at_points : IsClosed Z)
    (h : ∀ P : A.pointed_stalk_hom (algebraMap K hypothesis_bundle_discriminant_height_main), Set.range P.left ⊆ Y → Set.range P.left ⊆ Z) : Y ⊆ Z := by
  intro y hy
  by_contra poly_arg_vanishes
  have := A.proper
  have : JacobsonSpace A.X.left := LocallyOfFiniteType.jacobsonSpace (Y := Spec _) A.X.hom
  obtain ⟨x, ⟨h_eval_nonzero_2, h_is_integral_17⟩, hx⟩ := nonempty_inter_closedPoints (Z := Y ∩ Zᶜ) ⟨y, hy, poly_arg_vanishes⟩
    (hY.isLocallyClosed.inter morphism_evaluation_at_points.isOpen_compl.isLocallyClosed)
  have hfin : IsFinite (A.X.left.fromSpecResidueField x ≫ A.X.hom) := by
    have : IsClosedImmersion (A.X.left.fromSpecResidueField x) :=
      isClosed_singleton_iff_isClosedImmersion.mp hx
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  let ψ := Spec.preimage (A.X.left.fromSpecResidueField x ≫ A.X.hom)
  have hψ : ψ.hom.Finite := by
    rw [← IsFinite.SpecMap_iff, Spec.map_preimage]
    exact hfin
  letI : Algebra K (A.X.left.residueField x) := ψ.hom.toAlgebra
  have : Module.Finite K (A.X.left.residueField x) := hψ
  let φ : A.X.left.residueField x →ₐ[K] hypothesis_bundle_discriminant_height_main := IsAlgClosed.lift
  let P : A.pointed_stalk_hom (algebraMap K hypothesis_bundle_discriminant_height_main) :=
    Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ A.X.left.fromSpecResidueField x) (by
      change _ = Spec.map _
      rw [Category.assoc, ← Spec.map_preimage (A.X.left.fromSpecResidueField x ≫ A.X.hom),
        ← Spec.map_comp]
      congr 1
      ext a
      exact φ.commutes a)
  have hP : Set.range P.left ⊆ {x} := by
    rintro _ ⟨p, rfl⟩
    rw [← A.X.left.range_fromSpecResidueField x]
    exact ⟨_, rfl⟩
  obtain ⟨_, ⟨p, rfl⟩⟩ : (Set.range P.left).Nonempty := ⟨_, IsLocalRing.closedPoint hypothesis_bundle_discriminant_height_main, rfl⟩
  have hpx : P.left p = x := hP ⟨p, rfl⟩
  exact h_is_integral_17 (hpx ▸ h P (hP.trans (Set.singleton_subset_iff.mpr h_eval_nonzero_2)) ⟨p, rfl⟩)

end liouville_zero_set_property

end abelian_variety_computability
