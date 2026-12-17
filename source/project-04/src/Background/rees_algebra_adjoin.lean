import Mathlib
import Background.blowup_scheme_morphism
import Background.rees_algebra_graded

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

universe u

variable {R : Type u} [CommRing R]

private theorem algebra_map_from_constants_coeq (I : Ideal R) (x : ↥(reesAlgebra_degree_component I 0)) :
    algebraMap ↥(reesAlgebra_degree_component I 0) ↥(reesAlgebra I) x = (x : ↥(reesAlgebra I)) := rfl

private theorem algebra_map_R_factors_through_constants (I : Ideal R) (r : R) :
    algebraMap R ↥(reesAlgebra I) r =
      algebraMap ↥(reesAlgebra_degree_component I 0) ↥(reesAlgebra I) (rees_algebra_degree_zero_ring_equiv I r) := by
  apply Subtype.ext
  rw [algebra_map_from_constants_coeq, rees_algebra_ring_equiv_to_polynomial]
  rfl

private noncomputable def rees_subalgebra_adjoin (I : Ideal R) (s : Set ↥(reesAlgebra I)) :
    Subalgebra R ↥(reesAlgebra I) where
  toSubsemiring := (Algebra.adjoin ↥(reesAlgebra_degree_component I 0) s).toSubsemiring
  algebraMap_mem' := fun r => by
    rw [algebra_map_R_factors_through_constants]
    exact Subalgebra.algebraMap_mem (Algebra.adjoin ↥(reesAlgebra_degree_component I 0) s) _

private theorem rees_subalgebra_mem_adjoin (I : Ideal R) (s : Set ↥(reesAlgebra I))
    (x : ↥(reesAlgebra I)) (hx : x ∈ rees_subalgebra_adjoin I s) :
    x ∈ Algebra.adjoin ↥(reesAlgebra_degree_component I 0) s := hx

private theorem adjoin_mem_rees_subalgebra (I : Ideal R) (s : Set ↥(reesAlgebra I))
    (x : ↥(reesAlgebra I)) (hx : x ∈ Algebra.adjoin ↥(reesAlgebra_degree_component I 0) s) :
    x ∈ rees_subalgebra_adjoin I s := hx

private theorem adjoin_R_le_rees_subalgebra (I : Ideal R) (s : Set ↥(reesAlgebra I)) :
    Algebra.adjoin R s ≤ rees_subalgebra_adjoin I s := by
  refine Algebra.adjoin_le ?_
  intro y hy
  rw [SetLike.mem_coe]
  exact adjoin_mem_rees_subalgebra I s y (Algebra.subset_adjoin hy)

private theorem adjoin_constants_top_if_adjoin_R_top (I : Ideal R) (s : Set ↥(reesAlgebra I))
    (hs : Algebra.adjoin R s = ⊤) : Algebra.adjoin ↥(reesAlgebra_degree_component I 0) s = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Algebra.adjoin R s := by
    rw [hs]
    exact Algebra.mem_top
  exact rees_subalgebra_mem_adjoin I s x (adjoin_R_le_rees_subalgebra I s hx)

theorem rees_algebra_finite_type (I : Ideal R) [IsNoetherianRing R] :
    Algebra.FiniteType ↥(reesAlgebra_degree_component I 0) ↥(reesAlgebra I) := by
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType R ↥(reesAlgebra I)).out
  exact ⟨⟨s, adjoin_constants_top_if_adjoin_R_top I (↑s : Set ↥(reesAlgebra I)) hs⟩⟩

instance rees_algebra_finite_type_instance (I : Ideal R) [IsNoetherianRing R] :
    Algebra.FiniteType ↥(reesAlgebra_degree_component I 0) ↥(reesAlgebra I) :=
  rees_algebra_finite_type I

private theorem is_proper_comp_is_iso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : AlgebraicGeometry.IsProper f) (hg : IsIso g) :
    AlgebraicGeometry.IsProper (f ≫ g) := by
  have := hf
  have := hg
  infer_instance

theorem rees_algebra_is_proper (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.IsProper (blowup_to_spec_2.blowup_to_spec I) := by
  have hft : Algebra.FiniteType ↥(reesAlgebra_degree_component I 0) ↥(reesAlgebra I) :=
    rees_algebra_finite_type I
  have h1 : AlgebraicGeometry.IsProper (AlgebraicGeometry.Proj.toSpecZero (reesAlgebra_degree_component I)) :=
    inferInstance
  rw [blowup_to_spec_2.blowup_to_spec_unfold]
  exact is_proper_comp_is_iso _ _ h1 (isIso_SpecMap_iff.mpr (rees_algebra_degree_zero_ring_equiv I).bijective)

instance closed_subset_proper (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.IsProper (blowup_to_spec_2.blowup_to_spec I) :=
  rees_algebra_is_proper I

theorem closed_subset_locally_of_finite_type (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.LocallyOfFiniteType (blowup_to_spec_2.blowup_to_spec I) := by
  have := rees_algebra_is_proper I
  infer_instance

instance closed_subset_locally_of_finite_type_inst (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.LocallyOfFiniteType (blowup_to_spec_2.blowup_to_spec I) :=
  closed_subset_locally_of_finite_type I

theorem closed_subset_universally_closed (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.UniversallyClosed (blowup_to_spec_2.blowup_to_spec I) := by
  have := rees_algebra_is_proper I
  infer_instance

instance closed_subset_universally_closed_inst (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.UniversallyClosed (blowup_to_spec_2.blowup_to_spec I) :=
  closed_subset_universally_closed I

theorem closed_subset_quasi_compact (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.QuasiCompact (blowup_to_spec_2.blowup_to_spec I) := by
  have := rees_algebra_is_proper I
  infer_instance

instance closed_subset_quasi_compact_inst (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.QuasiCompact (blowup_to_spec_2.blowup_to_spec I) :=
  closed_subset_quasi_compact I

end ideal_sheaf_smooth_resolution
