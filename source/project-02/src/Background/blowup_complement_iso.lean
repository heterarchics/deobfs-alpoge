import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.scheme_ideal_coprod
import Background.locally_principal_ideal_sheaf
import Background.blowup_factorization

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution

theorem comap_support_compl_is_top {X : Scheme.{u}} (Z : X.IdealSheafData) :
    Z.comap (Scheme.Opens.ι Z.support.compl) = ⊤ := by
  refine comap_top_of_disjoint_support _ Z fun x => ?_
  show x.1 ∉ Z.support
  exact x.2

theorem normalized_blowup_is_isomorphism_on_complement : iso_on_complement_condition.{u} := by
  intro X X' π Z h
  have h1 := h.restrict_embedding_to_smaller_subalgebra Z.support.compl
  rw [comap_support_compl_is_top Z] at h1
  exact h1.is_iso_of_top_admissible

end ideal_sheaf_smooth_resolution
