import Mathlib
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem smooth_point_satisfies_condition {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    locally_split_by_chart p ([] : List X.IdealSheafData) x := by
  obtain ⟨U, m, hxU, _, hc⟩ := smooth_point_has_local_etale_chart p x
  obtain ⟨c⟩ := hc
  refine ⟨U, hxU, m, c, fun _ => none, ?_, ?_, ?_⟩
  · intro i hi
    simp at hi
  · intro i hi
    simp at hi
  · intro i hi
    simp at hi

theorem smooth_global_condition {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] :
    tale_covering_condition p ([] : List X.IdealSheafData) := by
  rw [tale_covering_condition_iff]
  refine ⟨?_, fun x => smooth_point_satisfies_condition p x⟩
  intro D hD
  simp at hD

end ideal_sheaf_smooth_resolution
