import Proofs.spec_frobenius_torsion

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField smooth_frame_approximation_height_bounds

namespace main_theorem_scheme_module

open scoped Obj

theorem over_map_pullback_adj_is_multiplicative {X Y : Scheme.{0}} (f : X ⟶ Y) (A : Over X) (G : Grp (Over Y))
    (u v : (Over.map f).obj A ⟶ G.X) :
    (Over.mapPullbackAdj f).homEquiv A G.X (u * v) =
      (Over.mapPullbackAdj f).homEquiv A G.X u * (Over.mapPullbackAdj f).homEquiv A G.X v := by
  simp only [Adjunction.homEquiv_unit, Functor.map_mul, MonObj.comp_mul]

end main_theorem_scheme_module

theorem main_theorem_scheme_module : ring_hom_group_scheme_pullback_iso := by
  intro R S _ _ e G Y y y' h
  subst h
  refine ⟨MulEquiv.symm
    { toEquiv := (Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom e))).homEquiv (Over.mk y) G.X
      map_mul' := fun u v => main_theorem_scheme_module.over_map_pullback_adj_is_multiplicative _ (Over.mk y) G u v }, fun P => ?_⟩
  rfl

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
