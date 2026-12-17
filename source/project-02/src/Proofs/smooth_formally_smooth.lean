import Proofs.scheme_smoothness_basic_open
noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.kaehler_smoothness_stalks
open CategoryTheory AlgebraicGeometry

theorem smooth_implies_formally_smooth_stalk {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] (x : X) :
    (f.stalkMap x).hom.FormallySmooth := by
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (x := f x) (U := ⊤) trivial
  have hxf : x ∈ f ⁻¹ᵁ V := hxV
  obtain ⟨W, hW, hxW, h_ne_bot_2⟩ := exists_isAffineOpen_mem_and_subset hxf
  have hWV : W ≤ f ⁻¹ᵁ V := h_ne_bot_2
  let x_in_w : W := ⟨x, hxW⟩
  let v_element : V := ⟨f x, hxV⟩
  let R := Γ(Y, V)
  let B := Γ(X, W)
  let S := X.presheaf.stalk (x_in_w : X)
  let circuit_decomposition_def := Y.presheaf.stalk (v_element : Y)
  letI : Algebra R B := (f.appLE V W hWV).hom.toAlgebra
  letI : Algebra B S := (X.presheaf.germ W x hxW).hom.toAlgebra
  letI : Algebra R circuit_decomposition_def := (Y.presheaf.germ V (f x) hxV).hom.toAlgebra
  have : IsLocalization.AtPrime S (hW.primeIdealOf x_in_w).asIdeal := hW.isLocalization_stalk x_in_w
  have : IsLocalization.AtPrime circuit_decomposition_def (hV.primeIdealOf v_element).asIdeal := hV.isLocalization_stalk v_element
  letI : Algebra circuit_decomposition_def S := (f.stalkMap x).hom.toAlgebra
  letI : Algebra R S := ((algebraMap B S).comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R circuit_decomposition_def S := IsScalarTower.of_algebraMap_eq (fun r => by
    change (X.presheaf.germ W x hxW).hom ((f.appLE V W hWV).hom r) =
      (f.stalkMap x).hom ((Y.presheaf.germ V (f x) hxV).hom r)
    rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply,
      TopCat.Presheaf.germ_res_apply])
  have : Algebra.FormallySmooth R B := (Smooth.smooth_appLE f hV hW hWV).formallySmooth
  have : Algebra.FormallySmooth B S := Algebra.FormallySmooth.of_isLocalization (hW.primeIdealOf x_in_w).asIdeal.primeCompl
  have : Algebra.FormallySmooth R S := Algebra.FormallySmooth.comp R B S
  exact Algebra.FormallySmooth.localization_base (hV.primeIdealOf v_element).asIdeal.primeCompl

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.kaehler_smoothness_stalks
