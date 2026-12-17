module
public import Proofs.ideal_sheaf_height_bounds
public import Proofs.stalk_definedness_generic_point

@[expose] public section

namespace bounded_height_framework.distance_completeness
open AlgebraicGeometry CategoryTheory bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

namespace divisor_ideal_sheaf_germs

section Scheme
variable {X : Scheme.{0}} [IsIntegral X] {D : X.IdealSheafData}

omit [IsIntegral X] in
private theorem number_field_primitive_element_for_finite_set (hD : is_regular_embedding D) (x : X) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (g : Γ(X, U.1)), D.ideal U = Ideal.span {g} := by
  obtain ⟨-, U, hx, n, f, J, -, left_kernel_of_one_minus_eps⟩ := hD x
  exact ⟨U, hx, _, left_kernel_of_one_minus_eps⟩

private theorem generic_point_not_in_support_divisor_ideal_sheaf_germs (hD : is_regular_embedding D) : genericPoint X ∉ D.support := by
  obtain ⟨-, U, hU, n, f, J, ⟨-, hdim⟩, left_kernel_of_one_minus_eps⟩ := hD (genericPoint X)
  have hn : n = 0 := by
    have h0 : ringKrullDim (X.presheaf.stalk (genericPoint X)) = 0 :=
      ringKrullDim_eq_zero_of_field X.functionField
    rw [h0] at hdim
    exact_mod_cast hdim
  subst hn
  rw [Finset.eq_empty_of_isEmpty J, Finset.prod_empty, Ideal.span_singleton_one] at left_kernel_of_one_minus_eps
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hU, Scheme.mem_zeroLocus_iff]
  intro h
  exact h 1 (by rw [SetLike.mem_coe, left_kernel_of_one_minus_eps]; exact Submodule.mem_top)
    (by rwa [X.basicOpen_of_isUnit isUnit_one])

private theorem germ_nonzero_in_function_field (hD : is_regular_embedding D) {U : X.affineOpens} {g : Γ(X, U.1)}
    (hg : D.ideal U = Ideal.span {g}) {x : X} (hx : x ∈ U.1) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U.1 x hx g) ≠ 0 := by
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  intro h
  rw [Scheme.algebraMap_germ_eq_germToFunctionField] at h
  have hg0 : g = 0 := Scheme.germToFunctionField_injective X U.1 (by rw [h, map_zero])
  apply generic_point_not_in_support_divisor_ideal_sheaf_germs hD
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (generic_point_in_nonempty_open hx), Scheme.mem_zeroLocus_iff]
  intro f hf
  rw [SetLike.mem_coe, hg, hg0, Ideal.mem_span_singleton'] at hf
  obtain ⟨c, rfl⟩ := hf
  rw [mul_zero, Scheme.basicOpen_zero]
  exact id

private theorem germ_function_field_compat {U : X.Opens} (s : Γ(X, U)) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx s) =
      algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ U y hy s) := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField, Scheme.algebraMap_germ_eq_germToFunctionField]

omit [IsIntegral X] in
private theorem germ_ratio_is_unit_stalk {U W : X.affineOpens} {g : Γ(X, U.1)} {h : Γ(X, W.1)}
    (hg : D.ideal U = Ideal.span {g}) (hh : D.ideal W = Ideal.span {h}) {x : X} (hxU : x ∈ U.1)
    (hxW : x ∈ W.1) :
    ∃ c : X.presheaf.stalk x, X.presheaf.germ U.1 x hxU g = c * X.presheaf.germ W.1 x hxW h := by
  obtain ⟨f, f', hff', hxf⟩ := exists_basicOpen_le_affine_inter U.2 W.2 x ⟨hxU, hxW⟩
  have support_subset_4 : X.affineBasicOpen f ≤ U := X.affineBasicOpen_le f
  have h_wronskian_vanish : X.affineBasicOpen f ≤ W := by
    change X.basicOpen f ≤ W.1
    rw [hff']
    exact X.basicOpen_le f'
  have hU' := D.map_ideal support_subset_4
  have hW' := D.map_ideal h_wronskian_vanish
  rw [hg, Ideal.map_span, Set.image_singleton] at hU'
  rw [hh, Ideal.map_span, Set.image_singleton] at hW'
  have hmem := hU'.le.trans hW'.ge (Ideal.mem_span_singleton_self _)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmem
  refine ⟨X.presheaf.germ (X.affineBasicOpen f).1 x hxf c, ?_⟩
  have := congrArg (X.presheaf.germ (X.affineBasicOpen f).1 x hxf) hc
  simp only [map_mul] at this
  convert this.symm using 2 <;> exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

omit [IsIntegral X] in
private theorem support_iff_germ_not_unit {U : X.affineOpens} {g : Γ(X, U.1)}
    (hg : D.ideal U = Ideal.span {g}) {x : X} (hx : x ∈ U.1) : x ∈ D.support ↔ ¬ IsUnit (X.presheaf.germ U.1 x hx g) := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hx, Scheme.mem_zeroLocus_iff, hg,
    ← X.mem_basicOpen g x hx]
  constructor
  · exact fun H => H g (Ideal.mem_span_singleton_self g)
  · intro H f hf hxf
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    rw [X.basicOpen_mul] at hxf
    exact H hxf.2

end Scheme

private theorem quotient_of_regular_functions {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {D : V.X.IdealSheafData}
    (hD : is_regular_embedding D) {U W : V.X.affineOpens} {g : Γ(V.X, U.1)} {h : Γ(V.X, W.1)}
    (hg : D.ideal U = Ideal.span {g}) (hh : D.ideal W = Ideal.span {h}) {x : V.X} (hxU : x ∈ U.1)
    (hxW : x ∈ W.1) :
    regular_and_invertible x (algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU g) /
      algebraMap _ V.K (V.X.presheaf.germ W.1 x hxW h)) := by
  have ha := germ_nonzero_in_function_field hD hg hxU
  have hb := germ_nonzero_in_function_field hD hh hxW
  obtain ⟨c, hc⟩ := germ_ratio_is_unit_stalk hg hh hxU hxW
  obtain ⟨d, hd⟩ := germ_ratio_is_unit_stalk hh hg hxW hxU
  refine ⟨div_ne_zero ha hb, ⟨c, ?_⟩, ⟨d, ?_⟩⟩
  · rw [eq_div_iff hb, ← map_mul, ← hc]
  · rw [inv_div, eq_div_iff ha, ← map_mul, ← hd]

end divisor_ideal_sheaf_germs

open divisor_ideal_sheaf_germs in
theorem ideal_sheaf_decomposition_from_etale_pullback : divisor_ideal_sheaf_germs := by
  intro jacobian_nondegenerate k _ V D hD
  choose U hU g hg using number_field_primitive_element_for_finite_set hD
  let D' : V.divisor_data :=
    { eqn := fun x => algebraMap _ V.K (V.X.presheaf.germ (U x).1 x (hU x) (g x))
      locally := fun x => ⟨(U x).1, hU x, fun y hy => by
        rw [germ_function_field_compat (g x) (hU x) hy]
        exact quotient_of_regular_functions hD (hg x) (hg y) hy (hU y)⟩ }
  refine ⟨D', fun W h x hx hW => quotient_of_regular_functions hD hW (hg x) hx (hU x), ?_, ?_⟩
  · refine jacobian_nondegenerate k V D' V.X (𝟙 V.X) D (fun y => ⟨y, rfl⟩) hD fun y =>
      ⟨V.X.presheaf.germ (U y).1 y (hU y) (g y), U y, hU y, rfl, ?_⟩
    rw [hg y, Ideal.map_span, Set.image_singleton, Scheme.Hom.stalkMap_id]
    rfl
  · ext x
    change ¬ regular_and_invertible x (algebraMap _ V.K (V.X.presheaf.germ (U x).1 x (hU x) (g x))) ↔ _
    rw [is_unit_iff_val_eq_zero, SetLike.mem_coe, support_iff_germ_not_unit (hg x) (hU x)]

end bounded_height_framework.distance_completeness
