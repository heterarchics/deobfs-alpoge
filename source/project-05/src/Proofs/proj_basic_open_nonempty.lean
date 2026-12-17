module
public import Proofs.projective_chamber_cover

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma affine_open_from_spec_mem {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

private lemma away_nontrivial {f : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0) :
    Nontrivial (Away homogeneous_submodule_fin2 f) := by
  have := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have h' := congrArg HomogeneousLocalization.val h
  rw [val_zero, val_one] at h'
  exact zero_ne_one h'

private lemma proj_basic_open_nonempty {f : MvPolynomial (Fin 2) ℚ} {m : ℕ} (hf : f ∈ homogeneous_submodule_fin2 m)
    (hm : 0 < m) (rational_in_zmultiples_implies_zero : f ≠ 0) : Nonempty (Proj.basicOpen homogeneous_submodule_fin2 f) := by
  have := away_nontrivial rational_in_zmultiples_implies_zero
  have hU := Proj.isAffineOpen_basicOpen homogeneous_submodule_fin2 f hf hm
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (Away homogeneous_submodule_fin2 f)) := inferInstance
  exact ⟨⟨_, affine_open_from_spec_mem hU
    (PrimeSpectrum.comap (Proj.basicOpenIsoAway homogeneous_submodule_fin2 f hf hm).inv.hom q)⟩⟩

private lemma nonempty_kahler_differential_scheme_theory_3 (i : Fin 2) : Nonempty (basic_open_of_variable i) :=
  proj_basic_open_nonempty (variable_in_degree_one_kahler_differential_scheme_theory i) one_pos (X_ne_zero i)

private noncomputable def away_to_function_field_ring_hom [IsIntegral proj_scheme] (i : Fin 2) :
    Away homogeneous_submodule_fin2 (X i) →+* proj_scheme.functionField :=
  haveI := nonempty_kahler_differential_scheme_theory_3 i
  (proj_scheme.germToFunctionField (basic_open_of_variable i)).hom.comp
    (Proj.awayToSection homogeneous_submodule_fin2 (X i)).hom

private noncomputable def away_transition_element (i j : Fin 2) : Away homogeneous_submodule_fin2 (X i) :=
  Away.mk homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory i) 1 (X j) (by simpa using variable_in_degree_one_kahler_differential_scheme_theory j)

private lemma equals_composed_map [IsIntegral proj_scheme] [Nonempty (basic_open_of_variable 0)] :
    function_field_element_from_localization = away_to_function_field_ring_hom 0 (away_transition_element 0 1) := rfl

private lemma basic_open_X0X1_nonempty_kahler_differential_scheme_theory_2 : Nonempty (Proj.basicOpen homogeneous_submodule_fin2 (X 0 * X 1)) :=
  proj_basic_open_nonempty (SetLike.mul_mem_graded (variable_in_degree_one_kahler_differential_scheme_theory 0) (variable_in_degree_one_kahler_differential_scheme_theory 1))
    (by norm_num) (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))

private lemma factorization_implies_isUnit_germ [IsIntegral proj_scheme] (i : Fin 2)
    {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ homogeneous_submodule_fin2 1) (hx : X 0 * X 1 = X i * g)
    (a : Away homogeneous_submodule_fin2 (X i)) :
    haveI := basic_open_X0X1_nonempty_kahler_differential_scheme_theory_2
    away_to_function_field_ring_hom i a = proj_scheme.germToFunctionField (Proj.basicOpen homogeneous_submodule_fin2 (X 0 * X 1))
      (Proj.awayToSection homogeneous_submodule_fin2 (X 0 * X 1) (awayMap homogeneous_submodule_fin2 hg hx a)) := by
  have h := congrArg (fun φ ↦ φ.hom a) (Proj.awayMap_awayToSection homogeneous_submodule_fin2 hg hx)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at h
  simp only [away_to_function_field_ring_hom, RingHom.coe_comp, Function.comp_apply]
  rw [h]
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

private lemma away_map_product_is_one :
    awayMap homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory 1) (x := X 0 * X 1) rfl (away_transition_element 0 1) *
      awayMap homogeneous_submodule_fin2 (variable_in_degree_one_kahler_differential_scheme_theory 0) (x := X 0 * X 1) (mul_comm _ _)
        (away_transition_element 1 0) = 1 := by
  apply val_injective
  rw [val_mul, away_transition_element, away_transition_element, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, val_one,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private instance proj_ideal_is_prime (x : proj_scheme) : x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

private lemma stalk_iso_away_section_eq_mapId (i j : Fin 2) (x : proj_scheme) (hx : x ∈ basic_open_of_variable i) :
    Proj.stalkIso' homogeneous_submodule_fin2 x (proj_scheme.presheaf.germ (basic_open_of_variable i) x hx
      (Proj.awayToSection homogeneous_submodule_fin2 (X i) (away_transition_element i j))) =
      mapId homogeneous_submodule_fin2 (Submonoid.powers_le.mpr
        (show X i ∈ x.asHomogeneousIdeal.toIdeal.primeCompl from hx)) (away_transition_element i j) :=
  Proj.stalkIso'_germ homogeneous_submodule_fin2 _ x hx _

private lemma unit_germ_implies_Xj_not_in_ideal (i j : Fin 2) (x : proj_scheme) (hx : x ∈ basic_open_of_variable i)
    (h : IsUnit (proj_scheme.presheaf.germ (basic_open_of_variable i) x hx
      (Proj.awayToSection homogeneous_submodule_fin2 (X i) (away_transition_element i j)))) :
    X j ∉ x.asHomogeneousIdeal := by
  have h1 : IsUnit (mapId homogeneous_submodule_fin2 (Submonoid.powers_le.mpr
        (show X i ∈ x.asHomogeneousIdeal.toIdeal.primeCompl from hx)) (away_transition_element i j)) := by
    convert h.map (Proj.stalkIso' homogeneous_submodule_fin2 x) using 1
    exact (stalk_iso_away_section_eq_mapId i j x hx).symm
  replace h1 :=
    (isUnit_iff_isUnit_val (𝒜 := homogeneous_submodule_fin2) (𝔭 := x.asHomogeneousIdeal.toIdeal) _).2 h1
  have h2 : (mapId homogeneous_submodule_fin2 (Submonoid.powers_le.mpr
        (show X i ∈ x.asHomogeneousIdeal.toIdeal.primeCompl from hx)) (away_transition_element i j)).val =
      IsLocalization.mk' (Localization.AtPrime x.asHomogeneousIdeal.toIdeal) (X j)
        (⟨X i ^ 1, by simpa using hx⟩ : x.asHomogeneousIdeal.toIdeal.primeCompl) := by
    rw [← Localization.mk_eq_mk']
    rfl
  rw [h2, IsLocalization.AtPrime.isUnit_mk'_iff] at h1
  exact h1

private lemma transition_product_eq_one [IsIntegral proj_scheme] :
    away_to_function_field_ring_hom 0 (away_transition_element 0 1) * away_to_function_field_ring_hom 1 (away_transition_element 1 0) = 1 := by
  have := basic_open_X0X1_nonempty_kahler_differential_scheme_theory_2
  rw [factorization_implies_isUnit_germ 0 (variable_in_degree_one_kahler_differential_scheme_theory 1) rfl,
    factorization_implies_isUnit_germ 1 (variable_in_degree_one_kahler_differential_scheme_theory 0) (mul_comm _ _), ← map_mul, ← map_mul,
    away_map_product_is_one, map_one, map_one]

private lemma inverse_equals_ratio [IsIntegral proj_scheme] [Nonempty (basic_open_of_variable 0)] :
    function_field_element_from_localization⁻¹ = away_to_function_field_ring_hom 1 (away_transition_element 1 0) := by
  rw [equals_composed_map]
  exact (eq_inv_of_mul_eq_one_right transition_product_eq_one).symm

theorem main_result_holds_2 : chamber_membership_characterization := by
  intro _ _ x
  have hreg : ∀ (i j : Fin 2) (hx : x ∈ basic_open_of_variable i),
      algebraMap (proj_scheme.presheaf.stalk x) proj_scheme.functionField
        (proj_scheme.presheaf.germ (basic_open_of_variable i) x hx
          (Proj.awayToSection homogeneous_submodule_fin2 (X i) (away_transition_element i j))) =
        away_to_function_field_ring_hom i (away_transition_element i j) := by
    intro i j hx
    have := nonempty_kahler_differential_scheme_theory_3 i
    exact Scheme.algebraMap_germ_eq_germToFunctionField (X := proj_scheme) hx _
  have key : ∀ (i j : Fin 2) (hx : x ∈ basic_open_of_variable i) (a : proj_scheme.presheaf.stalk x),
      algebraMap (proj_scheme.presheaf.stalk x) proj_scheme.functionField a *
        away_to_function_field_ring_hom i (away_transition_element i j) = 1 → X j ∉ x.asHomogeneousIdeal := by
    intro i j hx a ha
    apply unit_germ_implies_Xj_not_in_ideal i j x hx
    refine isUnit_iff_exists_inv.2 ⟨a, ?_⟩
    apply IsFractionRing.injective (proj_scheme.presheaf.stalk x) proj_scheme.functionField
    rw [map_mul, hreg, map_one, mul_comm, ha]
  rw [inverse_equals_ratio, equals_composed_map]
  refine ⟨⟨fun hx => ⟨_, hreg 0 1 hx⟩, ?_⟩, ⟨fun hx => ⟨_, hreg 1 0 hx⟩, ?_⟩⟩
  · rintro ⟨a, ha⟩
    by_contra hx0
    have hx1 := (projective_scheme_covered_by_two_chambers x).resolve_left hx0
    exact hx0 (key 1 0 hx1 a (by rw [ha]; exact transition_product_eq_one))
  · rintro ⟨a, ha⟩
    by_contra hx1
    have hx0 := (projective_scheme_covered_by_two_chambers x).resolve_right hx1
    exact hx1 (key 0 1 hx0 a (by rw [ha, mul_comm]; exact transition_product_eq_one))

end bounded_height_framework.V.extended_scheme_height_properties
