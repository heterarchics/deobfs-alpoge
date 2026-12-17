module
public import Proofs.wronskian_valuation_extension_2
import Proofs.stalk_definedness_generic_point

@[expose] public section

namespace bounded_height_framework.distance_completeness
open AlgebraicGeometry CategoryTheory bounded_height_framework.V.extended_scheme_height_properties

namespace germ_units

private theorem germ_is_unit_at_nonvanishing_point {X : Scheme.{0}} {U : X.Opens}
    (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U)) {s : Γ(X, U)} (hs : s ∉ p.asIdeal) :
    IsUnit (X.presheaf.germ U (hU.fromSpec p) (affine_open_from_spec_mem hU p) s) := by
  have hx : hU.fromSpec p ∈ U := affine_open_from_spec_mem hU p
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec p, hx⟩
  have : IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk (hU.fromSpec p)) :=
    hU.isLocalization_stalk' p hx
  exact IsLocalization.map_units (X.presheaf.stalk (hU.fromSpec p))
    (⟨s, hs⟩ : p.asIdeal.primeCompl)

end germ_units

open germ_units in
theorem holds_valuation_wronskian_derivation_main : germ_units := by
  intro k _ V U x f hx hf
  have hU := U.2
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  obtain ⟨p, rfl⟩ : x ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hx
  obtain ⟨s, hs, a, ha⟩ := (affine_open_definedness_iff hU p f).1 hf
  have hreg : ∀ c : Γ(V.X, U.1), ∀ y ∈ U.1, formally_rational_at_point y (V.X.germToFunctionField U.1 c) :=
    fun c ↦ (range_membership_iff_pointwise_condition hU _).1 ⟨c, rfl⟩
  refine ⟨V.X.germToFunctionField U.1 a, V.X.germToFunctionField U.1 s,
    fun y hy ↦ ⟨hreg a y hy, hreg s y hy⟩, ?_, ha.symm⟩
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) (affine_open_from_spec_mem hU p) s,
    proper_integral_group_object_etale_derivations_galois_spectrum.is_unit_iff_val_eq_zero]
  exact germ_is_unit_at_nonvanishing_point hU p hs

end bounded_height_framework.distance_completeness
