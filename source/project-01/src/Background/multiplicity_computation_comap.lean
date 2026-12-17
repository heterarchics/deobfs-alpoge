import Mathlib
import Background.blowup_complement_iso
import Background.blowup_factorization
import Background.ideal_sheaf_comap_support
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.ideal_sheaf_lcm_bound
import Background.boundary_extension_prop
import Background.monomial_ideal_ordering
import Background.ideal_sheaf_stalk_iso
import Background.divisor_cover_construction
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution

theorem multiplicity_computation_via_comap
    (T : torsion_data.{u}) (_hT : T.good_hypotheses) (Z : T.scheme.IdealSheafData)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hπ : normalized_blowup π Z)
    (x' : X') (hx' : x' ∉ (ideal_sheaf_data_comap π Z).support)
    (A : T.scheme.IdealSheafData) :
    ideal_sheaf_order (A.comap π) x' = ideal_sheaf_order A (π.base x') := by
  have hx : π.base x' ∉ Z.support := by
    intro hc
    apply hx'
    rw [ideal_sheaf_data_comap_eq]
    exact Scheme.IdealSheafData.comap_support_iff.mpr hc
  have : IsIso (π.stalkMap x') := stalk_iso_outside_ideal_support π Z hπ x' hx
  exact stalk_iso_comap_ideal_sheaf π A x'

end ideal_sheaf_smooth_resolution
