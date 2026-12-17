module
public import Proofs.hilbert_irreducibility_bivariate

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations
open Polynomial

namespace unit_reflection

theorem unit_lifts_through_injective_ring_map {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] (f : R →+* S)
    (hf : Function.Injective f) (hu : ∀ r, IsUnit (f r) → IsUnit r) (p : R[X]) (h : IsUnit (p.map f)) :
    IsUnit p := by
  obtain ⟨s, hs, hps⟩ := Polynomial.isUnit_iff.mp h
  have total_coeff_degree : p.natDegree = 0 := by
    rw [← natDegree_map_eq_of_injective hf p, ← hps, natDegree_C]
  rw [eq_C_of_natDegree_eq_zero total_coeff_degree, isUnit_C]
  apply hu
  have hcoeff := congrArg (coeff · 0) hps
  simp only [coeff_C_zero, coeff_map] at hcoeff
  rwa [← hcoeff]

theorem rational_unit_reflects_in_complex (r : ℚ) (h : IsUnit (algebraMap ℚ ℂ r)) : IsUnit r :=
  isUnit_iff_ne_zero.mpr fun h0 => by simp [h0] at h

theorem complex_is_local_hom_instance : IsLocalHom (mapRingHom (mapRingHom (algebraMap ℚ ℂ))) where
  map_nonunit p h := unit_lifts_through_injective_ring_map _ (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective)
    (unit_lifts_through_injective_ring_map _ (algebraMap ℚ ℂ).injective rational_unit_reflects_in_complex) p h

end unit_reflection

theorem local_hom_composite_instance : unit_reflection := fun G hG => by
  have := unit_reflection.complex_is_local_hom_instance
  exact Irreducible.of_map (f := mapRingHom (mapRingHom (algebraMap ℚ ℂ))) hG

end bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations
