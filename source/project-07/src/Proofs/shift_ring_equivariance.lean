module
public import Proofs.hilbert_irreducibility_bivariate

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations
open Polynomial

namespace shift_ring_equiv

def shift_ring_equiv_2 {R : Type*} [CommRing R] (a b : R) : R[X][X] ≃+* R[X][X] :=
  (mapEquiv (algEquivAevalXAddC a).toRingEquiv).trans (algEquivAevalXAddC (C b)).toRingEquiv

theorem shift_ring_equiv_apply {R : Type*} [CommRing R] (a b : R) (G : R[X][X]) :
    shift_ring_equiv_2 a b G = (G.map (compRingHom (X + C a))).comp (X + C (C b)) := by
  have h : ((algEquivAevalXAddC a).toRingEquiv : R[X] →+* R[X]) = compRingHom (X + C a) := by
    refine RingHom.ext fun p => ?_
    simp [algEquivAevalXAddC_apply, comp_eq_aeval]
  simp [shift_ring_equiv_2, mapEquiv_apply, h, algEquivAevalXAddC_apply, comp_eq_aeval]

theorem shift_commutes_with_algebra_map_shift_ring_equiv (a : ℚ) :
    (mapRingHom (algebraMap ℚ ℂ)).comp (compRingHom (X + C a)) =
      (compRingHom (X + C (algebraMap ℚ ℂ a))).comp (mapRingHom (algebraMap ℚ ℂ)) := by
  refine RingHom.ext fun p => ?_
  simp [map_comp]

theorem shift_map_commutes (G : ℚ[X][X]) (a b : ℚ) :
    (shift G a b).map (mapRingHom (algebraMap ℚ ℂ)) =
      shift_ring_equiv_2 (algebraMap ℚ ℂ a) (algebraMap ℚ ℂ b) (G.map (mapRingHom (algebraMap ℚ ℂ))) := by
  rw [shift_ring_equiv_apply, shift, map_comp, map_map, shift_commutes_with_algebra_map_shift_ring_equiv, ← map_map]
  simp

end shift_ring_equiv

open shift_ring_equiv in
theorem shift_preserves_special_property_holds : shift_ring_equiv := by
  intro G a b hG
  unfold bivariate_poly_irreducible_over_complex at hG ⊢
  rw [shift_map_commutes]
  exact (MulEquiv.irreducible_iff (shift_ring_equiv_2 (algebraMap ℚ ℂ a) (algebraMap ℚ ℂ b))).2 hG

end bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations
