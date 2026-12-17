module
public import Proofs.empty_module_24

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler

namespace dual_number_ring_hom_2

variable {R : Type} [CommRing R] [Algebra ℚ R] (D : Derivation ℚ R R)

def ring_hom_to_dual_number : R →+* DualNumber R where
  toFun r := TrivSqZeroExt.inl r + TrivSqZeroExt.inr (D r)
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [Derivation.leibniz, smul_eq_mul]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext <;> simp

end dual_number_ring_hom_2

theorem trivial_equality_det_trace : dual_number_ring_hom_2 := by
  intro R _ _ D ι _ _ Y Z h
  set incl := algebraMap R (DualNumber R)
  have morphism_evaluation_at_points : (dual_number_ring_hom_2.ring_hom_to_dual_number D).mapMatrix Z =
      (1 + (DualNumber.eps : DualNumber R) • Y.map incl) * Z.map incl := by
    rw [add_mul, one_mul, Matrix.smul_mul, ← Matrix.map_mul, ← h]
    ext i j <;> simp [incl, TrivSqZeroExt.algebraMap_eq_inl, dual_number_ring_hom_2.ring_hom_to_dual_number]
  have is_unit_preserved_under_ring_map := (dual_number_ring_hom_2.ring_hom_to_dual_number D).map_det Z
  have det_bound_divisibility : (Z.map incl).det = incl Z.det := (incl.map_det Z).symm
  have htrace : (Y.map incl).trace = incl Y.trace := (AddMonoidHom.map_trace incl.toAddMonoidHom Y).symm
  rw [morphism_evaluation_at_points, Matrix.det_mul, Matrix.det_one_add_smul, pow_two, DualNumber.eps_mul_eps, mul_zero, add_zero,
    det_bound_divisibility, htrace] at is_unit_preserved_under_ring_map
  have hsnd := congrArg TrivSqZeroExt.snd is_unit_preserved_under_ring_map
  simp [incl, TrivSqZeroExt.algebraMap_eq_inl, dual_number_ring_hom_2.ring_hom_to_dual_number] at hsnd
  exact hsnd

end valuation_height_bounds_3.heights_valuations_kahler
