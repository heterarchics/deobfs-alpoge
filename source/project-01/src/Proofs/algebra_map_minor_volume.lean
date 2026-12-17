module
public import Proofs.diagram_isomorphism_measure

public section

namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_ring_division_transfer

open bounded_height_framework_2.graded_localization_algebra Matrix

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : geometric_data_bundle R K g}
  {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K]

private theorem minor_equals_scaled_determinant (π : algebraic_patch_data F B) (E : Fin g → F.base_type_2) :
    algebraMap R K (F.minor E) = F.volume * (of fun i j => F.grading_map (E i) j).det := by
  rw [IsScalarTower.algebraMap_apply R B K, ← π.as_determinant, π.graded_localization.minor_determinant_eq,
    π.discriminant_eq_2, π.field_eq]

theorem trivial_consequence : scale_power_two_conditions := by
  intro R K _ _ _ g F B _ _ _ _ π
  refine ⟨fun E => ?_, fun E j f => ?_⟩
  · have h : F.scale.mapMatrix (of fun i j => F.grading_map (E i) j) =
        (2 ^ F.natural_number_field : K) • of fun i j => F.grading_map (E i) j := by
      ext i j
      simp [F.scale_power_relation]
    rw [minor_equals_scaled_determinant π, map_mul, RingHom.map_det, F.scale_volume_eq, h, det_smul,
      Fintype.card_fin, pow_add, pow_mul]
    ring
  · simp_rw [π.graded_localization.field_as_updated_determinant, π.deriv_eq, π.discriminant_eq_2, π.field_eq]
    have h : F.scale.mapMatrix ((of fun i j => F.grading_map (E i) j).updateRow j
        fun l => F.deriv l f) = of fun i l => (if i = j then 1 else 2 ^ F.natural_number_field) *
          ((of fun i j => F.grading_map (E i) j).updateRow j fun l => F.deriv l (F.scale f)) i l := by
      ext i l
      by_cases hi : i = j <;> simp [updateRow_apply, hi, F.scale_power_relation, F.scale_commutes_deriv]
    rw [map_mul, RingHom.map_det, F.scale_volume_eq, h, det_mul_column]
    cases g with
    | zero => exact j.elim0
    | succ g =>
      rw [Fin.prod_univ_succAbove _ j]
      simp [Fin.succAbove_ne, pow_add, pow_mul]
      ring

end bounded_height_framework_2.gaussian_theta_transformations.valuation_ring_division_transfer
