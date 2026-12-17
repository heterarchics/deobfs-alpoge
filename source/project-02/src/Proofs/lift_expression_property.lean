module
public import Proofs.frobenius_lift_witt
public import Proofs.derivation_frobenius_defect

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.perfect_ring_data
variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (witt_vector_length_two p k) A] [CharP K p] (M : perfect_ring_data p k K A) (d : Derivation k K K)

theorem lift_expression_property (φ : M.Lift) :
    p_semiderivation p k M.red fun u => M.red u ^ (p - 1) * d (M.red u) + d (φ.digit_value u) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have factorial_smul_divided_power : ∀ a : K, d (a ^ p) = 0 := fun a => by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have house_pow_le_pow_house : ∀ a : K, a ^ (p - 1) * a = a ^ p := fun a => by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  refine ⟨fun u v => ?_, fun u v => ?_, fun l => ?_⟩
  · simp only [φ.lift_coordinate_add, map_add, derivation_frobenius_defect]
    ring
  · rw [φ.lift_coordinate_mul, map_mul, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
      factorial_smul_divided_power, factorial_smul_divided_power, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [mul_pow, ← house_pow_le_pow_house (M.red u), ← house_pow_le_pow_house (M.red v)]
    ring
  · rw [φ.lift_coordinate_algebra_map, M.residue_map_coe_eq_residue, Derivation.map_algebraMap, Derivation.map_algebraMap]
    simp

theorem S_squared_formula (hd : d M.lift_to_extended_index = 1) (φ : M.Lift) (u : A) :
    M.red u ^ (p - 1) * d (M.red u) + d (φ.digit_value u) =
      d (M.red u) ^ p * (M.lift_to_extended_index ^ (p - 1) + d (φ.digit_value M.coord)) := by
  have h := M.semiderivation_determined_by_coord hd (M.lift_expression_property d φ) u
  simp only [perfect_ring_data.lift_to_extended_index] at hd ⊢
  rw [h, hd, mul_one]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.perfect_ring_data
