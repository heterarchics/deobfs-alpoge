module
public import Proofs.resultant_bezout_bounds

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
open Polynomial

namespace resultant_bezout_property

theorem resultant_derivative_cast_commutes (f : ℤ[X]) :
    Int.castRingHom ℚ (f.resultant (derivative f) f.natDegree (f.natDegree - 1)) =
      (f.map (Int.castRingHom ℚ)).resultant (derivative (f.map (Int.castRingHom ℚ))) := by
  have total_coeff_degree : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) f
  rw [← resultant_map_map, ← derivative_map, natDegree_derivative, total_coeff_degree]

theorem resultant_derivative_nonzero_for_separable_resultant_derivative_separability (f : ℤ[X]) (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    f.resultant (derivative f) f.natDegree (f.natDegree - 1) ≠ 0 := by
  intro h
  have h' := resultant_derivative_cast_commutes f
  rw [h, map_zero] at h'
  exact resultant_ne_zero _ _ hsep h'.symm

end resultant_bezout_property

open resultant_bezout_property in
theorem resultant_bezout_property_main : resultant_bezout_property := by
  intro f hsep total_coeff_degree
  refine ⟨resultant_derivative_nonzero_for_separable_resultant_derivative_separability f hsep, ?_⟩
  obtain ⟨p, q, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant (m := f.natDegree) (n := f.natDegree - 1) f
    (derivative f) le_rfl (natDegree_derivative_le f) (Or.inl (by omega))
  exact ⟨p, q, by rw [mul_comm p, mul_comm q, h]⟩

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
