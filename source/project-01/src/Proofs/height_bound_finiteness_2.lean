import Proofs.bounded_coeff_dependence
import Proofs.bounded_height_finite_cover

set_option autoImplicit false
namespace derivation_frame_existence.primcodable_structure

theorem height_bound_implies_finite_set : height_bound_properties_derivation_frame_existence → bounded_height_finite_set_computable_height_bounds_4 := by
  intro sh K _ _ B hB
  obtain ⟨m, h1, h2⟩ := bounded_height_finite_cover.le_of_le_default hB (Module.finrank_pos (R := ℚ) (M := K))
  obtain ⟨T, h3, h4⟩ := bounded_height_finite_cover.homogeneous_independent_count_bound K (Real.exp B) m (Real.one_le_exp (zero_le_one.trans hB)) h1 {x | Height.logHeight₁ x ≤ B}
    fun x hx => by
      obtain ⟨⟨b, index_three, box_power, box_scalar_multiple⟩, c⟩ := (sh K x).1
      have e : Real.exp (Height.logHeight₁ x) ≤ Real.exp B := Real.exp_le_exp.2 hx
      exact ⟨⟨b, index_three, box_power.trans e, box_scalar_multiple⟩, fun ι => (c ι).trans e⟩
  exact ⟨T, (Nat.cast_le.2 h3).trans h2, h4⟩

end derivation_frame_existence.primcodable_structure
