import Proofs.number_field_counting_bounds_3
import Mathlib.Data.Set.Card.Arithmetic

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.number_field_counting_bounds_2
open NumberField Module malle_conjecture_number_field_counting

namespace number_field_discriminant_sets

def number_field_set_by_degree_discriminant (d D : ℕ) : Set finite_dim_number_field := {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D}

theorem bounded_disc_union_finite (d : ℕ) (X : ℝ) :
    {K : finite_dim_number_field | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} ⊆
      ⋃ D ∈ Finset.Icc 1 ⌊X⌋₊, number_field_set_by_degree_discriminant d D := by
  rintro K ⟨hd, hX⟩
  have h0 : (discr K.1).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero K.1)
  have hcast : ((discr K.1).natAbs : ℝ) = |(discr K.1 : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  simp only [Set.mem_iUnion, Finset.mem_Icc]
  exact ⟨_, ⟨Nat.one_le_iff_ne_zero.2 h0, Nat.le_floor (hcast ▸ hX)⟩, hd, rfl⟩

end number_field_discriminant_sets

open number_field_discriminant_sets in
theorem number_field_counting_exact_implies_disc_bound : prop_number_field_counting_bounds_2_4 := by
  intro C hC d g X hX
  set ε : ℝ := 1 / (g + 1 : ℝ)
  have hε : 0 ≤ ε := by positivity
  have valuation_compat_2 : (0 : ℝ) ≤ C d g := Nat.cast_nonneg _
  have hsub := bounded_disc_union_finite d X
  have hfin : (⋃ D ∈ Finset.Icc 1 ⌊X⌋₊, number_field_set_by_degree_discriminant d D).Finite :=
    (Finset.Icc 1 ⌊X⌋₊).finite_toSet.biUnion fun D hD => (hC d g D (Finset.mem_Icc.1 hD).1).1
  refine ⟨hfin.subset hsub, ?_⟩
  have hsum : ∀ D ∈ Finset.Icc 1 ⌊X⌋₊, ((number_field_set_by_degree_discriminant d D).ncard : ℝ) ≤ C d g * X ^ ε :=
      fun D hD => by
    have hDX : (D : ℝ) ≤ X := (Nat.cast_le.2 (Finset.mem_Icc.1 hD).2).trans
        (Nat.floor_le (by linarith))
    exact (hC d g D (Finset.mem_Icc.1 hD).1).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hDX hε) valuation_compat_2)
  calc (({K : finite_dim_number_field | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X}).ncard : ℝ)
      ≤ ((⋃ D ∈ Finset.Icc 1 ⌊X⌋₊, number_field_set_by_degree_discriminant d D).ncard : ℝ) :=
        Nat.cast_le.2 (Set.ncard_le_ncard hsub hfin)
    _ ≤ ∑ D ∈ Finset.Icc 1 ⌊X⌋₊, ((number_field_set_by_degree_discriminant d D).ncard : ℝ) := by
        exact_mod_cast Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ h_data ∈ Finset.Icc 1 ⌊X⌋₊, (C d g : ℝ) * X ^ ε := Finset.sum_le_sum hsum
    _ = (⌊X⌋₊ : ℝ) * (C d g * X ^ ε) := by simp
    _ ≤ X * (C d g * X ^ ε) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (mul_nonneg valuation_compat_2 (by positivity))
    _ = C d g * X ^ (1 + ε) := by rw [Real.rpow_add (by linarith), Real.rpow_one]; ring

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.number_field_counting_bounds_2
