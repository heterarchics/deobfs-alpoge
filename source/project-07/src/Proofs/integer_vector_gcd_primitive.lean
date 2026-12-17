module
public import Proofs.gowers_sphere_energy_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds

namespace gcd_primitive_decomposition

variable {d : ℕ}

theorem gcd_nonneg_x (x : Fin d → ℤ) : 0 ≤ vector_gcd x :=
  Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd (s := Finset.univ) (f := x))

theorem gcd_divides_each (x : Fin d → ℤ) (i : Fin d) : vector_gcd x ∣ x i :=
  Finset.gcd_dvd (Finset.mem_univ i)

theorem gcd_eq_zero_iff_2 (x : Fin d → ℤ) : vector_gcd x = 0 ↔ x = 0 := by
  unfold vector_gcd
  rw [Finset.gcd_eq_zero_iff, funext_iff]
  simp

theorem vector_eq_gcd_smul_primitive (x : Fin d → ℤ) : x = vector_gcd x • primitive_part x := by
  funext i
  simp only [primitive_part, Pi.smul_apply, smul_eq_mul]
  exact (Int.mul_ediv_cancel' (gcd_divides_each x i)).symm

theorem primitive_part_gcd_one {x : Fin d → ℤ} (hx : x ≠ 0) : vector_gcd (primitive_part x) = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 hx
  exact Finset.gcd_div_eq_one (Finset.mem_univ i) hi

theorem gcd_neg_eq_gcd (x : Fin d → ℤ) : vector_gcd (-x) = vector_gcd x := by
  apply Int.dvd_antisymm (gcd_nonneg_x _) (gcd_nonneg_x _)
  · exact Finset.dvd_gcd fun i _ => by simpa using gcd_divides_each (-x) i
  · exact Finset.dvd_gcd fun i _ => by simpa using (gcd_divides_each x i).neg_right

theorem norm_neg_gcd_primitive_decomposition (x : Fin d → ℤ) : primitive_part (-x) = -primitive_part x := by
  funext i
  simp only [primitive_part, gcd_neg_eq_gcd, Pi.neg_apply]
  exact Int.neg_ediv_of_dvd (gcd_divides_each x i)

theorem dot_product_decomposition_gcd_primitive_decomposition (x y : Fin d → ℤ) : x ⬝ᵥ y = vector_gcd x * (primitive_part x ⬝ᵥ y) := by
  conv_lhs => rw [vector_eq_gcd_smul_primitive x]
  rw [smul_dotProduct, smul_eq_mul]

theorem nonneg_gcd_primitive_decomposition (x : Fin d → ℤ) : 0 ≤ squared_norm x := by
  unfold squared_norm dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem scaling_gcd_primitive_decomposition (x : Fin d → ℤ) : squared_norm x = vector_gcd x ^ 2 * squared_norm (primitive_part x) := by
  unfold squared_norm
  conv_lhs => rw [vector_eq_gcd_smul_primitive x]
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sq, mul_assoc]

end gcd_primitive_decomposition

open gcd_primitive_decomposition in
theorem holds_gowers_sphere_energy_bounds : gcd_primitive_decomposition := by
  intro d x y
  refine ⟨gcd_nonneg_x x, gcd_divides_each x, fun hx => ⟨?_, primitive_part_gcd_one hx⟩,
    vector_eq_gcd_smul_primitive x, ?_, ?_, ?_⟩
  · exact lt_of_le_of_ne (gcd_nonneg_x x) fun h => hx ((gcd_eq_zero_iff_2 x).1 h.symm)
  · rw [norm_neg_gcd_primitive_decomposition]
    simp [squared_norm]
  · rw [dot_product_decomposition_gcd_primitive_decomposition, mul_eq_zero, gcd_eq_zero_iff_2, or_comm]
  · rcases eq_or_ne x 0 with hx | hx
    · have h0 : primitive_part x = 0 := by
        funext i
        simp [primitive_part, hx]
      rw [h0, hx]
    · have hg : 1 ≤ vector_gcd x := lt_of_le_of_ne (gcd_nonneg_x x)
        (fun h => hx ((gcd_eq_zero_iff_2 x).1 h.symm))
      rw [scaling_gcd_primitive_decomposition x]
      have hp := nonneg_gcd_primitive_decomposition (primitive_part x)
      have : 1 ≤ vector_gcd x ^ 2 := one_le_pow₀ hg
      nlinarith

end bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds
