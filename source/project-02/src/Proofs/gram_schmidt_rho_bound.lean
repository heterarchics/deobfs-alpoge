import Proofs.gram_schmidt_properties
import Proofs.gram_schmidt_norm_bound

namespace bounded_height_framework.algebraic_number_theory_minkowski
open scoped InnerProductSpace
open InnerProductSpace Submodule

theorem gram_schmidt_bound_via_rho_unconditional : gram_schmidt_bound_via_rho_algebraic_number_theory_minkowski_2 := by
  intro E _ _ d b ρ hb h_k_lt_z hρ i
  have hi : (i : ℕ) < d := i.isLt
  obtain ⟨j, hj⟩ : ∃ j : Fin d, (j : ℕ) = d - 1 := ⟨⟨d - 1, by omega⟩, rfl⟩
  have hij : i ≤ j := by rw [Fin.le_def]; omega
  have hm : (j : ℕ) - i + 1 = d - i := by omega
  have h_card_icc : Finset.Icc i j = Finset.Ici i := by
    ext k
    have := k.isLt
    simp only [Finset.mem_Icc, Finset.mem_Ici, Fin.le_def]
    omega
  have gram_schmidt_norm_bound := gram_schmidt_norm_inequality b hb h_k_lt_z i j hij
  rw [hm, h_card_icc] at gram_schmidt_norm_bound
  obtain ⟨y, h_norm_bound_2, hy0, integer_vector_norm_bound, h_place_attained⟩ := exists_integer_vector_norm_bound b hb i
  set m := d - (i : ℕ)
  set A := ‖gramSchmidt ℝ b i‖
  set P := ∏ k ∈ Finset.Ici i, ‖gramSchmidt ℝ b k‖
  have floor_log_pos : 0 < m := by omega
  have hA : 0 ≤ A := norm_nonneg _
  have hY : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have key : (‖y‖ * A) ^ m ≤ (m : ℝ) ^ m := by
    calc (‖y‖ * A) ^ m = ‖y‖ ^ m * A ^ m := mul_pow _ _ _
      _ ≤ ‖y‖ ^ m * (√(m : ℝ) ^ m * P) := by gcongr
      _ = √(m : ℝ) ^ m * (‖y‖ ^ m * P) := by ring
      _ ≤ √(m : ℝ) ^ m * √(m : ℝ) ^ m := by gcongr
      _ = (m : ℝ) ^ m := by rw [← mul_pow, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hyA : ‖y‖ * A ≤ m :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) floor_log_pos.ne').mp key
  have h1 := hρ y h_norm_bound_2 hy0 integer_vector_norm_bound
  have rho_pos : 0 < ρ := by
    by_contra h
    have := not_lt.mp h
    nlinarith
  have h_half_dim : (m : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d i
  calc A ≤ A * (ρ * ‖y‖) := le_mul_of_one_le_right hA h1
    _ = ρ * (‖y‖ * A) := by ring
    _ ≤ ρ * m := by gcongr
    _ ≤ d * ρ := by nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski
