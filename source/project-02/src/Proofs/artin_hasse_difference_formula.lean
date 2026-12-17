module
public import Proofs.artin_hasse_witt_vectors

public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2

open Polynomial

theorem difference_formula_from_coefficients : difference_formula_from_coefficient_properties := by
  intro h_closed_bound good_point_nonzero_eval p _ k _ b ρ hρ
  obtain ⟨b₀, hb⟩ : ∃ b₀, b.coeff 0 = b₀ := ⟨_, rfl⟩
  obtain ⟨ρ₀, h_q_pow_le_rho⟩ : ∃ ρ₀, ρ.coeff 0 = ρ₀ := ⟨_, rfl⟩
  rw [h_q_pow_le_rho] at hρ
  obtain ⟨x, hx⟩ : ∃ x : k[X], C ρ₀⁻¹ * (X - C b₀) = x := ⟨_, rfl⟩
  obtain ⟨is_unit_preserved_under_ring_map, hsymm, aeval_scaling_homogeneous_norm_and_integral_dependence, h_finset_poly_bound, -⟩ := h_closed_bound p Fact.out k[X]
  have hcomp : (fermat_quotient_sum p (X - 1 : k[X]) 1).comp x = fermat_quotient_sum p (x - 1) 1 := by
    have h := is_unit_preserved_under_ring_map k[X] (compRingHom x) (X - 1) 1
    simp only [coe_compRingHom_apply] at h
    rwa [sub_comp, X_comp, one_comp] at h
  have homogeneous_scaling_identity : C ρ₀ * (x - 1) = X - C b₀ - C ρ₀ := by
    rw [← hx, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hρ, C_1, one_mul, mul_one]
  have key : fermat_quotient_sum p (C ρ₀) (C b₀) + fermat_quotient_sum p (X - C b₀ - C ρ₀) (C b₀ + C ρ₀) =
      fermat_quotient_sum p (X - C b₀ - C ρ₀) (C ρ₀) + fermat_quotient_sum p (X - C b₀) (C b₀) := by
    have h := h_finset_poly_bound (C ρ₀) (C b₀) (X - C b₀ - C ρ₀)
    rwa [add_comm (C ρ₀) (C b₀), sub_add_cancel] at h
  have hC : C (fermat_quotient_sum p b₀ ρ₀) = fermat_quotient_sum p (C ρ₀) (C b₀) := by
    rw [hsymm, ← (h_closed_bound p Fact.out k).1 k[X] C]
  unfold witt_polynomial_from_coefficients witt_vector_tate_ratio
  rw [WittVector.add_coeff_zero, (good_point_nonzero_eval p k b ρ).1, hb, h_q_pow_le_rho, hx, hcomp, mul_add, ← C_mul,
    mul_div_cancel₀ _ (pow_ne_zero p hρ), C_pow, ← aeval_scaling_homogeneous_norm_and_integral_dependence, homogeneous_scaling_identity, mul_one, C_add, C_add, hC,
    C_add, sub_add_eq_sub_sub X]
  linear_combination key

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2
