module
public import Proofs.absolute_value_place_bounds
public import Proofs.good_reduction_bounds
public import Proofs.fiberwise_height_bounds

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d : ℕ} {Ω ψ φ : Type}

theorem reduced_family_structure.existence_positive_scaling [Finite ψ] [Finite φ] (h_intro_var_48 : main_height_bound_statement_linear_recurrence_and_polynomial_bounds) (hs : s.admissible_data_condition_linear_recurrence_and_polynomial_bounds)
    (V : reduced_family_structure hT s d Ω) (c : extended_structure_with_pivot s ψ φ) (hp : c.power = s.four_sigma_squared)
    (hc : ∀ i, c.lines i = global_covering_structure.lift_index_set_to_sum (c.pivot_target_set i)) {δ : ℝ} (hδ : 0 < δ)
    (F : ∀ o, (V.C o).extended_spectrum_data c (V.lam o) (δ * V.J o)) : ∃ ρ > (0 : ℝ), ∀ o, ρ * V.J o < (V.X o).size := by
  classical
  obtain ⟨t, ht⟩ := V.existence_of_bounded_approximation_sequence hs c hp hδ F
  have hg : (0 : ℝ) < (8 * s.σ.g - 8 : ℕ) := by
    have := s.σ.two_le
    exact_mod_cast (by omega : 0 < 8 * s.σ.g - 8)
  have hK : (0 : ℝ) < 32 * (8 * s.σ.g - 8 : ℕ) := by positivity
  obtain ⟨ρ₀, h_q_pow_le_rho, H⟩ := full_data_linear_recurrence_and_polynomial_bounds.bounded_height_fiberwise_phi (F := fun o => (V.X o).F) (J := V.J) h_intro_var_48 hT
    (fun o => (V.X o).finrank_eq) V.lam_ge_1 c t (fun o => (ht o).1) (div_pos hδ hK)
  set M : ℝ := max 1 (Real.log s.height_bound_expression_linear_recurrence_and_polynomial_bounds) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have m_pos_x : 0 < M := lt_of_lt_of_le one_pos hM1
  refine ⟨ρ₀ / M, div_pos h_q_pow_le_rho m_pos_x, fun o => ?_⟩
  by_contra hlt'
  have hlt := not_lt.mp hlt'
  have left_kernel_of_one_minus_eps : 1 ≤ V.J o := V.lam_ge_1 o
  have hsize : 1 ≤ (V.X o).size := (V.X o).size_L_at_least_one
  have h_prod_le_j : ρ₀ / M * V.J o ≤ ρ₀ * V.J o := by
    gcongr
    exact div_le_self h_q_pow_le_rho.le hM1
  have nonvanishing_log_representation : Real.log s.height_bound_expression_linear_recurrence_and_polynomial_bounds ≤ ρ₀ * V.J o := by
    have h1 : 1 ≤ ρ₀ / M * V.J o := hsize.trans hlt
    have h2 : ρ₀ * V.J o = M * (ρ₀ / M * V.J o) := by field_simp
    rw [h2]
    calc Real.log s.height_bound_expression_linear_recurrence_and_polynomial_bounds ≤ M := le_max_right _ _
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * (ρ₀ / M * V.J o) := by gcongr
  have hm := (ht o).2
  have hf := V.reduced o
  have h_formally_smooth_8 := H o (fun v => .inr ((F o).phi_map v)) (fun w => (F o).spectrum_decomp w.maximalIdeal)
    (((V.X o).degree_le_size.trans hlt).trans h_prod_le_j)
    (fun w z hz => by
      have := hm.finite_place_bounded_by_one_absolute_value_bounds_4 (F o) hc hf w.maximalIdeal z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => (hm.infinite_place_bounded (F o) hc hf v z hz).trans
      ((Real.le_exp_log _).trans (Real.exp_le_exp.mpr nonvanishing_log_representation)))
  rw [hm.regulator_log_identity (F o)] at h_formally_smooth_8
  have cl_plus_aj_bound := (F o).modified_energy_functional
  have hd : (1 : ℝ) ≤ d := by
    rw [← (V.X o).finrank_eq]
    exact_mod_cast Module.finrank_pos
  have hnn : 0 ≤ δ * V.J o / (32 * (8 * s.σ.g - 8 : ℕ)) := by positivity
  have : δ / (32 * (8 * s.σ.g - 8 : ℕ)) * V.J o ≤ d * (Real.log (F o).q - 2 * Real.log (F o).U) := by
    calc δ / (32 * (8 * s.σ.g - 8 : ℕ)) * V.J o = δ * V.J o / (32 * (8 * s.σ.g - 8 : ℕ)) := by ring
      _ ≤ 1 * (δ * V.J o / (32 * (8 * s.σ.g - 8 : ℕ))) := (one_mul _).ge
      _ ≤ d * (Real.log (F o).q - 2 * Real.log (F o).U) := by gcongr
  linarith

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
