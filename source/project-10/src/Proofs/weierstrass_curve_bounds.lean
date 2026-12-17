module
public import Proofs.derivative_height_conjectures

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real CongruenceSubgroup

private theorem c4_c6_max_formula (W : WeierstrassCurve ℤ) :
    curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) =
      max (|(W.map (Int.castRingHom ℝ)).c₄| ^ 3) ((W.map (Int.castRingHom ℝ)).c₆ ^ 2) := by
  simp only [curve_invariant_max_norm, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Int.coe_castRingHom,
    Complex.norm_intCast, sq_abs]

private theorem c4_c6_max_positive_valuation_height_bounds_5_2 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) := by
  rw [c4_c6_max_formula]
  simp only [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Int.coe_castRingHom]
  by_cases h4 : W.c₄ = 0
  · have reduction_coordinate_height_dichotomy : W.c₆ ≠ 0 := by
      intro reduction_coordinate_height_dichotomy
      apply hΔ
      have h := W.c_relation
      rw [h4, reduction_coordinate_height_dichotomy] at h
      norm_num at h
      exact h
    have a6_ne_zero : (W.c₆ : ℝ) ≠ 0 := by exact_mod_cast reduction_coordinate_height_dichotomy
    exact lt_max_of_lt_right (by positivity)
  · have h_a4_ne_zero : (W.c₄ : ℝ) ≠ 0 := by exact_mod_cast h4
    exact lt_max_of_lt_left (pow_pos     (abs_pos.mpr h_a4_ne_zero) 3)

private theorem lower_bound_c4_c6_times_omega (algebra_map_injective : height_lower_bound_c4_c6) (hSP : lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2)
    {W : WeierstrassCurve ℤ} {L : PeriodPair} (hΔ : W.Δ ≠ 0)
    (hL : period_pair_matches_invariants (W.map (Int.castRingHom ℂ)) L) {Ω : ℝ}
    (sym_implies : Ω = real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) ∨ ∃ ω ∈ L.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) :
    1 / 3 ≤ curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω := by
  have h_u_pos := c4_c6_max_positive_valuation_height_bounds_5_2 W hΔ
  set S := curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) with hS
  have bounded_integral_power_and_root : 0 < S ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos h_u_pos _
  have hneg : S ^ (-(1 / 12 : ℝ)) = (S ^ (1 / 12 : ℝ))⁻¹ := Real.rpow_neg h_u_pos.le _
  have ideal_restriction_norm_bound : 1 / 3 * (S ^ (1 / 12 : ℝ))⁻¹ ≤ Ω := by
    rcases sym_implies with rfl | ⟨ω, hω, h_orthogonal_nilpotent, rfl⟩
    · have h_inv_aeval_in_r : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
        rw [WeierstrassCurve.map_Δ]
        simpa using hΔ
      have h := algebra_map_injective _ h_inv_aeval_in_r
      rwa [← c4_c6_max_formula W, ← hS, hneg] at h
    · have h := hSP _ L hL ω hω h_orthogonal_nilpotent
      rw [hneg] at h
      have hinv : 0 ≤ (S ^ (1 / 12 : ℝ))⁻¹ := inv_nonneg.mpr bounded_integral_power_and_root.le
      linarith
  calc (1 / 3 : ℝ) = S ^ (1 / 12 : ℝ) * (1 / 3 * (S ^ (1 / 12 : ℝ))⁻¹) := by
        rw [mul_left_comm, mul_inv_cancel₀ bounded_integral_power_and_root.ne', mul_one]
    _ ≤ S ^ (1 / 12 : ℝ) * Ω := mul_le_mul_of_nonneg_left ideal_restriction_norm_bound bounded_integral_power_and_root.le

theorem main_result_53 : main_theorem_implication_chain_valuation_height_bounds_5_6 := by
  intro delta_mul_integral hCoeff h_main_bound algebra_map_injective hSP r δ hδ
  obtain ⟨C, hC⟩ := h_main_bound r δ hδ
  refine ⟨3 * max C 0, ?_⟩
  intro W L M f G θ h_sequence_prop hG hadm Ω sym_implies
  obtain ⟨hΔ, exists_orthogonal_nilpotent_element, hL, hM, hf⟩ := h_sequence_prop
  have hE := delta_mul_integral W hΔ exists_orthogonal_nilpotent_element
  have hbound := hC M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hadm
  have group_inclusion_hypothesis := lower_bound_c4_c6_times_omega algebra_map_injective hSP hΔ hL sym_implies
  have katz_pos_rpow : 0 ≤ (M : ℝ) ^ (θ + δ) := Real.rpow_nonneg (Nat.cast_nonneg M) _
  have hK : 0 ≤ 3 * max C 0 * (M : ℝ) ^ (θ + δ) :=
    mul_nonneg (mul_nonneg (by norm_num) (le_max_right C 0)) katz_pos_rpow
  calc ‖iteratedDeriv r G 1‖ ≤ C * (M : ℝ) ^ (θ + δ) := hbound
    _ ≤ max C 0 * (M : ℝ) ^ (θ + δ) := mul_le_mul_of_nonneg_right (le_max_left C 0) katz_pos_rpow
    _ = 3 * max C 0 * (M : ℝ) ^ (θ + δ) * (1 / 3) := by ring
    _ ≤ 3 * max C 0 * (M : ℝ) ^ (θ + δ) *
          (curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω) :=
        mul_le_mul_of_nonneg_left group_inclusion_hypothesis hK
    _ = _ := by ring

end valuation_height_bounds_4
