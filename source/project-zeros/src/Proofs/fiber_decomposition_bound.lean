module

public import Proofs.covering_constants_existence
public import Proofs.l_function_sum_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem fiber_decomposition_bound_under_field_hypotheses (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) (hR : main_independence_existence L) (hC : smooth_sum_bound_property (arith_frob_density L)) : fiber_decomposition_bound_statement L := by
  intro w₀ β₀ beta_ne_zero one_le_exp_beta
  obtain ⟨K₀, Q, cH, h_defect_zero⟩ := existence_of_constants_for_covering hH hR hC
  refine ⟨K₀, Fintype.card (L ≃ₐ[ℚ] L) * Real.log Q, 12, fun a => ?_⟩
  by_cases ha : 0 ≤ a
  · obtain ⟨c₀, log_bound_8⟩ := full_sieve_construction.sieve_point_approximation_and_distance hH hR hC β₀ 12 a K₀ Q cH
    obtain ⟨scalar_multiple_of_set_sequence, cubic_degree_bound_bounded_height_framework, c₁, c_one_exists⟩ := h_defect_zero β₀ 12 a beta_ne_zero one_le_exp_beta le_rfl ha c₀
    refine ⟨c₁, fun B => ?_⟩
    obtain ⟨x₁, hx₁⟩ := c_one_exists c₁ le_rfl B
    obtain ⟨x₂, hx₂⟩ := log_bound_8 c₀ le_rfl scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c₁ B
    refine ⟨max x₁ x₂, ?_⟩
    intro x hx η eta_le_one h_lift_solution K hK w _ sc h hS q _ integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one N I block_diagonal_matrix_house_bound_infrastructure hN hI h_reindex start num ψ hψ hnum psi_zero_eq hst hap D J
      h_final_bound_6
    let tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ 12 a c₁ B :=
      { x := x, η := η, K := K, w := w, sc := sc, h := h, q := q, q_ne_zero_2 := inferInstance, N := N, I := I,
        block_diagonal_matrix_house_bound_infrastructure := block_diagonal_matrix_house_bound_infrastructure, start := start, num := num, ψ := ψ, D := D, J := J, eta_lower_bound_2 := eta_le_one, eta_bound_7 := h_lift_solution, frame_K_transformation := hK,
        transcendental_adjoin_dedekind_finite := hS, x_sq_log_bound := integral_valued_implies_bounded_denominator, log_cubic_upper_bound_nested_product_and_log_cubic_bounds := norm_inv_two_rat_le_one, lattice_norm_exp_bound := hN, principal_ideal_in_integral_closure := hI, fiber_card_bound_2 := h_reindex, psi_upper_bound := hψ,
        num_le := hnum, ψ_zero := psi_zero_eq, sup_exp_bound_upper_bound := hst, reduced_matrix_construction := hap, large_sieve_cond := h_final_bound_6 }
    by_cases hI0 : I = 0
    · exact sieve_data_spectral_character_approximation.sum_bound_with_vanishing_index tendsto_to_zero_transverse_tendsto hI0 K₀ _
    · obtain ⟨R⟩ := hx₁ tendsto_to_zero_transverse_tendsto (le_of_max_le_left hx) (Nat.one_le_iff_ne_zero.mpr hI0)
      exact hx₂ tendsto_to_zero_transverse_tendsto R (le_of_max_le_right hx)
  · refine ⟨0, fun B => ⟨1, ?_⟩⟩
    intro x hx η eta_le_one h_lift_solution
    have h1 : (1 : ℝ) ≤ x ^ (-a) := Real.one_le_rpow hx (by linarith)
    linarith

end spectral_character_approximation
