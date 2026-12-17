import Proofs.matrix_solution_lift
import Proofs.faithful_rep_decomp

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition.bounded_pseudoinverse_matrix_approx
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix tower_exp_and_integral_bounds IntermediateField Module
open almost_complex_lattice_automorphic.Top.U hiding theta_function_properties_trace_identities_and_valuation_bounds
open almost_complex_lattice_automorphic.W (integrality_conditions_main irreducibility_and_nonzero)
variable {F G : Sc} {R n m : ℕ} {D H : data_bundle_almost_complex_lattice_automorphic}

theorem existence_with_iterated_map (g : fast_growing_structure F) (li : bounded_coefficient_growth F) (at_5 : separable_element F) (sub : integral_basis_change F) (d : bounded_integral_element_bounded_integrality D R) {ι π} (s : Top.U.theta_function_properties_trace_identities_and_valuation_bounds D.L H.L ι π) (e : map_to_real_x π *ᵥ D.y₀ = H.y₀) :
    ∃ (H' : data_bundle_almost_complex_lattice_automorphic) (ι' : _) (π' : _), Top.U.theta_function_properties_trace_identities_and_valuation_bounds D.L H'.L ι' π' ∧ map_to_real_x π' *ᵥ D.y₀ = H'.y₀ ∧ (bounded_integral_element_bounded_integrality H' (F^[6] R) ∧ neighborhood_structure (F^[6] R) π' ∧ neighborhood_structure (F^[6] R) ι') ∧
      ∀ x, π' *ᵥ x = 0 ↔ π *ᵥ x = 0 := by
  obtain ⟨d1, d2⟩ := property_iff.1 d
  obtain ⟨H', β, β', ψ, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T, poly_struct_invariance, p_adic_quotient_comp, h_bound_le_threshold, -⟩ := sub D H _ ι D.y₀ (d1.mono (r_le_f_r g R))
    (rank_in_subset (LinearMap.ker_eq_bot.2 (Function.LeftInverse.injective s.iInf_mem_x))) s.log_house ((at_5 D R _ ⊥ d1).2.1 (by
      rintro x _ ⟨y, rfl⟩; exact ⟨ad H.L ℚ (π *ᵥ x) *ᵥ y, by simp only [mulVecLin_apply, mulVec_mulVec, s.inverse_map_roundtrip]⟩))
    (d2.mono (r_le_f_r g R)) (((s.bounded_of_le ℝ).inverse_map_roundtrip _).trans (by
      rw [mulVec_sub, show map_int_poly_to_rat ℝ π *ᵥ integrality_conditions_main ι _ = _ from (s.bounded_of_le ℝ).iInf_mem_x _, show map_int_poly_to_rat ℝ π *ᵥ _ = _ from e, sub_self, ad_zero_simultaneous_diagonalization_lie, Matrix.mul_zero]))
  have t : Top.U.theta_function_properties_trace_identities_and_valuation_bounds D.L H'.L (ι * β) (β' * π) := ⟨by rw [Matrix.mul_assoc, ← Matrix.mul_assoc π, s.one, Matrix.one_mul, block_matrix_assembly], fun a => by
    rw [← mulVec_mulVec, s.inc, Matrix.mul_assoc ι β, bound_iterated.2.2.1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc β,
      card_le_two_pow_T, Matrix.one_mul], fun a => by rw [Matrix.mul_assoc, s.existence_of_commuting_projection, ← Matrix.mul_assoc, k_leq_R_bound.2.2.1, mulVec_mulVec, Matrix.mul_assoc]⟩
  have q : theta_function_properties_trace_identities_and_valuation_bounds (F (F R)) (ι * β) := h_bound_le_threshold ▸ p_adic_quotient_comp.map (Int.castRingHom ℚ)
  have u := (property_iff.1 poly_struct_invariance).1
  refine ⟨H', _, _, t, by rw [rat_det_mul, ← mulVec_mulVec, e, ← le_two_pow_T, integrality_conditions_main, mulVec_mulVec]; exact (congrArg (· *ᵥ _) ((rat_det_mul _ _).symm.trans
    ((congrArg map_to_real_x block_matrix_assembly).trans coe_matrix_one))).trans (one_mulVec _), ⟨diag_bound_mono (up g R 2 6) poly_struct_invariance, fun i j => relation_B_unique li (iterate_preserves_bound g d.1 5) (u.2.1.trans (up g R 2 5))
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (M_nonsingular H'.mem).isUnit)) ((double_dual_matrix_property g u).mono (up g R 4 5))
      (x := (β' * π)ᵀ j) (fun k => ?_) i, q.mono (up g R 2 6)⟩, fun x => ⟨fun a => ?_, fun a => by rw [← mulVec_mulVec, a, mulVec_zero]⟩⟩
  · have := strong_pred_mul_left g u.1 (((Fintype.card_fin _).trans_le d1.2.1).trans (up g R 0 2)) (M := (ι * β)ᵀ) (fun a b => q b a) (double_dual_matrix_property g d1)
    rw [t.span_eps_image] at this
    exact denominator_monotone (this k j) (up g R 3 5)
  · rw [← Matrix.one_mul π, ← card_le_two_pow_T, Matrix.mul_assoc, ← mulVec_mulVec, a, mulVec_zero]
theorem property_transfer_between_structures_property_transfer_linear_algebra (h : separable_property F G) (li : bounded_coefficient_growth F) (at_5 : separable_element F) (sub : integral_basis_change F) : decomposition_conjecture G := fun _ R d =>
  let ⟨m, l, E, π, ι, a, b⟩ := decomposition_of_identity _ fun _ _ _ => existence_with_iterated_map h.1 li at_5 sub d
  ⟨m, l, E, π, ι, fun j => ⟨diag_bound_mono (h.iterate_le_g_r R 6) (a j).1.1, (a j).2.1, theta_function_properties_trace_identities_and_valuation_bounds.mono (h.iterate_le_g_r R 6) (a j).1.2.1, theta_function_properties_trace_identities_and_valuation_bounds.mono (h.iterate_le_g_r R 6) (a j).1.2.2, (a j).2.2⟩, b⟩

end fast_growing_bounds_algebraic.basis_existence_decomposition.bounded_pseudoinverse_matrix_approx
