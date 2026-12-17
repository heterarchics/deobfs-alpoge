import Proofs.transcendence_conditions
import Proofs.valuation_height_bounds_3

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.valuation_height_bounds
open MvPolynomial Set

theorem inner_product_pderiv_identity_from_hypotheses (range_x_subset_elim_x_y : transcendence_main_conjectures.poly_property_implication) (irreducibility_preservation_instance : transcendence_main_conjectures.irreducibility_preservation_and_prime_ideals) (pair_eliminate : derivation_frame_existence.primcodable_structure.closure_under_arithmetic) : transcendence_main_conjectures.main_implication_chain_three_transcendence_main_conjectures := by
  rintro ⟨c, cc, hc⟩ parametric_martin_masser_conjecture_holds_parametric_martin_masser ⟨B, tower_height_base, hB⟩
  obtain ⟨R, nat_matrix_to_real, hR⟩ := range_x_subset_elim_x_y
  have c1 : Computable fun s => (s + 1) * (c s + 1) := ((pair_eliminate _ _).2 Computable.succ (Computable.succ.comp cc)).2.1
  refine ⟨fun s => B ((s + 1) * (c s + 1) + R ((s + 1) * (c s + 1))), tower_height_base.comp ((pair_eliminate _ _).2 c1 (nat_matrix_to_real.comp c1)).1, ?_⟩
  rintro s K _ _ - n compact_support_fderiv_norm z D l u n0 G_composition top ⟨P, P0, Ps, transcendence_degree_inequalities⟩ ⟨integral_operator_analytic, u0, unit_determinant_in_group, algebraic_dependence_scaling_algebraic_dependence_bounds⟩ fin_function_fin_equiv_combinatorics
  obtain ⟨χ, ir, root_adjoin_bound, id⟩ := gen irreducibility_preservation_instance G_composition.tb.1 P0 transcendence_degree_inequalities
  obtain ⟨b, span_2, real_span_lie⟩ := hc s n compact_support_fderiv_norm χ (root_adjoin_bound.trans Ps) ir
  obtain ⟨M, graded_module_and_diophantine_approximation, A, dA, sum_is_type_fn, variable_radius_two, φ, phi_is_nonzero, hφ⟩ := parametric_martin_masser_conjecture_holds_parametric_martin_masser K n b z χ id real_span_lie
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (s + 1) * (c s + 1) := ⟨_, rfl⟩
  have t1 : s + 1 ≤ τ := hτ ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have t2 : c s + 1 ≤ τ := hτ ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have bound_on_bind_one_pow_height_bound_parameters : s * (c s + 1) ≤ τ := hτ ▸ Nat.mul_le_mul_right _ (Nat.le_succ s)
  have symplectic_action_implies_matrix_en : b * (n + 1) ≤ τ := hτ ▸ (Nat.mul_comm _ _).trans_le (Nat.mul_le_mul (Nat.succ_le_succ compact_support_fderiv_norm) (span_2.trans (Nat.le_succ _)))
  have e_two_arg_function : aeval z (A 0) ≠ 0 := fun e => (sum_is_type_fn 0).1 (div_eq_zero_iff.2 (.inl e))
  have da_exists : ∀ i, (A i).totalDegree ≤ c s + 1 := fun i => (dA i).trans (by omega)
  have r := hR τ ℂ (n + 1) (by omega) _ K z (fun i => if h : i.1 < M + 1 then A ⟨i, h⟩ else 0) (A 0) ⟨{χ}, fun Q q => (mem_singleton_iff.1 q).symm ▸ by omega, rfl⟩ (rational_theta_series id)
    (fun i => by
      split_ifs
      · exact (da_exists _).trans t2
      · exact totalDegree_zero.trans_le (Nat.zero_le _)) ((da_exists _).trans t2)
  show l ≤ B ((s + 1) * (c s + 1) + R ((s + 1) * (c s + 1)))
  rw [← hτ]
  refine (Nat.le_mul_of_pos_right l (Nat.succ_pos (c s))).trans (hB (τ + R τ) ℂ K G_composition.fg (Fin n) _ D G_composition inferInstance ⟨⟨0, n0⟩⟩ (M + 1) (by omega) _ (l * (c s + 1))
    (aeval z (A 0) * u ^ (c s + 1)) ⟨0, div_self e_two_arg_function⟩ (top_le_iff.1 (top.ge.trans (IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 variable_radius_two)))) sum_is_type_fn
    (rel r (Nat.le_add_left _ _) (range_subset_iff.2 fun i => ⟨⟨i, by omega⟩, by simp only [i.2, dif_pos]⟩) (by rw [Fintype.card_fin, Fintype.card_fin]; omega))
    ⟨Nat.mul_pos integral_operator_analytic (Nat.succ_pos _), mul_ne_zero e_two_arg_function (pow_ne_zero _ u0), gt_implies_trivial_gt unit_determinant_in_group _ _ fun O o => isomorphic_extension_criterion o z da_exists (da_exists 0), fun j ring_int_embedding => ?_⟩ fun m m0 => ?_)
  · rw [mul_assoc]
    refine (algebraic_dependence_scaling_algebraic_dependence_bounds _ (Nat.mul_pos (Nat.succ_pos _) ring_int_embedding)).trans (Nat.pow_le_pow_left ?_ _)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (bound_on_bind_one_pow_height_bound_parameters.trans (Nat.le_add_right _ _))
  · obtain ⟨g, g_at_base, hg⟩ := fin_function_fin_equiv_combinatorics trivial m m0
    have := gt_implies_trivial_gt hg (φ ^ (n + 1)) 1 (w' := fun O => derivation_approximation_framework.ht (fun i => aeval z (A i) / aeval z (A 0)) O ^ (τ + R τ)) fun O o => by
      rw [pow_one, map_pow, ← mul_pow]
      refine (pow_le_pow_left' (hφ O o) _).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_right' (one_2 _ O) (symplectic_action_implies_matrix_en.trans (Nat.le_add_right _ _))
    rw [mul_one] at this
    exact ⟨_, mul_ne_zero (pow_ne_zero _ phi_is_nonzero) (pow_ne_zero _ g_at_base), this⟩
end transcendence_main_conjectures.valuation_height_bounds
