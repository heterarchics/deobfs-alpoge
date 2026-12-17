module

public import Proofs.decomposition_strategy_data
public import Proofs.negated_sign_distance_bound
public import Proofs.independent_component_bounds
public import Proofs.metric_approximation_bounds
public import Proofs.entropy_mutual_info_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main spectral_character_approximation.independent_component_distance_bounds

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {to_onnf_abbrev : Parameters} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

namespace zmod_cast_identity

theorem neg_one_minus_y_cast_zmod {Q : ℕ} (y : ZMod q) :
    ((((-1 - y).val : ℤ)) : ZMod Q) = (q : ZMod Q) - 1 - (((y.val : ℤ)) : ZMod Q) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hm1 : ((-1 : ZMod q)).val = q - 1 := by
    have e : (-1 : ZMod q) = ((q - 1 : ℕ) : ZMod q) := by
      rw [Nat.cast_sub hq, ZMod.natCast_self]
      ring
    rw [e, ZMod.val_cast_of_lt (by omega)]
  have h := ZMod.val_add y (-1 - y)
  rw [show y + (-1 - y) = -1 by ring, hm1] at h
  have hy := ZMod.val_lt y
  have hz := ZMod.val_lt (-1 - y)
  have hsum : (-1 - y).val + y.val + 1 = q := by
    by_cases hs : y.val + (-1 - y).val < q
    · rw [Nat.mod_eq_of_lt hs] at h
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
  have hc := congrArg (Nat.cast : ℕ → ZMod Q) hsum
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hc
  rw [Int.cast_natCast, Int.cast_natCast]
  linear_combination hc

end zmod_cast_identity

theorem dist_negated_y_bound (hT : zmod_equidistribution_main.sieve_condition sc) {a : ℕ → ℝ → ℝ≥0} {Q : ℕ} [NeZero Q] (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : w.field_sieve_data sc Q a) {ζ : structure_with_cell_distance_bound w sc q a} (hζ : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ)
    {Y : product_finite_type → ZMod q} (hY : uniform_random_variable Y) :
    dist (ζ.Y fun o => -1 - Y o) (ζ.Y Y) ≤ 2 / sc.T + 100 * sc.e := by
  classical
  have valuation_subring_integral : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have log_upper_bound_3 : Real.log Q ≤ sc.T / 2 := by
    have h1 := auxiliary_scalar_inequalities.T_pow_one_thousandth_le_T hT
    have h0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg valuation_subring_integral _
    linarith
  obtain ⟨B, hB, h_sl3_instance⟩ := exists_independent_rename (ZMod Q) hY.1
  obtain ⟨h_upper_unipotent_4, upper_unipotent_witness⟩ := Indep.rel_update hY h_sl3_instance.symm fun _ : ZMod Q => Equiv.subLeft (-1 : ZMod q)
  obtain ⟨Y', h_def_y⟩ : ∃ Y' : product_finite_type → ZMod q, Y' = fun o => -1 - Y o := ⟨_, rfl⟩
  have h_proper_action_4 : uniform_random_variable Y' := by rw [h_def_y]; exact h_upper_unipotent_4
  have h_indep_45 : Indep Y' B := by rw [h_def_y]; exact upper_unipotent_witness
  obtain ⟨proper_analytic_data_4, h_upper_unipotent_5⟩ := Indep.rel_update hB h_sl3_instance fun _ : ZMod q => Equiv.subLeft (1 - (q : ZMod Q))
  obtain ⟨B', abs_value_witness⟩ : ∃ B' : product_finite_type → ZMod Q, B' = fun o => 1 - (q : ZMod Q) - B o := ⟨_, rfl⟩
  have proper_analytic_data_16 : uniform_random_variable B' := by rw [abs_value_witness]; exact proper_analytic_data_4
  have indep_proof : Indep B' Y := by rw [abs_value_witness]; exact h_upper_unipotent_5
  obtain ⟨deriv_u_eq_one, -⟩ := Indep.rel_update proper_analytic_data_16 indep_proof fun y : ZMod q => Equiv.addRight (((y.val : ℤ)) : ZMod Q)
  have h_applied_9 : uniform_random_variable (shift_label B' (lift_vec_to_O Y)) := deriv_u_eq_one
  have shifted_pair_indep_2 : uniform_random_variable (shifted_pair B' Y) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨proper_analytic_data_16, hY, indep_proof⟩
  have h_proper_analytic_16 : uniform_random_variable (shifted_pair B Y') := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hB, h_proper_action_4, h_indep_45.symm⟩
  have hshift : shift_label B (lift_vec_to_O Y') = fun o => -(shift_label B' (lift_vec_to_O Y) o) := by
    rw [h_def_y, abs_value_witness]
    funext o
    simp only [shift_label, lift_vec_to_O]
    rw [zmod_cast_identity.neg_one_minus_y_cast_zmod]
    ring
  have h_kernel_bound_2 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B' = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B := by
    refine W_eq_of_mutual_equiv (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · rw [abs_value_witness]
      exact congrArg (fun b => 1 - (q : ZMod Q) - b) h
    · rw [abs_value_witness] at h
      simpa only [sub_right_inj] using h
  set frobenius_lift_theta_axioms_bundle := kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B with h_witness_60
  have c1 : dist (_J.Y (shift_label B (lift_vec_to_O Y')) ⊞₂ frobenius_lift_theta_axioms_bundle) (ζ.Y Y' ⊞₂ frobenius_lift_theta_axioms_bundle) ≤ 1 / sc.T := ζ.cell Q hQ log_upper_bound_3 _J B Y' h_proper_analytic_16
  have c2 := ζ.cell Q hQ log_upper_bound_3 _J B' Y shifted_pair_indep_2
  rw [h_kernel_bound_2] at c2
  have matrix_divisibility_implies_subspace_preservation := dist_negated_sign_bound hT pair_second_component _J h_applied_9
  rw [← hshift] at matrix_divisibility_implies_subspace_preservation
  have avg_point_eq : dist (_J.Y (shift_label B (lift_vec_to_O Y')) ⊞₂ frobenius_lift_theta_axioms_bundle) (_J.Y (shift_label B' (lift_vec_to_O Y)) ⊞₂ frobenius_lift_theta_axioms_bundle) ≤ 100 * sc.e := by
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact matrix_divisibility_implies_subspace_preservation
  have key : dist (ζ.Y Y' ⊞₂ frobenius_lift_theta_axioms_bundle) (ζ.Y Y ⊞₂ frobenius_lift_theta_axioms_bundle) ≤ 2 / sc.T + 100 * sc.e := by
    have t := dist_triangle4 (ζ.Y Y' ⊞₂ frobenius_lift_theta_axioms_bundle) (_J.Y (shift_label B (lift_vec_to_O Y')) ⊞₂ frobenius_lift_theta_axioms_bundle) (_J.Y (shift_label B' (lift_vec_to_O Y)) ⊞₂ frobenius_lift_theta_axioms_bundle)
      (ζ.Y Y ⊞₂ frobenius_lift_theta_axioms_bundle)
    rw [dist_comm] at c1
    have h2 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [h2]
    linarith
  have h_measurable_16 : measurable_wrt Y' Y := by
    intro ω ω' h
    rw [h_def_y]
    exact congrArg (fun y => -1 - y) h
  have fx : stabilizer_of_coloring Y (ζ.Y Y') := metric_approximation_bounds.dense_map_preserves_approx h_measurable_16 (ζ.fix Y' h_proper_action_4)
  have fx' : stabilizer_of_coloring Y (ζ.Y Y) := ζ.fix Y hY
  have hc := dist_preserved_by_independent_shift (w := w) h_sl3_instance.symm (ζ.mean Y' h_proper_action_4) (ζ.mean Y hY) fx fx' (W_Z_satisfies_predicate hB.1)
  rw [hc, h_def_y] at key
  exact key

end spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation
