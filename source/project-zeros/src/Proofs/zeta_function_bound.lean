module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.bracket_norm_bounds
public import Proofs.admissible_density_projection
public import Proofs.step_function_integration

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem zeta_function_bound_zmod_equidistribution_main (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : w.field_sieve_data sc Q a)
    (ζ ζ' : structure_with_cell_distance_bound w sc q a) : corner_distance_structure ζ.toapproximation_data_field_sieve_construction ζ'.toapproximation_data_field_sieve_construction (2 / sc.T) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have monic_root_height_bound : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    have hs := Real.sq_sqrt (le_trans zero_le_one analytic_approx)
    have hs0 := Real.sqrt_nonneg sc.T
    nlinarith
  have log_q_bound_6 : Real.log Q ≤ sc.T / 2 := pair_second_component.trans monic_root_height_bound
  intro X hX
  obtain ⟨B, h_bounded_2, hBX⟩ := probabilistic_independence_bounds.exists_independent_rename (ZMod Q) hX.1
  have h_proper_action_21 : uniform_random_variable (shifted_pair B X) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_bounded_2, hX, hBX⟩
  have h1 := ζ.cell Q hQ log_q_bound_6 _J B X h_proper_action_21
  have h2 := ζ'.cell Q hQ log_q_bound_6 _J B X h_proper_action_21
  have hm : (ζ.Y X).step_mean = 0 := ζ.mean X hX
  have hm' : (ζ'.Y X).step_mean = 0 := ζ'.mean X hX
  have hmm : (ζ.Y X ⊞₂ ζ'.Y X).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hm, hm', add_zero]
  have hc := spectral_character_approximation.jacobian_chart_compatibility_lifting.bracket_preserves_distance w.A.toadmissible_structure_entropy_decomposition_determinant hX.1 h_bounded_2.1 hBX.symm (zero_norm_implies_special_property (A := w.A) hm)
    (zero_norm_implies_special_property (A := w.A) hm') (zero_norm_implies_special_property (A := w.A) hmm) (ζ.fix X hX) (ζ'.fix X hX) 1
  simp only [one_smul] at hc
  show dist (ζ.Y X) (ζ'.Y X) ≤ 2 / sc.T
  rw [← hc]
  calc dist (ζ.Y X ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) (ζ'.Y X ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B)
      ≤ dist (ζ.Y X ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) (_J.Y (shift_label B (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) +
        dist (_J.Y (shift_label B (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) (ζ'.Y X ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) :=
        dist_triangle _ _ _
    _ ≤ 1 / sc.T + 1 / sc.T := add_le_add (by rw [dist_comm]; exact h1) h2
    _ = 2 / sc.T := by ring

end spectral_character_approximation.zmod_equidistribution_main
