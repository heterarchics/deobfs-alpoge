module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.bracket_norm_bounds
public import Proofs.independence_norm_bounds
public import Proofs.projection_norm_lipschitz
public import Proofs.uniform_random_var_equiv
public import Proofs.group_action_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.crt_combining_and_approximation_framework

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem dist_zero_eq_norm_spectral_gap_y_bound (x : w.A.M.F) : dist x 0 = norm_from_origin x := by
  have h := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure x (0 : w.A.M.F)
  rw [norm_eq_zero_iff_normed_cone_structure.2 rfl, inner_zero_right_normed_cone_structure_3] at h
  have h' : dist x 0 ^ 2 = norm_from_origin x ^ 2 := by rw [h]; ring
  exact (pow_left_inj₀ dist_nonneg (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 h'

theorem bound_preserved_under_change {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) {M : ℝ} (hy : ∀ X : product_finite_type → ∀ α, ZMod (q α), uniform_random_variable X → norm_from_origin (y.Y X) ≤ M)
    {X : product_finite_type → ∀ α, ZMod (q' α)} (hX : uniform_random_variable X) : norm_from_origin ((injective_reindex 1 q' y).Y X) ≤ M := by
  obtain ⟨A, hA, h_mul_le_16⟩ := exists_independent_rename (∀ α, ZMod (q α)) hX.1
  have h_analytic_2 : uniform_random_variable (shifted_pair X A) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hA, h_mul_le_16.symm⟩
  have shifted_pair_action_2 : uniform_random_variable (shifted_pair A X) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hA, hX, h_mul_le_16⟩
  have h_approx_cond_14 : uniform_random_variable (shifted_pair (fun o => zmod_shift_add (A o) (X o)) X) :=
    uniform_random_variable.rel_update shifted_pair_action_2 (fun d => Equiv.addRight (fun α => ((d α).val : ZMod (q α))))
  have hB : uniform_random_variable (fun o => zmod_shift_add (A o) (X o)) := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_approx_cond_14).1
  have left_cancellation_x : preserves_truncation X ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A) = 0 :=
    spectral_character_approximation.jacobian_chart_compatibility_lifting.bracket_projection_recovers_original w.A.toadmissible_structure_entropy_decomposition_determinant hX.1 hA.1 h_mul_le_16.symm (zero_norm_implies_special_property (A := w.A) zero_mean_is_zero) (independence_norm_misc.holds_for_zero_good_regime_eventual_bounds X) 1
  have boolean_component_weight : (injective_reindex 1 q' y).Y X =
      preserves_truncation X (y.Y (fun o => zmod_shift_add (A o) (X o)) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A) := by
    show (push (product_structure_qprime_q 1 q' y)).Y X = _
    rw [push_y_evaluates_component _ X A h_analytic_2]
    rfl
  have height_product_bound_height_invariance_and_dependence : dist (y.Y (fun o => zmod_shift_add (A o) (X o)) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A)
      ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A) ≤ dist (y.Y (fun o => zmod_shift_add (A o) (X o))) 0 := by
    have h := entropy_decomposition_determinant.normed_smul_metric_space.op_lipschitz (y.Y (fun o => zmod_shift_add (A o) (X o))) ((1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A)
      (0 : w.A.M.F) ((1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A)
    rwa [dist_self, add_zero] at h
  have hd : dist ((injective_reindex 1 q' y).Y X) 0 ≤ norm_from_origin (y.Y (fun o => zmod_shift_add (A o) (X o))) := by
    rw [boolean_component_weight, ← left_cancellation_x]
    refine (field_lifting_and_implicit_function.map_is_lipschitz_projection_norm_quasirandom_bounds X _ _).trans (height_product_bound_height_invariance_and_dependence.trans (le_of_eq ?_))
    exact dist_zero_eq_norm_spectral_gap_y_bound _
  rw [← dist_zero_eq_norm_spectral_gap_y_bound]
  exact hd.trans (hy _ hB)

end spectral_character_approximation.zmod_equidistribution_main.crt_combining_and_approximation_framework
