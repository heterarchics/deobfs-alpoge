module

public import Proofs.shear_matrix_equidistribution
public import Proofs.rational_bound_inequality

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.rat_bound_upper_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ]

theorem upper_bound_rat_bound_upper_estimates {y : approximation_data_field_sieve_construction w Γ} {R D o : ℝ} (hR : 0 ≤ R) (ho : 0 ≤ o) (h : shift_invariance_bounds y R D o) :
    y_common_value y ≤ R + o := by
  classical
  by_cases hX : ∃ X : product_finite_type → Γ, uniform_random_variable X
  · obtain ⟨X, h_det_unit⟩ := hX
    obtain ⟨y', hy', hd⟩ := h X h_det_unit
    have hn : norm_from_origin y' ≤ R := rat_bound_le_R w hR hy'
    have ht : norm_from_origin (y.Y X) ≤ dist (y.Y X) y' + norm_from_origin y' := dist_triangle _ _ _
    rw [y_common_value_witness y X h_det_unit]
    rw [dist_comm] at hd
    linarith
  · have h0 : y_common_value y = 0 := by
      unfold y_common_value
      exact dite_eq_right_iff.mpr fun h' => absurd h' hX
    rw [h0]
    linarith

end spectral_character_approximation.sieve_construction_estimates.rat_bound_upper_estimates
