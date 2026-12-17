module
public import Proofs.valuation_ordering_property
public import Proofs.product_metric_distance
public import Proofs.independent_family_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.main_approximation_error_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem product_family_property_lift {N : ℕ} {Γ : Type} [Fintype Γ] {F : Fin N → approximation_data_field_sieve_construction w Γ} {S Λ e : ℝ}
    (h : ∀ l, valuation_ordering_property (F l) S Λ e) : valuation_ordering_property (approximation_data_field_sieve_construction.iInf_mem_x F) S (N * Λ) (N * e) := by
  intro X X' hX hX' τ g_nonzero_tau hτ1 hpr
  have h_aeval_zero_2 : ∀ l, uniform_random_variable fun o => X o l := fun l =>
    ((indep_pi_iff (E := fun l o => X o l)).mp hX).1 l
  have h_proper_analytic_42 : ∀ l, uniform_random_variable fun o => X' o l := fun l =>
    ((indep_pi_iff (E := fun l o => X' o l)).mp hX').1 l
  have h_prob_bound_10 : ∀ l, probability_x (fun o => X o l ≠ X' o l) ≤ τ := fun l =>
    le_trans (measureReal_mono fun o (ho : X o l ≠ X' o l) (hc : X o = X' o) => ho (congrFun hc l)) hpr
  have hl : ∀ l, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l) ≤ e + Λ * sqrt_three_tau_power_plus_tau_h τ S :=
    fun l => h l _ _ (h_aeval_zero_2 l) (h_proper_analytic_42 l) τ g_nonzero_tau hτ1 (h_prob_bound_10 l)
  show dist (approximation_data_field_sieve_construction.max_of_equivariance_maps F X) (approximation_data_field_sieve_construction.max_of_equivariance_maps F X') ≤ N * e + N * Λ * sqrt_three_tau_power_plus_tau_h τ S
  unfold approximation_data_field_sieve_construction.max_of_equivariance_maps
  refine (product_metric_distance_bounds.product_metric_dist_bound_crt_reconstruction_and_entropy _ _ _).trans ?_
  calc ∑ l ∈ Finset.univ, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l)
      ≤ ∑ _l : Fin N, (e + Λ * sqrt_three_tau_power_plus_tau_h τ S) := Finset.sum_le_sum fun l _ => hl l
    _ = N * e + N * Λ * sqrt_three_tau_power_plus_tau_h τ S := by simp; ring

end spectral_character_approximation.main_sieve_estimate.main_approximation_error_bound
