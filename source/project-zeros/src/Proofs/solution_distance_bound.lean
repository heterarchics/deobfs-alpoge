module

public import Proofs.weighted_smul_module
public import Proofs.closeness_decay_estimates
public import Proofs.isometry_distance_bound
public import Proofs.sieve_inequality_bound
public import Proofs.approx_distance_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.distance_bound_two_solutions

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution spectral_character_approximation.sieve_equidistribution.weighted_module_construction

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem max_identity_for_bounded_d {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) (v : option_int_type) (boolean_component_weight : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.field_sieve_data sc (Q α) (g α))
    (hst : ∀ α, decreasing_truncated_sequence_prop sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (nonvanishing_log_representation : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : product_finite_type → ∀ α, ZMod (Q' α)) (A₁ A₂ : product_finite_type → ∀ α, ZMod (Q α)) (h₁ : uniform_random_variable (shifted_pair X A₁))
    (h₂ : uniform_random_variable (shifted_pair X A₂)) {I I₁ : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I₁)
    (hI : DependsOn (shifted_pair X A₁) (I : Set pair_index_type_entropy_decomposition_determinant)) (hI₁ : DependsOn A₂ (I₁ : Set pair_index_type_entropy_decomposition_determinant)) :
    sc.ω.weight_exception_sum_bound (zmod_equidistribution_main.sieve_decay_power sc 5 / 2) fun P =>
      ∀ E : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable E →
        (∀ α, probability_x (fun o => E o α ≠ slice_by_fixed_q _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) →
        dist (lifted_mean_field v ρ₀ (weighted_smul_module_construction ρ₀ J) (shifted_pair X A₁)) (lifted_mean_field v ρ₀ (weighted_smul_module_construction ρ₀ J) (shifted_pair X A₂)) ≤
          Real.sqrt 2 * norm_from_origin (weighted_sum_module_element (w := w) P ρ₀ A₁) + 4 * zmod_equidistribution_main.sieve_decay_power sc 3 := by
  have hP1 := closeness_estimates.main_closeness_theorem eval2_homogeneous_scaling_compatible_embedding_lifting v boolean_component_weight ρ₀ hρ J hst hg hQ hQ' nonvanishing_log_representation hnm X A₁ h₁
  have hP2 := closeness_estimates.main_closeness_theorem eval2_homogeneous_scaling_compatible_embedding_lifting v boolean_component_weight ρ₀ hρ J hst hg hQ hQ' nonvanishing_log_representation hnm X A₂ h₂
  have hT := sieve_distance_bounds.approximate_distance_inequality eval2_homogeneous_scaling_compatible_embedding_lifting
    (sieve_distance_bounds.main_inequality_sieve eval2_homogeneous_scaling_compatible_embedding_lifting v ρ₀ hρ J nonvanishing_log_representation hnm X A₁ h₁)
    (sieve_distance_bounds.main_inequality_sieve eval2_homogeneous_scaling_compatible_embedding_lifting v ρ₀ hρ J nonvanishing_log_representation hnm X A₂ h₂)
  have h_log_cubed_eq_2 : zmod_equidistribution_main.sieve_decay_power sc 5 / 8 + zmod_equidistribution_main.sieve_decay_power sc 5 / 8 + zmod_equidistribution_main.sieve_decay_power sc 5 / 4 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 / 2 := by linarith
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω hP1 hP2) hT) h_log_cubed_eq_2 ?_
  rintro P - ⟨⟨h1, h2⟩, h3⟩ E hE h_eval_ne_prob
  have d1 := h1 E hE h_eval_ne_prob
  have d2 := h2 E hE h_eval_ne_prob
  have embed_extended_into_augmented := sieve_distance_bounds.distance_bound_via_dependent_sets (w := w) P ρ₀ X A₁ A₂ h₁ h₂ hd hI hI₁
  have h_tau_eq : dist ((w.core P).core_morphism_map (conditional_system_evaluation P sc.n (scaled_weighted_family ρ₀ g) E v ⊞₂ weighted_sum_module_element P ρ₀ A₁))
      ((w.core P).core_morphism_map (conditional_system_evaluation P sc.n (scaled_weighted_family ρ₀ g) E v ⊞₂ weighted_sum_module_element P ρ₀ A₂)) ≤
      dist (weighted_sum_module_element (w := w) P ρ₀ A₁) (weighted_sum_module_element (w := w) P ρ₀ A₂) := by
    rw [(w.core P).core_map_is_isometry.dist_eq]
    calc _ ≤ dist (conditional_system_evaluation (w := w) P sc.n (scaled_weighted_family ρ₀ g) E v) (conditional_system_evaluation (w := w) P sc.n (scaled_weighted_family ρ₀ g) E v) +
          dist (weighted_sum_module_element (w := w) P ρ₀ A₁) (weighted_sum_module_element (w := w) P ρ₀ A₂) := op_lipschitz _ _ _ _
      _ = _ := by rw [dist_self, zero_add]
  have h4 := dist_triangle4 (w.A.field_map P (lifted_mean_field v ρ₀ (weighted_smul_module_construction ρ₀ J) (shifted_pair X A₁)))
    ((w.core P).core_morphism_map (conditional_system_evaluation P sc.n (scaled_weighted_family ρ₀ g) E v ⊞₂ weighted_sum_module_element P ρ₀ A₁))
    ((w.core P).core_morphism_map (conditional_system_evaluation P sc.n (scaled_weighted_family ρ₀ g) E v ⊞₂ weighted_sum_module_element P ρ₀ A₂))
    (w.A.field_map P (lifted_mean_field v ρ₀ (weighted_smul_module_construction ρ₀ J) (shifted_pair X A₂)))
  rw [dist_comm ((w.core P).core_morphism_map (conditional_system_evaluation P sc.n (scaled_weighted_family ρ₀ g) E v ⊞₂ weighted_sum_module_element P ρ₀ A₂))] at h4
  linarith

end spectral_character_approximation.sieve_equidistribution.distance_bound_two_solutions
