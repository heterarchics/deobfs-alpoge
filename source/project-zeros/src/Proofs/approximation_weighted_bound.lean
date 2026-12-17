module

public import Proofs.diophantine_approximation_stability
public import Proofs.elliptic_curve_approximation

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_and_height_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem defect_term : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r : ℕ) (a s : bounded_measurable_function L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → bounded_measurable_function.is_pull_family E.g m a → bounded_measurable_function.is_pull_family E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ τ j μ, a τ j μ ≤ s τ j μ) → E.closeness_condition m r (E.Z ^ k')⁻¹ s → E.good_norm_condition m r E.top →
      ∀ (D D' A : product_finite_type → vec_mod_q E.w.D E.top) (W : product_finite_type → vec_mod_q E.w.D (E.complement_power E.υ)),
        uniform_random_variable D → uniform_random_variable (shifted_pair W D') → uniform_random_variable A → probability_x (fun ω => E.lift_to_power r D ω ≠ E.lift_to_power r D' ω) ≤ E.sc.τ / 8 →
        probability_x (fun ω => E.w.twisted_module_map 1 A ω ≠ E.w.twisted_module_map 1 W ω + 1 * E.w.twisted_module_map 1 D' ω) ≤ E.sc.τ / 8 →
        automorphism_family_distance m a a - (E.Z ^ k)⁻¹ ≤ inner_product_form (E.eval_S a (E.complement_power E.υ) W ⊞₂ E.eval_S s E.top D) (E.eval_S a E.top A) := by
  exact main_approximation_bound_approximation_bounds_and_height_estimates_3

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_and_height_estimates

end
