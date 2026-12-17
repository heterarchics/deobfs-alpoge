module

public import Proofs.sieve_construction
public import Proofs.ramified_vanishing_bound
public import Proofs.quadratic_form_ramified_bound
public import Proofs.component_pairing_vanishing

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sieve_weighted_sum_lower_bound_sieve_construction_and_bounds (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ →
      (E.A : ℝ) * norm_from_origin F.Y_sum_component ^ 2 - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.Y_sum_component (E.map_to_X_via_action (base_sieve_def F)) := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := approximation_log_bound.exists_uniform_vanishing_bound (L := L)
  obtain ⟨c₂, h₂⟩ := approximation_log_bound.quadratic_form_lower_bound_ramified_vanishing_bounds hH κ k
  refine ⟨max c₁ c₂, fun E hE F hM => ?_⟩
  have hm := h₁ E (hE.mono (le_max_left _ _)) F
  have hi := h₂ E (hE.mono (le_max_right _ _)) F hM
  have key := (E.S.pair_equiv_fin_mul.inner_product_and_distance_inequality F.Y_sum_component (E.A • base_sieve_def F)).1
  rw [filtration_truncation.zero_vanishing_error_bound.component_vanishing_pairing.pairing_invariant_when_component_zero E.w.toExt hm, inner_smul_right_normed_cone_structure] at key
  exact hi.trans key

end spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds

end
