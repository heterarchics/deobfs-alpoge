module

public import Proofs.zmod_lift_equidistribution
public import Proofs.zmod_sieve_equidistribution
public import Proofs.approximation_discrepancy
public import Proofs.zmod_shift_wrap_bounds
public import Proofs.power_decay_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.main_approximation_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

theorem main_approximation_bound_main_approximation_bound_2 {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) (v : option_int_type) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => add_int_to_zmod Z (T γ)) (indicator_map q' v ρ₀ Y) (mk_tower_field r v ρ₀ T) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
  have hR : approximation_properties_and_discrepancy.sparsity_height_conditions v T q q' (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) :=
    ⟨Real.rpow_nonneg (le_trans (by positivity) eval2_homogeneous_scaling_compatible_embedding_lifting.1) _, zmod_shift_bounds.sparse_nonzero_count_bound eval2_homogeneous_scaling_compatible_embedding_lifting v T hT hnm,
      zmod_shift_bounds.image_card_log_bound eval2_homogeneous_scaling_compatible_embedding_lifting v T hq hΓ⟩
  have h1 := approximation_properties_and_discrepancy.combined_discrepancy_bound (w := w) (q' := q') v ρ₀ Y T (fun i => filter_truncation v i) (fun _ x => x)
    (fun _ _ => rfl) hR
  have hN : corner_distance_structure (add (pairing_pattern_structure.fiber_partition_decomposition.Z_F_property (fun i => pairing_pattern_structure.fiber_partition_decomposition.fiber_indicator_fiber_partition_decomposition 1 fun γ => filter_truncation v i (T γ)) r)
      (pairing_pattern_structure.fiber_partition_decomposition.fiber_indicator_fiber_partition_decomposition ρ₀ T)) (mk_tower_field (w := w) r v ρ₀ T) 0 := by
    have := approximation_properties_and_discrepancy.distance_triangle
      (corner_distance_structure.add (approximation_properties_and_discrepancy.approximation_symmetry (pairing_pattern_structure.fiber_partition_decomposition.main_decomposition_m r v T))
        (approximation_properties_and_discrepancy.equal_implies_zero_approximation (y := pairing_pattern_structure.fiber_partition_decomposition.fiber_indicator_fiber_partition_decomposition ρ₀ T) fun _ _ => rfl))
      (approximation_properties_and_discrepancy.equal_implies_zero_approximation (y' := mk_tower_field (w := w) r v ρ₀ T) fun X _ => by
        simp only [add, approximation_data_field_sieve_construction.cycle_add, pairing_pattern_structure.fiber_partition_decomposition.fiber_indicator_y_eval]
        rfl)
    simpa using this
  have h0 : ∀ γ, Function.Bijective fun Z : (∀ α, ZMod (q' α)) => add_int_to_zmod Z (T γ) := fun γ => by
    rw [← Finite.injective_iff_bijective]
    intro Z₁ Z₂ h
    funext α
    have := congrFun h α
    simpa [add_int_to_zmod] using this
  have h3 := le_fst_projection (fst_projection_fn := fun Z γ => add_int_to_zmod Z (T γ)) h0 (fun _ _ => rfl) (le_approximate_triangle_y h1 hN)
  refine le_monotone_in_delta h3 ?_
  have := power_decay_bounds.scaled_bound_power_decay_bounds eval2_homogeneous_scaling_compatible_embedding_lifting hρ
  linarith

end spectral_character_approximation.sieve_equidistribution.main_approximation_bound
