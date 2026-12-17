module

public import Proofs.zmod_lift_equidistribution
public import Proofs.zmod_sieve_equidistribution
import Proofs.approximation_discrepancy
import Proofs.zmod_shift_wrap_bounds
import Proofs.constant_map_degeneracy
import Proofs.power_decay_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.log_bounded_inequality

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

theorem main_inequality_with_log_bounds {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) (v : option_int_type) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => add_int_to_zmod Z (T γ)) (indicator_map q' v ρ₀ Y) (scaled_transform_bundle ((r : ℝ≥0) + ρ₀) T) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
  have hR : approximation_properties_and_discrepancy.sparsity_height_conditions v T q q' (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) := by
    exact ⟨Real.rpow_nonneg (le_trans (by positivity) eval2_homogeneous_scaling_compatible_embedding_lifting.1) _, zmod_shift_bounds.sparse_nonzero_count_bound eval2_homogeneous_scaling_compatible_embedding_lifting v T hT hnm,
      zmod_shift_bounds.image_card_log_bound eval2_homogeneous_scaling_compatible_embedding_lifting v T hq hΓ⟩
  have construction_bound := approximation_properties_and_discrepancy.combined_discrepancy_bound (w := w) (q' := q') v ρ₀ Y T (h := fun _ x => x)
    (g := fun i => filter_truncation v i) (fun _ _ => rfl) hR
  have box_extension_bound := matrix_word_data.le_approximate_triangle_y construction_bound (constant_map_degeneracy.add_degeneracy_property (w := w) T r ρ₀)
  have hbij : ∀ γ, Function.Bijective fun Z : (∀ α, ZMod (q' α)) => add_int_to_zmod Z (T γ) := by
    intro γ
    refine ⟨fun Z Z' h => ?_, fun Z => ⟨add_int_to_zmod Z (-T γ), ?_⟩⟩
    · funext α
      have := congrFun h α
      simpa [add_int_to_zmod] using this
    · funext α
      simp [add_int_to_zmod]
  have h_push_eq := matrix_word_data.le_fst_projection (fst_projection_fn := fun Z γ => add_int_to_zmod Z (T γ)) hbij (fun _ _ => rfl) box_extension_bound
  have h_sum_bound_3 := power_decay_bounds.scaled_bound_power_decay_bounds eval2_homogeneous_scaling_compatible_embedding_lifting hρ
  exact matrix_word_data.le_monotone_in_delta h_push_eq (by simpa using h_sum_bound_3)

end spectral_character_approximation.sieve_equidistribution.log_bounded_inequality
