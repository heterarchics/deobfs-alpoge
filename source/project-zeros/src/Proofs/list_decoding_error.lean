module

public import Proofs.norm_recurrence_modular_split
public import Proofs.crt_independence_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.list_decoding_error_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.modular_action_structure.modular_frame_parameters

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem list_decoding_error_bound_2 (S : parameter_structure_modular_frame_parameters) {D : Type} [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q] (hq : q ≤ S.Ω)
    (X : product_finite_type → vec_mod_q D q) (hX : uniform_random_variable X) :
    ∃ Lt : local_data_modular_frame_parameters S D, probability_x (fun o => ∃ j, (Lt.select_vector o j).val ≠ (X o j).val) ≤
      Fintype.card D * ((S.Ω : ℝ) - q) / S.Ω := by
  obtain ⟨Θ, _, W, f, h_ratio_le, hf, hpr⟩ := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.extend_independent_tuple_upward hq X hX
  obtain ⟨set_indicator_representation, trunc_error_bound, h_eisenstein_data⟩ := exists_independent_rename
    (vec_mod_q D S.max_power_def × ((j : Fin S.r) → vec_mod_q D (S.N (j + 1))) × (Fin S.r → vec_mod_q D S.frame_determinant_bounded)) (Loc.shifted_pair h_ratio_le.1 h_ratio_le.2.1)
  have hI : Indep (fun o => f (X o) (W o)) set_indicator_representation :=
    h_eisenstein_data.symm.mono (fun ω ω' h => by
      simp only [shifted_pair, Prod.mk.injEq] at h
      rw [h.1, h.2]) (independent_family_measure.indep_self set_indicator_representation)
  exact ⟨⟨fun o => f (X o) (W o), fun o => (set_indicator_representation o).1, fun o => (set_indicator_representation o).2.1, fun o => (set_indicator_representation o).2.2,
    indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨hf, trunc_error_bound, hI⟩⟩, hpr⟩

end spectral_character_approximation.main_structure_spectral_character_approximation.list_decoding_error_bound

end
