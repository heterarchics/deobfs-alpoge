module

public import Proofs.weighted_sum_truncation
public import Proofs.galois_field_decomposition
public import Proofs.cone_approximation_sieve

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.truncation_and_approximation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_aut_times_bound_le_Z_squared (E : main_structure_spectral_character_approximation L) : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.alg_closure_zmod_p_unitary_approximation_setup ≤ E.Z ^ 2 := by
  have hD : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z := by
    rw [spectral_character_approximation.sieve_data_structure_spectral_character_approximation.cone_approximation_bounds_3.galois_cardinality_equals_discriminant E.w]
    have h5 := E.lower_bound_on_M
    have h1 : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) < ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      exact_mod_cast h1
    linarith [E.pow_le]
  have hK : (E.alg_closure_zmod_p_unitary_approximation_setup : ℝ) ≤ E.Z := by
    have h2 := E.h_n1_lower_bound
    have : E.alg_closure_zmod_p_unitary_approximation_setup ≤ E.g.K := by
      rw [E.frame_K_transformation]
      exact Nat.le_mul_of_pos_left _ (by omega)
    exact le_trans (by exact_mod_cast this) E.lower_monotone_in_level
  have h_z_nonneg : 0 ≤ E.Z := by linarith [E.lower_bound_z]
  calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.alg_closure_zmod_p_unitary_approximation_setup ≤ E.Z * E.Z := mul_le_mul hD hK (Nat.cast_nonneg _) h_z_nonneg
    _ = E.Z ^ 2 := by ring

end spectral_character_approximation.main_structure_spectral_character_approximation.truncation_and_approximation_bounds

end

