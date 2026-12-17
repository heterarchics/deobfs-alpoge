module

public import Proofs.index_pair_compatibility
public import Proofs.approximation_map_existence
public import Proofs.fiber_product_existence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximate_swap
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem approximate_swap_exists : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q q' : ι → ℕ) [∀ z, NeZero (q z)]
      [∀ z, NeZero (q' z)] (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z)), (∀ z, E.good_norm_condition m r (q z)) →
      (∀ z, E.good_norm_condition m r (q' z)) → E.family_independence X →
      ∃ X' : ∀ z, product_finite_type → vec_mod_q E.w.D (q' z), E.family_independence X' ∧
        ∀ z, probability_x (fun o => E.lift_to_power r (X z) o ≠ E.lift_to_power r (X' z) o) ≤ E.sc.τ / 8 := by
  obtain ⟨c, hc⟩ := approximation_map_existence_2.existence_of_approximation_map_approximation_map_existence_3 (L := L)
  refine ⟨c, ?_⟩
  intro E hE ι _ _ m r q q' _ _ X hS hS' hX
  choose Θ h_theta_factorization h_n_le_theta f hf using fun z => hc E hE m r (q z) (q' z) (hS z) (hS' z)
  letI : ∀ z, Fintype (Θ z) := h_theta_factorization
  haveI : ∀ z, Nonempty (Θ z) := h_n_le_theta
  obtain ⟨W, h_ratio_le, hout⟩ := fiber_product_existence.fiber_product_existence_2 Θ f (fun z => (hf z).1) X hX
  refine ⟨fun z o => f z (X z o) (W z o), hout, fun z => (hf z).2 (X z) (W z) ?_⟩
  exact (indep_pi_iff.mp h_ratio_le).1 z

end spectral_character_approximation.main_structure_spectral_character_approximation.approximate_swap

end
