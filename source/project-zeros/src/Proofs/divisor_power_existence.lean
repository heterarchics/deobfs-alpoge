module

public import Proofs.diophantine_approximation_stability
public import Proofs.uniform_random_extension

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.entropy_sieve_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_power_r_divisors (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (q : ι → ℕ)
    [∀ i, NeZero (q i)] (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (hX : E.family_independence X) :
    ∃ (D : ∀ i, product_finite_type → vec_mod_q E.w.D (E.P ^ r)) (H : ∀ i, product_finite_type → vec_mod_q E.w.D (E.complement_power r)),
      uniform_random_variable (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) := by
  obtain ⟨W, hW⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.approximation_distance_bounds_2.extension_of_property
    (Θ := (ι → vec_mod_q E.w.D (E.P ^ r)) × (ι → vec_mod_q E.w.D (E.complement_power r))) (fun ω i => X i ω) hX
  exact ⟨fun i ω => (W ω).1 i, fun i ω => (W ω).2 i, hW⟩

end spectral_character_approximation.main_structure_spectral_character_approximation.entropy_sieve_approximation

end
