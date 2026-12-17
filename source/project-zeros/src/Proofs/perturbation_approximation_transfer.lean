module

public import Proofs.sieve_cone_construction
public import Proofs.weighted_prime_exception_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.perturbation_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem perturbation_preserves_approximation_perturbation_approximation {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {y : w.W.M.F} {x x' : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ η ε : ℝ} (hc : approximation_bound_exists_sieve_cone_convolution_main_constructions w ω y x e δ) (hx : ∀ P ∈ ω.S, dist (x P) (x' P) ≤ η) (hη : 0 ≤ η)
    (hle : δ + η ≤ ε) : approximation_bound_exists_sieve_cone_convolution_main_constructions w ω y x' e ε := by
  obtain ⟨g, hg0, independent_on_Z, hm⟩ := hc
  refine ⟨g, hg0, independent_on_Z, prime_weight_structure.weight_exception_sum_bound.mono (ω := ω) hm (by linarith) fun P hP hd => ?_⟩
  have := dist_triangle (w.residual_map P y) (x P) (x' P)
  linarith [hx P hP]

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.perturbation_approximation
