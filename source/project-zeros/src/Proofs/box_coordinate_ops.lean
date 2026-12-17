module
public import Proofs.box_lift_integral_sums
public import Proofs.cell_distance_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness.entropy_box_overflow_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

variable {Pl h_pl_type σ : Type} (e : root_continuity_and_factorization Pl h_pl_type σ) {N Q : σ → ℕ}

def box_overflow_check (u : ℤ) (z : Box N) (π : Pl) : Bool :=
  decide (((z (e.up π)).val : ℤ) + u * ((z (e.lo π)).val : ℤ) < 0 ∨
    (N (e.up π) : ℤ) ≤ ((z (e.up π)).val : ℤ) + u * ((z (e.lo π)).val : ℤ))

def box_lower_bound_check (b : Box Q) (z : Box N) (π : Pl) : Bool :=
  decide (Q (e.lo π) ≤ (b (e.lo π)).val + (z (e.lo π)).val)

def box_scaled_subtraction_mod (u : ℤ) (b : Box Q) (z : Box N) : Box Q :=
  fun α => e.rel_update u (zmod_shift_add b z) α - (((e.rel_update u z α).val : ℕ) : ZMod (Q α))

end spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness.entropy_box_overflow_bounds
