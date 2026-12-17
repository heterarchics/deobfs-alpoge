module
public import Proofs.weierstrass_eisenstein_invariants

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

noncomputable def period_pair_of_upper_half_plane (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) : PeriodPair where
  ω₁ := μ
  ω₂ := μ * τ
  indep := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have h' : s • (1 : ℂ) + t • (τ : ℂ) = 0 := by
      have hm : μ * (s • (1 : ℂ) + t • (τ : ℂ)) = 0 := by
        rw [← h]
        simp only [Complex.real_smul]
        ring
      exact (mul_eq_zero.1 hm).resolve_left hμ
    exact LinearIndependent.pair_iff.1 (period_pair_from_tau τ).indep s t h'

end valuation_height_bounds_4
