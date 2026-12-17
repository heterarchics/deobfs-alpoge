module

public import Proofs.torsion_height_diophantine

@[expose] public section

namespace valuation_height_bounds_4.diophantine_approximation_and_torsion

open diophantine_approximation_height_bounds WeierstrassCurve

private lemma coprime_curve_height_equals_disc_abs {W : WeierstrassCurve ℤ} (h : IsCoprime W.Δ W.c₄) :
    curve_radical_bound W = radical_diophantine_approximation_height_bounds W.Δ.natAbs := by
  unfold curve_radical_bound discriminant_radical_bound_valuation_height_bounds_5 radical_diophantine_approximation_height_bounds
  refine Finset.prod_congr rfl fun p hp ↦ ite_eq_right_iff.mpr fun hpc ↦ ?_
  have h_coeff_degree : (p : ℤ) ∣ W.Δ := Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_primeFactors hp)
  have hu := h.isUnit_of_dvd' h_coeff_degree hpc
  rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hu
  exact ((Nat.prime_of_mem_primeFactors hp).one_lt.ne' hu).elim

private lemma le_n_diophantine_approximation_and_torsion {n : ℕ} (hn : n ≠ 0) : radical_diophantine_approximation_height_bounds n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

theorem exponential_bound_implies_fermat_result : exponential_bound_implies_fermat := by
  intro M hM W p hΔ hcop hN hp h_extra_45
  by_contra h_det_norm_lower_bound
  obtain ⟨-, h_extra_57⟩ := hM W p hΔ hcop hp h_extra_45 h_det_norm_lower_bound
  rw [coprime_curve_height_equals_disc_abs hcop] at hN
  have := le_n_diophantine_approximation_and_torsion (Int.natAbs_ne_zero.mpr hΔ)
  omega

end valuation_height_bounds_4.diophantine_approximation_and_torsion
