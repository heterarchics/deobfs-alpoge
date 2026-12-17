module
public import Proofs.primitive_root_height_dichotomy
public import Proofs.fourth_root_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem height_spectrum_dichotomy (all_evals_vanish : prime_splitting_existence) {K : Type} [Field K] [NumberField K]
    (x : Fin 4 → K) (hx : ∀ k, x k ≠ 0) (h : ℝ) (hh : 0 ≤ h)
    (hsum : ∑ k, ht (x k) ≤ 4 * h + 4 * Real.log 3456) (p : ℕ) (hp : p.Prime) :
    (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * finrank ℚ K * non_cm_effective_bound (finrank ℚ K) |(discr K : ℝ)| h *
      (h + log p ^ 3) ∨
    (1000 ≤ p ∧ ∃ (l : ℕ) (q : HeightOneSpectrum (𝓞 K)), l.Prime ∧ 5 ≤ l ∧ l ≠ p ∧ l % 12 = 1 ∧
      (l : ℝ) ≤ non_cm_effective_bound (finrank ℚ K) |(discr K : ℝ)| h ∧ (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) ∧
      Ideal.absNorm q.asIdeal = l ∧ ∀ k, valuation_log_at q (x k) = 0) := by
  have hd : 1 ≤ finrank ℚ K := Module.finrank_pos
  have hD : 1 ≤ (discr K).natAbs := Int.natAbs_pos.2 (discr_ne_zero K)
  have hcast : (((discr K).natAbs : ℕ) : ℝ) = |(discr K : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← hcast]
  have hp2 := hp.two_le
  by_cases h_p_lt_1000 : p < 1000
  · exact Or.inl (fourth_root_bound_small_p _ _ h p hd hD hh hp2 h_p_lt_1000)
  replace h_p_lt_1000 := not_lt.mp h_p_lt_1000
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hpp : (p : ℝ) ^ (1 / 4 : ℝ) ≤ p := by
    calc (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
      _ = p := Real.rpow_one _
  rcases height_bound_dichotomy_valuation_height_bounds_5 all_evals_vanish x hx h hh hsum p with
    h_not_in_ball | ⟨l, q, hl, h_norm_bound_12, ring_equiv_mul_div_identity, log_12_le_12, valuation_bound_11, ext_implies_cohomological_dimension_growth_bound, hunit⟩
  · rw [← hcast] at h_not_in_ball
    left
    apply fourth_root_bound_via_opaque_expr _ _ h p hd hD hh hp2
    linarith
  · rw [← hcast] at valuation_bound_11
    by_cases h3 : (p : ℝ) ^ (1 / 4 : ℝ) ≤ 3 * l
    · left
      apply fourth_root_bound_via_opaque_expr _ _ h p hd hD hh hp2
      linarith
    · replace h3 := not_le.mp h3
      exact Or.inr ⟨h_p_lt_1000, l, q, hl, h_norm_bound_12, ring_equiv_mul_div_identity, log_12_le_12, valuation_bound_11, h3, ext_implies_cohomological_dimension_growth_bound, hunit⟩

end valuation_height_bounds_4
