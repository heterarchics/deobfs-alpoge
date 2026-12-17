module
public import Proofs.eisenstein_series_formulas_2
public import Proofs.eisenstein_j_invariant_values
public import Proofs.supersingular_height_bound

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane

theorem e6_vanishes_at_i : ModularForm.E₆ UpperHalfPlane.I = 0 := by
  have h := j_invariant_minus_1728_formula_valuation_height_bounds_5_2 UpperHalfPlane.I
  rw [j_invariant_at_I_equals_1728, sub_self, eq_comm, div_eq_zero_iff] at h
  rcases h with h | h
  · exact pow_eq_zero_iff (two_ne_zero) |>.mp h
  · exact absurd h (ModularForm.discriminant_ne_zero _)

theorem e4_nonzero_at_i : ModularForm.E₄ UpperHalfPlane.I ≠ 0 := by
  intro h
  have h1 := j_invariant_at_I_equals_1728
  rw [modular_j_invariant_ratio, h] at h1
  norm_num at h1

theorem weierstrass_curve_not_smooth : ¬ cm_by_integer_multiplication (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ) := by
  intro h
  set c : ℂ := (2 * (Real.pi : ℂ)) ^ 4 * ModularForm.E₄ UpperHalfPlane.I / 48 with hc
  have hc0 : c ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [hc]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hpi)) e4_nonzero_at_i)
      (by norm_num)
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 4)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact hc0 (by simpa using hμ.symm)
  set L := period_pair_of_upper_half_plane UpperHalfPlane.I μ hμ0 with hL
  have hper : period_pair_matches_invariants
      ((⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).map (algebraMap ℚ ℂ)) L := by
    refine ⟨?_, ?_⟩
    · rw [hL, eisenstein_g2_formula, WeierstrassCurve.map_c₄, hμ, hc]
      simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hE := e4_nonzero_at_i
      push_cast
      field_simp
      norm_num
    · rw [hL, eisenstein_g3_formula, WeierstrassCurve.map_c₆, e6_vanishes_at_i]
      simp [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  have hmul : ∀ ω ∈ L.lattice, Complex.I * ω ∈ L.lattice := by
    intro ω hω
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
    refine PeriodPair.mem_lattice.mpr ⟨-n, m, ?_⟩
    have h1 : L.ω₁ = μ := rfl
    have h2 : L.ω₂ = μ * Complex.I := rfl
    rw [h1, h2]
    push_cast
    linear_combination -(n : ℂ) * μ * Complex.I_sq
  obtain ⟨n, hn⟩ := h (algebraMap ℚ ℂ) L hper Complex.I hmul
  have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im hn
  simp at hasFDeriv_im_of_hasDerivAt

end valuation_height_bounds_4
