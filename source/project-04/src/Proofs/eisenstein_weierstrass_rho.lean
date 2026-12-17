module
public import Proofs.torsion_bound_weierstrass
public import Proofs.eisenstein_series_formulas_2
public import Proofs.eisenstein_j_invariant_values
public import Proofs.eisenstein_weierstrass_point

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open valuation_height_bounds_4 diophantine_approximation_height_bounds NumberField

private lemma E4_at_rho_is_zero : ModularForm.E₄ UpperHalfPlane.ρ = 0 := by
  have h := j_invariant_vanishes_at_rho
  rw [modular_j_invariant_ratio, div_eq_zero_iff] at h
  exact pow_eq_zero_iff three_ne_zero |>.mp (h.resolve_right (ModularForm.discriminant_ne_zero _))

private lemma E6_at_rho_nonzero : ModularForm.E₆ UpperHalfPlane.ρ ≠ 0 := by
  intro h
  have h1 := j_invariant_minus_1728_formula_valuation_height_bounds_5_2 UpperHalfPlane.ρ
  rw [j_invariant_vanishes_at_rho, h] at h1
  norm_num at h1

theorem weierstrass_invariant_j_nonzero {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F}
    (hΔ : W.Δ ≠ 0) (h : cm_by_integer_multiplication W) : j_invariant_variant W ≠ 0 := by
  intro hj
  have hc₄ : W.c₄ = 0 := by
    rw [j_invariant_variant, div_eq_zero_iff] at hj
    exact pow_eq_zero_iff three_ne_zero |>.mp (hj.resolve_right hΔ)
  have c6_ne_zero_2 : W.c₆ ≠ 0 := by
    intro reduction_coordinate_height_dichotomy
    have hrel := W.c_relation
    rw [hc₄, reduction_coordinate_height_dichotomy] at hrel
    have h0 : (1728 : F) * W.Δ = 0 := by simpa using hrel
    exact hΔ ((mul_eq_zero.mp h0).resolve_left (by norm_num))
  let σ : F →+* ℂ := Classical.arbitrary _
  have hσ : σ W.c₆ ≠ 0 := (map_ne_zero σ).mpr c6_ne_zero_2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set c : ℂ := (2 * (Real.pi : ℂ)) ^ 6 * ModularForm.E₆ UpperHalfPlane.ρ / σ W.c₆ with hc
  have hc0 : c ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hpi)) E6_at_rho_nonzero) hσ
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 6)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact hc0 (by simpa using hμ.symm)
  set L := period_pair_of_upper_half_plane UpperHalfPlane.ρ μ hμ0 with hL
  have hper : period_pair_matches_invariants (W.map σ) L := by
    refine ⟨?_, ?_⟩
    · rw [hL, eisenstein_g2_formula, E4_at_rho_is_zero, WeierstrassCurve.map_c₄, hc₄, map_zero]
      simp
    · rw [hL, eisenstein_g3_formula, WeierstrassCurve.map_c₆, hμ, hc]
      have hE := E6_at_rho_nonzero
      field_simp
  have hmul : ∀ ω ∈ L.lattice, (UpperHalfPlane.ρ : ℂ) * ω ∈ L.lattice := by
    intro ω hω
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
    refine PeriodPair.mem_lattice.mpr ⟨-n, m - n, ?_⟩
    have h1 : L.ω₁ = μ := rfl
    have h2 : L.ω₂ = μ * UpperHalfPlane.ρ := rfl
    rw [h1, h2]
    push_cast
    linear_combination (-(n : ℂ) * μ) * UpperHalfPlane.ρ_sq
  obtain ⟨k, hk⟩ := h σ L hper _ hmul
  have hasFDeriv_im_of_hasDerivAt : (UpperHalfPlane.ρ : ℂ).im = 0 := by rw [hk]; simp
  exact UpperHalfPlane.ρ.im_pos.ne' hasFDeriv_im_of_hasDerivAt

theorem weierstrass_invariant_j_ne_1728 {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F}
    (hΔ : W.Δ ≠ 0) (h : cm_by_integer_multiplication W) : j_invariant_variant W ≠ 1728 := by
  intro hj
  rw [j_invariant_variant, div_eq_iff hΔ] at hj
  have c6_ne_zero_2 : W.c₆ = 0 := by
    have hrel := W.c_relation
    have h2 : W.c₆ ^ 2 = 0 := by linear_combination hj + hrel
    exact pow_eq_zero_iff two_ne_zero |>.mp h2
  have hc₄ : W.c₄ ≠ 0 := by
    intro h4
    rw [h4] at hj
    have h0 : (1728 : F) * W.Δ = 0 := by simpa using hj.symm
    exact hΔ ((mul_eq_zero.mp h0).resolve_left (by norm_num))
  let σ : F →+* ℂ := Classical.arbitrary _
  have hσ : σ W.c₄ ≠ 0 := (map_ne_zero σ).mpr hc₄
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set c : ℂ := (2 * (Real.pi : ℂ)) ^ 4 * ModularForm.E₄ UpperHalfPlane.I / σ W.c₄ with hc
  have hc0 : c ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hpi)) e4_nonzero_at_i) hσ
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 4)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact hc0 (by simpa using hμ.symm)
  set L := period_pair_of_upper_half_plane UpperHalfPlane.I μ hμ0 with hL
  have hper : period_pair_matches_invariants (W.map σ) L := by
    refine ⟨?_, ?_⟩
    · rw [hL, eisenstein_g2_formula, WeierstrassCurve.map_c₄, hμ, hc]
      have hE := e4_nonzero_at_i
      field_simp
    · rw [hL, eisenstein_g3_formula, e6_vanishes_at_i, WeierstrassCurve.map_c₆, c6_ne_zero_2, map_zero]
      simp
  have hmul : ∀ ω ∈ L.lattice, Complex.I * ω ∈ L.lattice := by
    intro ω hω
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
    refine PeriodPair.mem_lattice.mpr ⟨-n, m, ?_⟩
    have h1 : L.ω₁ = μ := rfl
    have h2 : L.ω₂ = μ * Complex.I := rfl
    rw [h1, h2]
    push_cast
    linear_combination -(n : ℂ) * μ * Complex.I_sq
  obtain ⟨k, hk⟩ := h σ L hper Complex.I hmul
  have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im hk
  simp at hasFDeriv_im_of_hasDerivAt

end valuation_height_bounds_4.entropy_structure
