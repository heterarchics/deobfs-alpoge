module
public import Proofs.period_pair_lattice_4
public import Proofs.period_pair_multipliers
public import Proofs.period_pair_lattice_scaling
public import Proofs.j_invariant_height_bounds

@[expose] public section

namespace valuation_height_bounds_4

private lemma same_lattice_implies_same_G {P Q : PeriodPair} (h : P.lattice = Q.lattice)
    (n : ℕ) : P.G n = Q.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

theorem j_invariant_integral_when_no_cm (abs_fp_eq_fp : fixed_point_integrality_valuation_height_bounds_5_2) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) (σ : F →+* ℂ) {L : PeriodPair}
    (hL : period_pair_matches_invariants (W.map σ) L) (h : ¬ has_complex_multiplication W σ) : IsIntegral ℤ (j_invariant_variant W) := by
  obtain ⟨γ, hγ, h_multiplier_2⟩ := non_cm_implies_noninteger_multiplier hL h
  obtain ⟨τ₀, c, A, hc, h_det_bound, hA, hfix⟩ := irrational_lattice_point_properties hγ h_multiplier_2
  obtain ⟨L', hL', hg₂, hg₃, -⟩ := period_pair_scaling_existence (period_pair_from_tau τ₀) hc
  have heq : L'.lattice = L.lattice := by
    ext z
    rw [hL', h_det_bound]
  have h₂ : L.g₂ = c ^ 4 * (period_pair_from_tau τ₀).g₂ := by
    rw [← hg₂, PeriodPair.g₂, PeriodPair.g₂, same_lattice_implies_same_G heq]
  have h₃ : L.g₃ = c ^ 6 * (period_pair_from_tau τ₀).g₃ := by
    rw [← hg₃, PeriodPair.g₃, PeriodPair.g₃, same_lattice_implies_same_G heq]
  obtain ⟨hc₄, c6_ne_zero_2⟩ := hL
  rw [WeierstrassCurve.map_c₄] at hc₄
  rw [WeierstrassCurve.map_c₆] at c6_ne_zero_2
  have e₄ : σ W.c₄ = c ^ 4 * eisenstein_g2_scaled τ₀ := by
    rw [eisenstein_g2_scaled]
    linear_combination (-12) * hc₄ + 12 * h₂
  have e₆ : σ W.c₆ = c ^ 6 * eisenstein_g3_scaled τ₀ := by
    rw [eisenstein_g3_scaled]
    linear_combination (-216) * c6_ne_zero_2 + 216 * h₃
  have h_deficiency_eq : σ W.Δ = c ^ 12 * discriminant_j_invariant τ₀ := by
    have hr := congrArg σ W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at hr
    rw [e₄, e₆] at hr
    rw [discriminant_j_invariant]
    linear_combination hr / 1728
  have hj : σ.toIntAlgHom (j_invariant_variant W) = modular_j_invariant_ratio τ₀ := by
    rw [← left_kernel_of_one_minus_eps τ₀, RingHom.toIntAlgHom_apply, j_invariant_variant, map_div₀, map_pow, e₄, h_deficiency_eq, j_invariant_ratio, mul_pow,
      show (c ^ 4) ^ 3 = c ^ 12 by ring, mul_div_mul_left _ _ (pow_ne_zero 12 hc)]
  exact (isIntegral_algHom_iff σ.toIntAlgHom σ.injective).mp (hj ▸ abs_fp_eq_fp A hA τ₀ hfix)

end valuation_height_bounds_4
