module
public import Proofs.weierstrass_sigma_pairing
public import Proofs.torsion_pairing_matrix

@[expose] public section

namespace valuation_height_bounds_3

open WeierstrassCurve WeierstrassCurve.Affine

theorem weierstrass_curve_omega_action_nonzero (hF : weierstrass_p_surjectivity_and_fiber_structure) {W : WeierstrassCurve ℂ}
    {L : PeriodPair} (hL : period_pair_matches_invariants W L) {p : ℕ} [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ W.toAffine.Point} (he : is_full_p_torsion_embedding W p e) {ω : ℂ}
    {t n : ℤ} (omega2_eq : ω ^ 2 = t * ω - n) (ht : t ^ 2 < 4 * n)
    (h_moller_result : ∀ γ ∈ cocycle_hom_subgroup L L, ∃ a b : ℤ, γ = a + b * ω)
    {Ψ : W.toAffine.Point →+ W.toAffine.Point}
    (hΨ : ∀ z, Ψ (weierstrass_point_map W L z) = weierstrass_point_map W L (ω * z)) (c : ZMod p) :
    torsion_embedding_matrix e e Ψ ≠ c • 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ZMod p) = c := ⟨(c.val : ℤ), by simp⟩
  intro h
  set ker_cod_restrict : W.toAffine.Point →+ W.toAffine.Point := Ψ - m • AddMonoidHom.id _ with def_eq_psi_sub
  have injectivity_proof : ∀ z, ker_cod_restrict (weierstrass_point_map W L z) = weierstrass_point_map W L ((ω - m) * z) := by
    intro z
    have hmul : m • weierstrass_point_map W L z = weierstrass_point_map W L (m * z) := by
      rw [← zsmul_eq_mul]
      exact (map_zsmul (add_monoid_hom_to_points hF hL) m z).symm
    have hsub : weierstrass_point_map W L (ω * z - m * z) =
        weierstrass_point_map W L (ω * z) - weierstrass_point_map W L (m * z) :=
      map_sub (add_monoid_hom_to_points hF hL) _ _
    rw [sub_mul, hsub, ← hmul, ← hΨ]
    rfl
  have h_forall_b_y : ∀ a, ker_cod_restrict (e a) = 0 := by
    intro a
    have h1 := isomorphism_matrix_commutes (e₁ := e) he Ψ a
    rw [h, Matrix.smul_mulVec, Matrix.one_mulVec, ← hm, Int.cast_smul_eq_zsmul] at h1
    rw [def_eq_psi_sub, AddMonoidHom.sub_apply, ← h1, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
      map_zsmul, sub_self]
  obtain ⟨a, b, hab⟩ := h_moller_result _ ((weierstrass_sigma_vanishing_iff_rational hF hL hL he injectivity_proof).1 h_forall_b_y)
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have q_exists : ω - m = p * (a + b * ω) := by
    rw [← hab, mul_div_cancel₀ _ hp0]
  have hasFDeriv_im_of_hasDerivAt : ω.im * (1 - p * b) = 0 := by
    have := congrArg Complex.im q_exists
    simp only [Complex.sub_im, Complex.intCast_im, sub_zero, Complex.mul_im, Complex.natCast_re,
      Complex.add_im, Complex.intCast_re, zero_mul, add_zero, zero_add, Complex.natCast_im,
      Complex.add_re, Complex.mul_re] at this
    linear_combination this
  rcases mul_eq_zero.1 hasFDeriv_im_of_hasDerivAt with h0 | h0
  ·
    have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re omega2_eq
    simp only [pow_two, Complex.mul_re, h0, mul_zero, sub_zero, Complex.sub_re,
      Complex.intCast_re, Complex.intCast_im] at hasFDeriv_re_of_hasDerivAt
    have ht' : (t : ℝ) ^ 2 < 4 * n := by exact_mod_cast ht
    nlinarith [sq_nonneg (2 * ω.re - t)]
  ·
    have h1 : (p : ℤ) * b = 1 := by
      have : (p : ℝ) * b = 1 := by linarith
      exact_mod_cast this
    have := Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg p) h1
    exact (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast this)

end valuation_height_bounds_3
