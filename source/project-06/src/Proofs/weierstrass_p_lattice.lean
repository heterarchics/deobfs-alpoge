module
public import Proofs.weierstrass_coset_decomposition
public import Proofs.period_pair_lattice_scaling

@[expose] public section

namespace valuation_height_bounds_3

private lemma weierstrass_p_lattice_determined {P Q : PeriodPair} (h : P.lattice = Q.lattice)
    (z : ℂ) : P.weierstrassP z = Q.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP,
    ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

private lemma deriv_weierstrass_p_lattice_determined {P Q : PeriodPair} (h : P.lattice = Q.lattice)
    (z : ℂ) : P.derivWeierstrassP z = Q.derivWeierstrassP z := by
  rw [PeriodPair.derivWeierstrassP, PeriodPair.derivWeierstrassP,
    ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

theorem weierstrass_p_scaled_by_lattice_isogeny {L₁ L₂ L' : PeriodPair} {a : ℂ} (ha : a ≠ 0)
    (hL' : ∀ z, z ∈ L'.lattice ↔ a * z ∈ L₂.lattice) {s : Finset ℂ} (hs : lattice_coset_representatives L₁ L' s)
    (z : ℂ) :
    L₂.weierstrassP (a * z) = a⁻¹ ^ 2 *
        (L₁.weierstrassP z + ∑ t ∈ s, (L₁.weierstrassP (z - t) - L₁.weierstrassP t)) ∧
      L₂.derivWeierstrassP (a * z) =
        a⁻¹ ^ 3 * (L₁.derivWeierstrassP z + ∑ t ∈ s, L₁.derivWeierstrassP (z - t)) := by
  obtain ⟨L₀, l_nonneg, -, -, hP⟩ := period_pair_scaling_existence L₂ ha
  have h_det_bound : L₀.lattice = L'.lattice := by
    ext w
    rw [l_nonneg, hL']
  obtain ⟨h₁, h₂⟩ := hP z
  constructor
  · rw [← weierstrass_p_coset_decomposition hs z, ← weierstrass_p_lattice_determined h_det_bound, h₁, ← mul_assoc,
      ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul]
  · rw [← deriv_weierstrass_p_coset_decomposition hs z, ← deriv_weierstrass_p_lattice_determined h_det_bound, h₂,
      ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul]

end valuation_height_bounds_3
