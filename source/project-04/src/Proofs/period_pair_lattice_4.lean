module
public import Proofs.torsion_embedding_lattice
public import Proofs.weierstrass_eisenstein_invariants

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane

private lemma lattice_membership_characterization_valuation_height_bounds_5 {a b : ℂ} (τ : ℍ) (ha : a ≠ 0) (hτ : (τ : ℂ) = b / a)
    (z : ℂ) : (∃ m n : ℤ, (m : ℂ) * a + n * b = z) ↔ a⁻¹ * z ∈ (period_pair_from_tau τ).lattice := by
  rw [PeriodPair.mem_lattice]
  change _ ↔ ∃ m n : ℤ, (m : ℂ) * 1 + n * (τ : ℂ) = a⁻¹ * z
  rw [hτ]
  refine exists_congr fun m => exists_congr fun n => ?_
  constructor
  · rintro rfl
    field_simp
  · intro h
    calc (m : ℂ) * a + n * b = a * ((m : ℂ) * 1 + n * (b / a)) := by field_simp
      _ = z := by rw [h, mul_inv_cancel_left₀ ha]

private lemma period_pair_lattice_equivalence (L : PeriodPair) : ∃ (τ₀ : ℍ) (c : ℂ), c ≠ 0 ∧
    ∀ z, z ∈ L.lattice ↔ c * z ∈ (period_pair_from_tau τ₀).lattice := by
  have hind := LinearIndependent.pair_iff.1 L.indep
  have h₁ : L.ω₁ ≠ 0 := fun h => by simpa using hind 1 0 (by simp [h])
  have h₂ : L.ω₂ ≠ 0 := fun h => by simpa using hind 0 1 (by simp [h])
  have hr : (L.ω₂ / L.ω₁).im ≠ 0 := by
    intro hasFDeriv_im_of_hasDerivAt
    have hasFDeriv_re_of_hasDerivAt : ((L.ω₂ / L.ω₁).re : ℂ) = L.ω₂ / L.ω₁ := Complex.ext (by simp) (by simp [hasFDeriv_im_of_hasDerivAt])
    have := hind (L.ω₂ / L.ω₁).re (-1) (by
      rw [Complex.real_smul, hasFDeriv_re_of_hasDerivAt]
      field_simp
      simp)
    norm_num at this
  rcases hr.lt_or_gt with hneg | hpos
  · have hasFDeriv_im_of_hasDerivAt : 0 < (L.ω₁ / L.ω₂).im := by
      rw [← inv_div, Complex.inv_im]
      exact div_pos (neg_pos.2 hneg) (Complex.normSq_pos.2 (div_ne_zero h₂ h₁))
    refine ⟨UpperHalfPlane.mk _ hasFDeriv_im_of_hasDerivAt, L.ω₂⁻¹, inv_ne_zero h₂, fun z => ?_⟩
    rw [← lattice_membership_characterization_valuation_height_bounds_5 _ h₂ (coe_mk _ _), PeriodPair.mem_lattice]
    exact ⟨fun ⟨m, n, h⟩ => ⟨n, m, by rw [← h]; ring⟩,
      fun ⟨m, n, h⟩ => ⟨n, m, by rw [← h]; ring⟩⟩
  · refine ⟨UpperHalfPlane.mk _ hpos, L.ω₁⁻¹, inv_ne_zero h₁, fun z => ?_⟩
    rw [← lattice_membership_characterization_valuation_height_bounds_5 _ h₁ (coe_mk _ _), PeriodPair.mem_lattice]

private lemma no_integer_square_between_squares {s D K : ℤ} (hD : 0 < D) (hs : D < s) : K ^ 2 ≠ s ^ 2 + D := by
  intro h
  have hK : K ^ 2 = |K| ^ 2 := (sq_abs K).symm
  rcases le_or_gt |K| s with hle | hlt
  · nlinarith [abs_nonneg K]
  · nlinarith [abs_nonneg K]

theorem irrational_lattice_point_properties {L : PeriodPair} {γ : ℂ} (hγ : γ ∈ annihilator_set L L)
    (h_multiplier_2 : ∀ m : ℤ, γ ≠ m) :
    ∃ (τ₀ : ℍ) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℤ), c ≠ 0 ∧
      (∀ z, z ∈ L.lattice ↔ c * z ∈ (period_pair_from_tau τ₀).lattice) ∧ ¬ IsSquare A.det ∧
      (A 0 0 * τ₀ + A 0 1 : ℂ) = τ₀ * (A 1 0 * τ₀ + A 1 1) := by
  obtain ⟨τ₀, c, hc, hL⟩ := period_pair_lattice_equivalence L
  have hmul : ∀ w ∈ (period_pair_from_tau τ₀).lattice, γ * w ∈ (period_pair_from_tau τ₀).lattice := by
    intro w hw
    have hw' : c⁻¹ * w ∈ L.lattice := (hL _).2 (by rwa [mul_inv_cancel_left₀ hc])
    have := (hL _).1 (hγ _ hw')
    rwa [mul_left_comm c γ, mul_inv_cancel_left₀ hc] at this
  obtain ⟨p, q, hp⟩ := PeriodPair.mem_lattice.1
    (by simpa using hmul 1 (period_pair_from_tau τ₀).ω₁_mem_lattice)
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.1 (hmul _ (period_pair_from_tau τ₀).ω₂_mem_lattice)
  change (p : ℂ) * 1 + q * τ₀ = γ at hp
  change (a : ℂ) * 1 + b * τ₀ = γ * τ₀ at hab
  have hq : q ≠ 0 := by
    rintro rfl
    exact h_multiplier_2 p (by rw [← hp]; simp)
  have hD : 0 < -(b - p) ^ 2 - 4 * a * q := by
    have derivation_comb_zero : (a : ℂ) + b * τ₀ = τ₀ * (p + q * τ₀) := by
      rw [← mul_one (a : ℂ), hab, ← hp]; ring
    have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re derivation_comb_zero
    have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im derivation_comb_zero
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, coe_re, coe_im, zero_mul, sub_zero, add_zero, zero_add] at hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
    have hy := τ₀.im_pos
    have hx : (b - p : ℝ) = 2 * q * τ₀.re := by
      have : ((b - p : ℝ) - 2 * q * τ₀.re) * τ₀.im = 0 := by linear_combination hasFDeriv_im_of_hasDerivAt
      linarith [(mul_eq_zero.1 this).resolve_right hy.ne']
    have key : (-(b - p) ^ 2 - 4 * a * q : ℝ) = 4 * q ^ 2 * τ₀.im ^ 2 := by
      linear_combination (-4 * q) * hasFDeriv_re_of_hasDerivAt - ((b - p : ℝ) - 2 * q * τ₀.re) * hx
    have hq' : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
    have : (0 : ℝ) < -(b - p) ^ 2 - 4 * a * q := by rw [key]; positivity
    exact_mod_cast this
  set D := -(b - p) ^ 2 - 4 * a * q with hd_def
  set m := D + |b + p| with hm
  refine ⟨τ₀, c, !![b + m, a; q, p + m], hc, hL, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    rw [Matrix.det_fin_two_of] at hk
    refine no_integer_square_between_squares (s := 2 * m + (b + p)) (K := 2 * k) hD ?_ ?_
    · rw [hm]
      linarith [abs_nonneg (b + p), neg_abs_le (b + p)]
    · rw [hd_def]
      linear_combination (-4) * hk
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_add]
    linear_combination hab - (τ₀ : ℂ) * hp

end valuation_height_bounds_4
