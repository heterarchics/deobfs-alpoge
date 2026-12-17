module
public import Proofs.teichmuller_matrix_separation
public import Proofs.lattice_scaling_invariants_2
public import Proofs.modular_forms_sl2z

@[expose] public section

namespace valuation_height_bounds_3.iterate_bound_arithmetic

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

noncomputable def sigma_denominator (g : SL(2, ℤ)) (τ : ℍ) : ℂ := (g 1 0 : ℂ) * τ + g 1 1

private lemma sigma_denominator_nonzero_and_product (g : SL(2, ℤ)) (τ : ℍ) :
    sigma_denominator g τ * ((g • τ : ℍ) : ℂ) = (g 0 0 : ℂ) * τ + g 0 1 ∧ sigma_denominator g τ ≠ 0 := by
  have h1 := coe_specialLinearGroup_apply g τ
  simp only [algebraMap_int_eq, eq_intCast, ofReal_intCast] at h1
  have hf : sigma_denominator g τ ≠ 0 := by
    intro h
    have h2 : ((g • τ : ℍ) : ℂ) = 0 := by
      rw [h1]
      simp only [sigma_denominator] at h
      rw [h, div_zero]
    have h3 := (g • τ).im_pos
    rw [← UpperHalfPlane.coe_im, h2, zero_im] at h3
    exact lt_irrefl _ h3
  refine ⟨?_, hf⟩
  rw [h1, sigma_denominator]
  exact mul_div_cancel₀ _ hf

private lemma sl2z_determinant_one {R : Type*} [CommRing R] (g : SL(2, ℤ)) :
    (g 0 0 : R) * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast congrArg (Int.cast : ℤ → R) h

private lemma lattice_equiv_under_sl2z (g : SL(2, ℤ)) (τ : ℍ) (x : ℂ) :
    x ∈ (period_pair_from_tau (g • τ)).lattice ↔ sigma_denominator g τ * x ∈ (period_pair_from_tau τ).lattice := by
  obtain ⟨key, hf⟩ := sigma_denominator_nonzero_and_product g τ
  have det_bound_divisibility : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := sl2z_determinant_one g
  simp only [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨m * g 1 1 + n * g 0 1, m * g 1 0 + n * g 0 0, ?_⟩
    change _ = sigma_denominator g τ * (m * 1 + n * ((g • τ : ℍ) : ℂ))
    push_cast
    simp only [sigma_denominator] at key ⊢
    change (_ : ℂ) * 1 + _ * (τ : ℂ) = _
    linear_combination (-(n : ℂ)) * key
  · rintro ⟨m, n, h⟩
    change (m : ℂ) * 1 + n * (τ : ℂ) = sigma_denominator g τ * x at h
    refine ⟨g 0 0 * m - g 0 1 * n, g 1 1 * n - g 1 0 * m, ?_⟩
    change _ * 1 + _ * ((g • τ : ℍ) : ℂ) = x
    apply mul_left_cancel₀ hf
    rw [← h]
    push_cast
    simp only [sigma_denominator] at key ⊢
    linear_combination ((g 1 1 : ℂ) * n - g 1 0 * m) * key + ((m : ℂ) + n * τ) * det_bound_divisibility

private lemma division_polynomial_lattice_congruence (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ))
    (v : Fin 2 → ZMod p) (τ : ℍ) :
    ∃ ℓ ∈ (period_pair_from_tau τ).lattice, sigma_denominator g τ *
      lattice_point_from_zmod_pair p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) = lattice_point_from_zmod_pair p v τ + ℓ := by
  have : NeZero p := ⟨(prime_gt_one_props_instance p).ne_zero⟩
  obtain ⟨key, -⟩ := sigma_denominator_nonzero_and_product g τ
  set w := (g.1.map ((↑) : ℤ → ZMod p)).mulVec v with hw
  have hw0 : w 0 = (g 0 0 : ZMod p) * v 0 + (g 0 1 : ZMod p) * v 1 := by
    simp [hw]
  have hw1 : w 1 = (g 1 0 : ZMod p) * v 0 + (g 1 1 : ZMod p) * v 1 := by
    simp [hw]
  have det_bound_divisibility : (g 0 0 : ZMod p) * g 1 1 - g 0 1 * g 1 0 = 1 := sl2z_determinant_one g
  have e1 : (p : ℤ) ∣ ((w 0).val : ℤ) * g 1 1 - ((w 1).val : ℤ) * g 0 1 - (v 0).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id, hw0, hw1]
    linear_combination v 0 * det_bound_divisibility
  have e2 : (p : ℤ) ∣ ((w 0).val : ℤ) * g 1 0 - ((w 1).val : ℤ) * g 0 0 + (v 1).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id, hw0, hw1]
    linear_combination (-v 1) * det_bound_divisibility
  obtain ⟨k, hk⟩ := e1
  obtain ⟨l, hl⟩ := e2
  have hk' : ((w 0).val : ℂ) * g 1 1 - ((w 1).val : ℂ) * g 0 1 - (v 0).val = p * k := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hk
  have hl' : ((w 0).val : ℂ) * g 1 0 - ((w 1).val : ℂ) * g 0 0 + (v 1).val = p * l := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hl
  have hp : (p : ℂ) * (p : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (prime_gt_one_props_instance p).ne_zero)
  refine ⟨k * 1 + l * τ, PeriodPair.mem_lattice.2 ⟨k, l, rfl⟩, ?_⟩
  simp only [lattice_point_from_zmod_pair, sigma_denominator, div_eq_mul_inv] at key ⊢
  linear_combination (-((w 1).val : ℂ) * (p : ℂ)⁻¹) * key + (p : ℂ)⁻¹ * hk' +
    ((τ : ℂ) * (p : ℂ)⁻¹) * hl' + ((k : ℂ) + l * τ) * hp

theorem theta_weight_transformation (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ) :
    weierstrass_p_at_lattice_point p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) =
      sigma_denominator g τ ^ 2 * weierstrass_p_at_lattice_point p v τ := by
  obtain ⟨-, hf⟩ := sigma_denominator_nonzero_and_product g τ
  obtain ⟨homogeneous_scaling_identity, -, -⟩ := lattice_scaling_invariants (period_pair_from_tau τ) (period_pair_from_tau (g • τ)) _ hf
    (lattice_equiv_under_sl2z g τ)
  obtain ⟨ℓ, hℓ, h⟩ := division_polynomial_lattice_congruence p g v τ
  rw [weierstrass_p_at_lattice_point, weierstrass_p_at_lattice_point, homogeneous_scaling_identity, h]
  exact congrArg _ (PeriodPair.weierstrassP_add_coe _ _ ⟨ℓ, hℓ⟩)

theorem eisenstein_series_transformation (g : SL(2, ℤ)) (τ : ℍ) :
    eisenstein_g2_scaled (g • τ) = sigma_denominator g τ ^ 4 * eisenstein_g2_scaled τ ∧
      eisenstein_g3_scaled (g • τ) = sigma_denominator g τ ^ 6 * eisenstein_g3_scaled τ ∧
      discriminant_j_invariant (g • τ) = sigma_denominator g τ ^ 12 * discriminant_j_invariant τ := by
  obtain ⟨-, hf⟩ := sigma_denominator_nonzero_and_product g τ
  obtain ⟨-, h₂, h₃⟩ := lattice_scaling_invariants (period_pair_from_tau τ) (period_pair_from_tau (g • τ)) _ hf
    (lattice_equiv_under_sl2z g τ)
  have h₄ : eisenstein_g2_scaled (g • τ) = sigma_denominator g τ ^ 4 * eisenstein_g2_scaled τ := by
    rw [eisenstein_g2_scaled, eisenstein_g2_scaled, h₂]; ring
  have h₆ : eisenstein_g3_scaled (g • τ) = sigma_denominator g τ ^ 6 * eisenstein_g3_scaled τ := by
    rw [eisenstein_g3_scaled, eisenstein_g3_scaled, h₃]; ring
  refine ⟨h₄, h₆, ?_⟩
  rw [discriminant_j_invariant, discriminant_j_invariant, h₄, h₆]
  ring

theorem weierstrass_p_weight_two_modular_transformation : weight_transform_law_mod_p := by
  intro p _ g v τ
  exact theta_weight_transformation p g v τ

theorem theta_function_sl2z_invariance : theta_modular_covariance := by
  intro k p _ g v τ
  obtain ⟨-, hf⟩ := sigma_denominator_nonzero_and_product g τ
  obtain ⟨h₄, h₆, hΔ⟩ := eisenstein_series_transformation g τ
  have h_sigma_denom_ne_zero : sigma_denominator g τ ^ 12 ≠ 0 := pow_ne_zero 12 hf
  fin_cases k <;> simp only [scaled_weierstrass_triple]
  · rw [theta_weight_transformation, h₄, h₆, hΔ]
    generalize sigma_denominator g τ = f at h_sigma_denom_ne_zero ⊢
    rw [show f ^ 4 * eisenstein_g2_scaled τ * (f ^ 6 * eisenstein_g3_scaled τ) * (f ^ 2 * weierstrass_p_at_lattice_point p v τ) =
        f ^ 12 * (eisenstein_g2_scaled τ * eisenstein_g3_scaled τ * weierstrass_p_at_lattice_point p v τ) by ring, mul_div_mul_left _ _ h_sigma_denom_ne_zero]
  · rw [theta_weight_transformation, h₄, hΔ]
    generalize sigma_denominator g τ = f at h_sigma_denom_ne_zero ⊢
    rw [show (f ^ 4 * eisenstein_g2_scaled τ) ^ 2 * (f ^ 2 * weierstrass_p_at_lattice_point p v τ) ^ 2 =
        f ^ 12 * (eisenstein_g2_scaled τ ^ 2 * weierstrass_p_at_lattice_point p v τ ^ 2) by ring, mul_div_mul_left _ _ h_sigma_denom_ne_zero]
  · rw [theta_weight_transformation, h₆, hΔ]
    generalize sigma_denominator g τ = f at h_sigma_denom_ne_zero ⊢
    rw [show f ^ 6 * eisenstein_g3_scaled τ * (f ^ 2 * weierstrass_p_at_lattice_point p v τ) ^ 3 =
        f ^ 12 * (eisenstein_g3_scaled τ * weierstrass_p_at_lattice_point p v τ ^ 3) by ring, mul_div_mul_left _ _ h_sigma_denom_ne_zero]

end valuation_height_bounds_3.iterate_bound_arithmetic
