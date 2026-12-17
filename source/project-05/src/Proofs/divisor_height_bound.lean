module
public import Proofs.polynomial_height_bounds_2
import Proofs.factor_coefficient_bound
import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

def bound_2_pow_e_e_plus_1_H (e H : ℕ) : ℕ := 2 ^ e * (e + 1) * H

theorem bound_2_pow_e_monotone {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') : bound_2_pow_e_e_plus_1_H e H ≤ bound_2_pow_e_e_plus_1_H e' H' :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) he) (by omega)) hH

theorem bound_2_pow_e_primrec : Primrec₂ bound_2_pow_e_e_plus_1_H := by
  have house_pow_le_pow_house : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (house_pow_le_pow_house.comp (Primrec.const 2) Primrec.fst)
    (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))) Primrec.snd

private theorem rational_poly_clear_denominators (p : ℚ[X]) :
    ∃ (P : ℤ[X]) (b : ℤ), b ≠ 0 ∧ P.map (Int.castRingHom ℚ) = C (b : ℚ) * p := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) p, b,
    nonZeroDivisors.ne_zero hb, ?_⟩
  rw [← algebraMap_int_eq, h, ← Int.cast_smul_eq_zsmul ℚ, smul_eq_C_mul]

theorem divisor_height_bound_valuation_height_bounds_5 {f g : ℚ[X]} {e H : ℕ} (rational_in_zmultiples_implies_zero : f ≠ 0) (hf : poly_cleared_bounded f e H) (hgf : g ∣ f) :
    ∃ c : ℚ, c ≠ 0 ∧ poly_bounded_coeffs (Polynomial.C c * g) e (bound_2_pow_e_e_plus_1_H e H) := by
  obtain ⟨m, hm0, -, h_degree_bound_11, unitary_inverse_product⟩ := hf
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
  obtain ⟨F, hF⟩ : C (m : ℚ) * f ∈ lifts (Int.castRingHom ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨z, -, hz⟩ := unitary_inverse_product n
    exact ⟨z, hz⟩
  replace hF : F.map (Int.castRingHom ℚ) = C (m : ℚ) * f := hF
  have hFc : ∀ i, |F.coeff i| ≤ (H : ℤ) := fun i => by
    obtain ⟨z, hz, coeff_complex_height_bound⟩ := unitary_inverse_product i
    have h : (F.coeff i : ℚ) = z := by rw [coeff_complex_height_bound, ← hF, coeff_map, eq_intCast]
    rwa [Int.cast_inj.1 h]
  have hfe : f.natDegree ≤ e := by rwa [natDegree_C_mul hm] at h_degree_bound_11
  have h_approx_5 : F.natDegree ≤ e := by
    rw [← natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) F, hF]
    exact h_degree_bound_11
  have hF0 : F ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero, eq_comm, mul_eq_zero, C_eq_zero] at hF
    exact hF.elim hm rational_in_zmultiples_implies_zero
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact rational_in_zmultiples_implies_zero (zero_dvd_iff.1 hgf)
  obtain ⟨P, b, hb, hP⟩ := rational_poly_clear_denominators g
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero, eq_comm, mul_eq_zero, C_eq_zero, Int.cast_eq_zero] at hP
    exact hP.elim hb hg0
  set A := P.primPart
  have hcont : (P.content : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (mt content_eq_zero_iff.mp hP0)
  have shift_span_pair_third : P.map (Int.castRingHom ℚ) = C (P.content : ℚ) * A.map (Int.castRingHom ℚ) := by
    conv_lhs => rw [eq_C_content_mul_primPart P]
    simp [A]
  set c : ℚ := (P.content : ℚ)⁻¹ * b
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero hcont) (Int.cast_ne_zero.mpr hb)
  have h_chart_def : A.map (Int.castRingHom ℚ) = C c * g := by
    rw [C_mul, mul_assoc, ← hP, shift_span_pair_third, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hcont, C_1, one_mul]
  have hdvd : A.map (Int.castRingHom ℚ) ∣ F.map (Int.castRingHom ℚ) := by
    rw [h_chart_def, hF]
    exact (isUnit_C.2 hc.isUnit).mul_left_dvd.2 (hgf.trans (dvd_mul_left _ _))
  obtain ⟨B, hB⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast A F (isPrimitive_primPart P)).mpr hdvd
  refine ⟨c, hc, show _ ∧ _ from ⟨?_, fun i => ⟨A.coeff i, ?_, ?_⟩⟩⟩
  · rw [natDegree_C_mul hc]
    exact (natDegree_le_of_dvd hgf rational_in_zmultiples_implies_zero).trans hfe
  · exact factor_coefficient_bound hF0 hB.symm h_approx_5 hFc i
  · rw [← h_chart_def, coeff_map, eq_intCast]

end valuation_height_bounds_4
