import Proofs.five_adic_valuation_ring

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.polynomial_derivations_and_arithmetic_geometry

open Polynomial
open full_equivalence_data.main_result_104 (valuation_subring_at_five unit_iff_not_divisible_by_five is_coprime_of_unit_bezout)

local notation "𝐗" => Polynomial.X

theorem forty_six_thousand_is_unit : IsUnit (244109376 : valuation_subring_at_five) := by
  simpa using unit_iff_not_divisible_by_five 244109376 (by norm_num)

def A : valuation_subring_at_five[X] := 𝐗 ^ 8 - 25 * 𝐗 ^ 6 - 𝐗 ^ 2 + 25

def B : valuation_subring_at_five[X] := 25 * 𝐗 ^ 8 - 𝐗 ^ 6 - 25 * 𝐗 ^ 2 + 1

theorem derivative_of_A_expr (R : Type) [CommRing R] :
    derivative (𝐗 ^ 8 - 25 * 𝐗 ^ 6 - 𝐗 ^ 2 + 25 : R[X]) = 8 * 𝐗 ^ 7 - 150 * 𝐗 ^ 5 - 2 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem derivative_of_B_expr (R : Type) [CommRing R] :
    derivative (25 * 𝐗 ^ 8 - 𝐗 ^ 6 - 25 * 𝐗 ^ 2 + 1 : R[X]) = 200 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 50 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat,
    derivative_one]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem derivative_A_five_adic_dvr_construction : derivative A = 8 * 𝐗 ^ 7 - 150 * 𝐗 ^ 5 - 2 * 𝐗 := derivative_of_A_expr _

theorem derivative_B_five_adic_dvr_construction : derivative B = 200 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 50 * 𝐗 := derivative_of_B_expr _

theorem nat_degree_A : A.natDegree = 8 := by
  simp only [A]
  compute_degree!

theorem monic_A : A.Monic := by
  simp only [A]
  monicity!

theorem reverse_A_eq_B : A.reverse = B := by
  rw [Polynomial.reverse, nat_degree_A, A, B]
  simp only [← C_ofNat, reflect_add, reflect_sub, reflect_C_mul_X_pow, reflect_monomial,
    reflect_C]
  rw [revAt_le (by norm_num), revAt_le (by norm_num), revAt_le (by norm_num)]
  simp
  ring

theorem bezout_identity_A_five_adic_dvr_construction : (-41672 * 𝐗 ^ 5 + 260350 * 𝐗 ^ 3 + 9763750 * 𝐗) * A +
    (5209 * 𝐗 ^ 6 - 65100 * 𝐗 ^ 4 - 1627500 * 𝐗 ^ 2 - 7813) * derivative A = 244109376 * 𝐗 := by
  rw [derivative_A_five_adic_dvr_construction, A]
  ring

theorem bezout_identity_B_five_adic_dvr_construction : (-976625000 * 𝐗 ^ 6 - 22786250 * 𝐗 ^ 4 - 1041650 * 𝐗 ^ 2 + 244109376) * B +
    (122078125 * 𝐗 ^ 7 + 1627500 * 𝐗 ^ 5 + 65100 * 𝐗 ^ 3 - 122075521 * 𝐗) * derivative B = 244109376 := by
  rw [derivative_B_five_adic_dvr_construction, B]
  ring

theorem is_unit_polynomial : IsUnit (244109376 : valuation_subring_at_five[X]) := by
  rw [← C_ofNat]
  exact isUnit_C.mpr forty_six_thousand_is_unit

theorem coprime_B_derivative_B : IsCoprime B (derivative B) := is_coprime_of_unit_bezout is_unit_polynomial bezout_identity_B_five_adic_dvr_construction

theorem map_A_subtype : A.map valuation_subring_at_five.subtype = 𝐗 ^ 8 - 25 * 𝐗 ^ 6 - 𝐗 ^ 2 + 25 := by
  simp [A]

theorem map_a_separable : (A.map valuation_subring_at_five.subtype).Separable := by
  rw [Polynomial.Separable, map_A_subtype]
  refine is_coprime_of_unit_bezout (u := -62504 * 𝐗 ^ 6 + 130150 * 𝐗 ^ 4 + 6508750 * 𝐗 ^ 2 + 244109376)
    (v := 7813 * 𝐗 ^ 7 - 65100 * 𝐗 ^ 5 - 1627500 * 𝐗 ^ 3 - 40695313 * 𝐗) (w := 6102734400)
    (by rw [← C_ofNat]; exact isUnit_C.mpr (by norm_num)) ?_
  rw [derivative_of_A_expr]
  ring

theorem a_coeff_8_eq_one : A.coeff 8 = 1 := by
  have := monic_A
  rw [Monic, leadingCoeff, nat_degree_A] at this
  exact this

theorem b_coeff_0_eq_one : B.coeff 0 = 1 := by
  rw [← reverse_A_eq_B, coeff_zero_reverse]
  exact monic_A

theorem a_coeff_0_eq_five : A.coeff 0 = 25 := by
  simp [A, coeff_X_pow]

theorem a_coeff_1_eq_zero : A.coeff 1 = 0 := by
  simp [A, coeff_X_pow]

theorem proj_X_in_away_one : (𝐗 : valuation_subring_at_five[X]) ∈ Ideal.span {A, derivative A} := by
  obtain ⟨w, hw⟩ := is_unit_polynomial.exists_left_inv
  rw [Ideal.mem_span_pair]
  refine ⟨w * (-41672 * 𝐗 ^ 5 + 260350 * 𝐗 ^ 3 + 9763750 * 𝐗),
    w * (5209 * 𝐗 ^ 6 - 65100 * 𝐗 ^ 4 - 1627500 * 𝐗 ^ 2 - 7813), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, bezout_identity_A_five_adic_dvr_construction, ← mul_assoc, hw, one_mul]

theorem quotient_formally_unramified_five_adic_dvr_construction : Algebra.FormallyUnramified valuation_subring_at_five (valuation_subring_at_five[X] ⧸ Ideal.span {A, derivative A}) := by
  refine Algebra.FormallyUnramified.of_surjective (Algebra.ofId valuation_subring_at_five _) ?_
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨p.coeff 0, ?_⟩
  rw [Algebra.ofId_apply, ← Ideal.Quotient.mk_algebraMap, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [Ideal.Quotient.eq]
  obtain ⟨r, hr⟩ := X_dvd_iff.mpr (show (C (p.coeff 0) - p).coeff 0 = 0 by simp)
  rw [hr]
  exact Ideal.mul_mem_right _ _ proj_X_in_away_one

theorem cons_zero_extend (k : Type) [Field k] [Algebra valuation_subring_at_five k] (c : k) (ha : aeval c A = 0)
    (hd : aeval c (derivative A) = 0) : c = 0 := by
  have h := congrArg (aeval c) bezout_identity_A_five_adic_dvr_construction
  simp only [map_add, map_mul, ha, hd, mul_zero, add_zero, aeval_X] at h
  have hu : IsUnit (aeval c (244109376 : valuation_subring_at_five[X])) := is_unit_polynomial.map _
  exact (hu.mul_right_eq_zero).mp h.symm

end bounded_height_framework.scheme_height_bounds.polynomial_derivations_and_arithmetic_geometry
