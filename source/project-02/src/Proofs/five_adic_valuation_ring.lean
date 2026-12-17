import Proofs.valuation_derivation_counterexample

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.full_equivalence_data

open smooth_proper_integral_curve AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

namespace main_result_104

local notation "𝐗" => Polynomial.X

theorem ideal_span_five_is_prime : (Ideal.span {(5 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by norm_num)).mpr (Int.prime_iff_natAbs_prime.mpr (by norm_num))

theorem ideal_span_five_ne_bot : Ideal.span {(5 : ℤ)} ≠ ⊥ := by
  simp

def height_one_spectrum_at_five : IsDedekindDomain.HeightOneSpectrum ℤ :=
  IsDedekindDomain.HeightOneSpectrum.ofPrime (Ideal.prime_of_isPrime ideal_span_five_ne_bot ideal_span_five_is_prime)

def valuation_subring_at_five : ValuationSubring ℚ := IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime ℚ height_one_spectrum_at_five

theorem valuation_subring_at_five_ideal_eq : height_one_spectrum_at_five.asIdeal = Ideal.span {(5 : ℤ)} :=
  IsDedekindDomain.HeightOneSpectrum.ofPrime_asIdeal _

instance is_localization_at_prime : IsLocalization.AtPrime valuation_subring_at_five height_one_spectrum_at_five.asIdeal := by
  open IsDedekindDomain.HeightOneSpectrum in
  exact instIsLocalizationPrimeComplAsIdealSubtypeMemValuationSubringValuationSubringAtPrime
    (K := ℚ) height_one_spectrum_at_five

instance adic_completion_is_dvr : IsDiscreteValuationRing valuation_subring_at_five :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ (valuation_subring_at_five_ideal_eq ▸ ideal_span_five_ne_bot) valuation_subring_at_five

theorem unit_iff_not_divisible_by_five (n : ℤ) (h : ¬ (5 : ℤ) ∣ n) : IsUnit (algebraMap ℤ valuation_subring_at_five n) :=
  (IsLocalization.AtPrime.isUnit_to_map_iff valuation_subring_at_five height_one_spectrum_at_five.asIdeal n).mpr
    (by simpa [Ideal.primeCompl, valuation_subring_at_five_ideal_eq, Ideal.mem_span_singleton] using h)

theorem five_not_unit_in_valuation_subring : ¬ IsUnit (5 : valuation_subring_at_five) := by
  have := (IsLocalization.AtPrime.isUnit_to_map_iff valuation_subring_at_five height_one_spectrum_at_five.asIdeal 5).not.mpr
    (by simp [Ideal.primeCompl, valuation_subring_at_five_ideal_eq])
  simpa using this

theorem valuation_subring_proper : valuation_subring_at_five ≠ ⊤ := by
  intro h
  apply five_not_unit_in_valuation_subring
  have hm : ((5 : ℚ))⁻¹ ∈ valuation_subring_at_five := h ▸ ValuationSubring.mem_top _
  have h5 : ((5 : valuation_subring_at_five) : ℚ) = 5 := map_ofNat valuation_subring_at_five.subtype 5
  refine ⟨⟨5, ⟨_, hm⟩, ?_, ?_⟩, rfl⟩ <;> ext <;> simp [h5]

theorem two_is_unit_five_adic_dvr_construction : IsUnit (2 : valuation_subring_at_five) := by
  simpa using unit_iff_not_divisible_by_five 2 (by norm_num)

theorem forty_six_thousand_is_unit : IsUnit (46128 : valuation_subring_at_five) := by
  simpa using unit_iff_not_divisible_by_five 46128 (by norm_num)

def A : valuation_subring_at_five[X] := 𝐗 ^ 8 - 5 * 𝐗 ^ 6 - 𝐗 ^ 2 + 5

def B : valuation_subring_at_five[X] := 5 * 𝐗 ^ 8 - 𝐗 ^ 6 - 5 * 𝐗 ^ 2 + 1

theorem derivative_of_A_expr (R : Type) [CommRing R] :
    derivative (𝐗 ^ 8 - 5 * 𝐗 ^ 6 - 𝐗 ^ 2 + 5 : R[X]) = 8 * 𝐗 ^ 7 - 30 * 𝐗 ^ 5 - 2 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem derivative_of_B_expr (R : Type) [CommRing R] :
    derivative (5 * 𝐗 ^ 8 - 𝐗 ^ 6 - 5 * 𝐗 ^ 2 + 1 : R[X]) = 40 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 10 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat,
    derivative_one]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem derivative_A_five_adic_dvr_construction : derivative A = 8 * 𝐗 ^ 7 - 30 * 𝐗 ^ 5 - 2 * 𝐗 := derivative_of_A_expr _

theorem derivative_B_five_adic_dvr_construction : derivative B = 40 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 10 * 𝐗 := derivative_of_B_expr _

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

theorem bezout_identity_A_five_adic_dvr_construction : (-1016 * 𝐗 ^ 5 + 1210 * 𝐗 ^ 3 + 9150 * 𝐗) * A +
    (127 * 𝐗 ^ 6 - 310 * 𝐗 ^ 4 - 1550 * 𝐗 ^ 2 - 189) * derivative A = 46128 * 𝐗 := by
  rw [derivative_A_five_adic_dvr_construction, A]
  ring

theorem bezout_identity_B_five_adic_dvr_construction : (-189000 * 𝐗 ^ 6 - 21850 * 𝐗 ^ 4 - 4990 * 𝐗 ^ 2 + 46128) * B +
    (23625 * 𝐗 ^ 7 + 1550 * 𝐗 ^ 5 + 310 * 𝐗 ^ 3 - 23563 * 𝐗) * derivative B = 46128 := by
  rw [derivative_B_five_adic_dvr_construction, B]
  ring

theorem is_coprime_of_unit_bezout {R : Type*} [CommRing R] {f g u v w : R} (hw : IsUnit w)
    (h : u * f + v * g = w) : IsCoprime f g := by
  obtain ⟨w', hw'⟩ := hw.exists_left_inv
  exact ⟨w' * u, w' * v, by rw [← hw', ← h]; ring⟩

theorem is_unit_polynomial : IsUnit (46128 : valuation_subring_at_five[X]) := by
  rw [← C_ofNat]
  exact isUnit_C.mpr forty_six_thousand_is_unit

theorem coprime_B_derivative_B : IsCoprime B (derivative B) := is_coprime_of_unit_bezout is_unit_polynomial bezout_identity_B_five_adic_dvr_construction

theorem map_A_subtype : A.map valuation_subring_at_five.subtype = 𝐗 ^ 8 - 5 * 𝐗 ^ 6 - 𝐗 ^ 2 + 5 := by
  simp [A]

theorem map_a_separable : (A.map valuation_subring_at_five.subtype).Separable := by
  rw [Polynomial.Separable, map_A_subtype]
  refine is_coprime_of_unit_bezout (u := -1512 * 𝐗 ^ 6 + 590 * 𝐗 ^ 4 + 6050 * 𝐗 ^ 2 + 46128)
    (v := 189 * 𝐗 ^ 7 - 310 * 𝐗 ^ 5 - 1550 * 𝐗 ^ 3 - 7939 * 𝐗) (w := 230640)
    (by rw [← C_ofNat]; exact isUnit_C.mpr (by norm_num)) ?_
  rw [derivative_of_A_expr]
  ring

theorem squarefree_lift (p : valuation_subring_at_five[X]) (n : ℕ) (hn : IsUnit (p.coeff n))
    (hp : Squarefree (p.map valuation_subring_at_five.subtype)) : Squarefree p := by
  intro b hb
  have hinj : Function.Injective valuation_subring_at_five.subtype := Subtype.val_injective
  have h1 : IsUnit (b.map valuation_subring_at_five.subtype) := by
    apply hp
    simpa [Polynomial.map_mul] using Polynomial.map_dvd valuation_subring_at_five.subtype hb
  have h2 : b.natDegree = 0 := by
    rw [← natDegree_map_eq_of_injective hinj]
    exact natDegree_eq_zero_of_isUnit h1
  rw [eq_C_of_natDegree_eq_zero h2] at hb ⊢
  rw [← C_mul, C_dvd_iff_dvd_coeff] at hb
  exact isUnit_C.mpr (isUnit_of_mul_isUnit_left (isUnit_of_dvd_unit (hb n) hn))

theorem a_coeff_8_eq_one : A.coeff 8 = 1 := by
  have := monic_A
  rw [Monic, leadingCoeff, nat_degree_A] at this
  exact this

theorem b_coeff_0_eq_one : B.coeff 0 = 1 := by
  rw [← reverse_A_eq_B, coeff_zero_reverse]
  exact monic_A

theorem a_coeff_0_eq_five : A.coeff 0 = 5 := by
  simp [A, coeff_X_pow]

theorem a_coeff_1_eq_zero : A.coeff 1 = 0 := by
  simp [A, coeff_X_pow]

theorem proj_X_in_away_one : (𝐗 : valuation_subring_at_five[X]) ∈ Ideal.span {A, derivative A} := by
  obtain ⟨w, hw⟩ := is_unit_polynomial.exists_left_inv
  rw [Ideal.mem_span_pair]
  refine ⟨w * (-1016 * 𝐗 ^ 5 + 1210 * 𝐗 ^ 3 + 9150 * 𝐗),
    w * (127 * 𝐗 ^ 6 - 310 * 𝐗 ^ 4 - 1550 * 𝐗 ^ 2 - 189), ?_⟩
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
  have hu : IsUnit (aeval c (46128 : valuation_subring_at_five[X])) := is_unit_polynomial.map _
  exact (hu.mul_right_eq_zero).mp h.symm

end main_result_104

theorem main_result_104 : dvr_polynomial_existence_alias := by
  refine ⟨main_result_104.valuation_subring_at_five, inferInstance, main_result_104.A, main_result_104.valuation_subring_proper, main_result_104.two_is_unit_five_adic_dvr_construction, main_result_104.monic_A,
    main_result_104.nat_degree_A, main_result_104.map_a_separable.squarefree,
    main_result_104.squarefree_lift _ 8 (by rw [main_result_104.a_coeff_8_eq_one]; exact isUnit_one)
      main_result_104.map_a_separable.squarefree, ?_, main_result_104.quotient_formally_unramified_five_adic_dvr_construction, ?_, main_result_104.cons_zero_extend, ?_, ?_⟩
  · rw [main_result_104.reverse_A_eq_B]
    exact (Polynomial.Separable.squarefree main_result_104.coprime_B_derivative_B)
  · rw [main_result_104.reverse_A_eq_B]
    exact main_result_104.coprime_B_derivative_B
  · rw [main_result_104.a_coeff_0_eq_five]
    exact main_result_104.five_not_unit_in_valuation_subring
  · rw [main_result_104.a_coeff_1_eq_zero]
    exact not_isUnit_zero

end bounded_height_framework.scheme_height_bounds.full_equivalence_data
