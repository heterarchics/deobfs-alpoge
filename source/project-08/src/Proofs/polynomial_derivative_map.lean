module

public import Proofs.weierstrass_division_poly
public import Proofs.rational_function_derivative_2

@[expose] public section

namespace valuation_height_bounds_4

open scoped PowerSeries Polynomial

variable {K : Type} [Field K]

private noncomputable def coefficientwise_derivation (K : Type) [Field K] (P : K⟦X⟧[X]) : K⟦X⟧[X] :=
  PolynomialModule.equivPolynomialSelf ((PowerSeries.derivative (R := K)).mapCoeffs P)

private theorem polynomial_derivative_map_coeff (P : K⟦X⟧[X]) (n : ℕ) :
    (coefficientwise_derivation K P).coeff n = PowerSeries.derivative (R := K) (P.coeff n) :=
  rfl

private theorem polynomial_derivative_map_additive (P Q : K⟦X⟧[X]) :
    coefficientwise_derivation K (P + Q) = coefficientwise_derivation K P + coefficientwise_derivation K Q := by
  ext n
  simp only [Polynomial.coeff_add, polynomial_derivative_map_coeff, map_add]

private theorem polynomial_derivative_map_subtractive (P Q : K⟦X⟧[X]) :
    coefficientwise_derivation K (P - Q) = coefficientwise_derivation K P - coefficientwise_derivation K Q := by
  ext n
  simp only [Polynomial.coeff_sub, polynomial_derivative_map_coeff, map_sub]

private theorem polynomial_derivative_map_leibniz (P Q : K⟦X⟧[X]) :
    coefficientwise_derivation K (P * Q) = P * coefficientwise_derivation K Q + Q * coefficientwise_derivation K P := by
  simp only [coefficientwise_derivation, Derivation.leibniz, map_add, LinearEquiv.map_smul, smul_eq_mul]

private theorem polynomial_derivative_map_constant (a : K⟦X⟧) :
    coefficientwise_derivation K (Polynomial.C a) = Polynomial.C (PowerSeries.derivative (R := K) a) := by
  ext n
  rw [polynomial_derivative_map_coeff, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

private theorem polynomial_derivative_map_X_is_zero : coefficientwise_derivation K (Polynomial.X : K⟦X⟧[X]) = 0 := by
  ext n
  rw [polynomial_derivative_map_coeff, Polynomial.coeff_X]
  split_ifs <;> simp

private theorem polynomial_derivative_map_commutes_with_derivative (P : K⟦X⟧[X]) :
    coefficientwise_derivation K (Polynomial.derivative P) =
      Polynomial.derivative (coefficientwise_derivation K P) := by
  ext n
  rw [polynomial_derivative_map_coeff, Polynomial.coeff_derivative, Polynomial.coeff_derivative,
    polynomial_derivative_map_coeff]
  have h : ((n : K⟦X⟧) + 1) = ((n + 1 : ℕ) : K⟦X⟧) := by push_cast; ring
  rw [h, Derivation.leibniz, Derivation.map_natCast, smul_zero, zero_add, smul_eq_mul, mul_comm]

private noncomputable def power_series_polynomial_to_rational_function (K : Type) [Field K] :
    K⟦X⟧[X] →+* RatFunc (LaurentSeries K) :=
  (algebraMap (LaurentSeries K)[X] (RatFunc (LaurentSeries K))).comp
    (Polynomial.mapRingHom (HahnSeries.ofPowerSeries ℤ K))

private theorem laurent_series_map_injective : Function.Injective (power_series_polynomial_to_rational_function K) :=
  (IsFractionRing.injective (LaurentSeries K)[X] (RatFunc (LaurentSeries K))).comp
    (Polynomial.map_injective _ HahnSeries.ofPowerSeries_injective)

private theorem power_series_polynomial_to_rational_function_nonzero {P : K⟦X⟧[X]} (hP : P ≠ 0) : power_series_polynomial_to_rational_function K P ≠ 0 := by
  rw [Ne, ← map_zero (power_series_polynomial_to_rational_function K)]
  exact fun h => hP (laurent_series_map_injective h)

private theorem power_series_polynomial_to_rational_function_X : power_series_polynomial_to_rational_function K Polynomial.X = RatFunc.X := by
  simp [power_series_polynomial_to_rational_function, RatFunc.algebraMap_X]

private theorem power_series_polynomial_to_rational_function_C (a : K⟦X⟧) :
    power_series_polynomial_to_rational_function K (Polynomial.C a) = RatFunc.C (HahnSeries.ofPowerSeries ℤ K a) := by
  simp [power_series_polynomial_to_rational_function, RatFunc.algebraMap_C]

private theorem power_series_polynomial_to_rational_function_quotient_rule (n q : K⟦X⟧[X]) (hq : q ≠ 0) :
    rat_func_derivative (power_series_polynomial_to_rational_function K n / power_series_polynomial_to_rational_function K q) =
      power_series_polynomial_to_rational_function K (Polynomial.derivative n * q - n * Polynomial.derivative q) /
        power_series_polynomial_to_rational_function K q ^ 2 := by
  have hq' : q.map (HahnSeries.ofPowerSeries ℤ K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff HahnSeries.ofPowerSeries_injective).mpr hq
  have h := ratfunc_derivative_quotient_rule_valuation_height_bounds_5 (n.map (HahnSeries.ofPowerSeries ℤ K))
    (q.map (HahnSeries.ofPowerSeries ℤ K)) hq'
  simp only [Polynomial.derivative_map] at h
  simp only [power_series_polynomial_to_rational_function, RingHom.comp_apply, Polynomial.coe_mapRingHom, map_sub, map_mul]
  exact h

private theorem sum_quotient_equals_common_denominator {F : Type} [Field F] (s : Finset ℕ) (u v : ℕ → F)
    (boolean_component_weight : ∀ k ∈ s, v k ≠ 0) :
    ∑ k ∈ s, u k / v k = (∑ k ∈ s, u k * ∏ j ∈ s.erase k, v j) / ∏ k ∈ s, v k := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hP : ∏ j ∈ s.erase k, v j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => boolean_component_weight j (Finset.mem_of_mem_erase hj)
  rw [← Finset.mul_prod_erase s v hk, mul_div_mul_right _ _ hP]

private noncomputable def prod_squared_linear_factors (p : ℕ) (x : ℕ → K⟦X⟧) : K⟦X⟧[X] :=
  ∏ k ∈ Finset.Ico 1 p, (Polynomial.X - Polynomial.C (x k)) ^ 2

private noncomputable def hermite_interpolation_numerator (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧) : K⟦X⟧[X] :=
  ∑ k ∈ Finset.Ico 1 p,
    (Polynomial.C (3 * x k ^ 2 + A) * (Polynomial.X - Polynomial.C (x k)) +
        Polynomial.C (2 * (x k ^ 3 + A * x k + B))) *
      ∏ j ∈ (Finset.Ico 1 p).erase k, (Polynomial.X - Polynomial.C (x j)) ^ 2

private theorem derivative_quotient_equals_hahn_series (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧) :
    power_series_polynomial_to_rational_function K (Polynomial.X * prod_squared_linear_factors p x + hermite_interpolation_numerator A B p x) /
        power_series_polynomial_to_rational_function K (prod_squared_linear_factors p x) =
      division_poly_partial_fractions (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) := by
  have he : ∀ k, power_series_polynomial_to_rational_function K (Polynomial.X - Polynomial.C (x k)) =
      RatFunc.X - RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k)) := by
    intro k
    rw [map_sub, power_series_polynomial_to_rational_function_X, power_series_polynomial_to_rational_function_C]
  have kernel_nonzero : ∀ k, RatFunc.X - RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k)) ≠ 0 := by
    intro k
    rw [← he]
    exact power_series_polynomial_to_rational_function_nonzero (Polynomial.X_sub_C_ne_zero _)
  have hQ : power_series_polynomial_to_rational_function K (prod_squared_linear_factors p x) ≠ 0 := by
    rw [prod_squared_linear_factors, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => by rw [map_pow, he]; exact pow_ne_zero 2 (kernel_nonzero k)
  unfold division_poly_partial_fractions
  rw [map_add, add_div, map_mul, mul_div_assoc, div_self hQ, mul_one, power_series_polynomial_to_rational_function_X]
  congr 1
  have log_height_bound : ∀ k ∈ Finset.Ico 1 p,
      RatFunc.C (3 * HahnSeries.ofPowerSeries ℤ K (x k) ^ 2 + HahnSeries.ofPowerSeries ℤ K A) /
          (RatFunc.X - RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k))) +
        2 * RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k) ^ 3 +
            HahnSeries.ofPowerSeries ℤ K A * HahnSeries.ofPowerSeries ℤ K (x k) +
              HahnSeries.ofPowerSeries ℤ K B) /
          (RatFunc.X - RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k))) ^ 2 =
      power_series_polynomial_to_rational_function K (Polynomial.C (3 * x k ^ 2 + A) * (Polynomial.X - Polynomial.C (x k)) +
          Polynomial.C (2 * (x k ^ 3 + A * x k + B))) /
        power_series_polynomial_to_rational_function K ((Polynomial.X - Polynomial.C (x k)) ^ 2) := by
    intro k _
    have h1 := kernel_nonzero k
    simp only [map_add, map_mul, map_pow, map_sub, power_series_polynomial_to_rational_function_C, power_series_polynomial_to_rational_function_X, map_ofNat] at h1 ⊢
    field_simp
  rw [Finset.sum_congr rfl log_height_bound, sum_quotient_equals_common_denominator _ _ _ fun k _ => power_series_polynomial_to_rational_function_nonzero
    (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _)), hermite_interpolation_numerator, prod_squared_linear_factors, map_sum, map_prod]
  simp only [map_mul, map_prod]

private theorem prod_squared_linear_factors_monic (p : ℕ) (x : ℕ → K⟦X⟧) : (prod_squared_linear_factors p x).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun k _ => (Polynomial.monic_X_sub_C (x k)).pow 2

private theorem nat_degree_prod_squared_linear_factors (s : Finset ℕ) (x : ℕ → K⟦X⟧) :
    (∏ j ∈ s, (Polynomial.X - Polynomial.C (x j)) ^ 2).natDegree = 2 * s.card := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => (Polynomial.monic_X_sub_C (x k)).pow 2]
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, Finset.sum_const,
    smul_eq_mul]
  ring

private theorem hermite_numerator_degree_bound (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧) :
    (hermite_interpolation_numerator A B p x).natDegree ≤ 2 * (Finset.Ico 1 p).card - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  have hc := Finset.card_erase_of_mem hk
  have hpos : 0 < (Finset.Ico 1 p).card := Finset.card_pos.mpr ⟨k, hk⟩
  have h1 : (Polynomial.C (3 * x k ^ 2 + A) * (Polynomial.X - Polynomial.C (x k)) +
      Polynomial.C (2 * (x k ^ 3 + A * x k + B))).natDegree ≤ 1 := by
    compute_degree
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [nat_degree_prod_squared_linear_factors, hc]
  omega

private theorem wronskian_nonzero_valuation_height_bounds_5 (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧) :
    Polynomial.derivative (Polynomial.X * prod_squared_linear_factors p x + hermite_interpolation_numerator A B p x) *
        prod_squared_linear_factors p x -
      (Polynomial.X * prod_squared_linear_factors p x + hermite_interpolation_numerator A B p x) *
        Polynomial.derivative (prod_squared_linear_factors p x) ≠ 0 := by
  have h_nat_degree_bound : (prod_squared_linear_factors p x).Monic := prod_squared_linear_factors_monic p x
  have total_coeff_degree : (prod_squared_linear_factors p x).natDegree = 2 * (Finset.Ico 1 p).card :=
    nat_degree_prod_squared_linear_factors _ x
  have htail := hermite_numerator_degree_bound A B p x
  set Q := prod_squared_linear_factors p x with hQ
  set M := hermite_interpolation_numerator A B p x with hM
  have hW : Polynomial.derivative (Polynomial.X * Q + M) * Q -
        (Polynomial.X * Q + M) * Polynomial.derivative Q =
      Q ^ 2 + (Polynomial.derivative M * Q - M * Polynomial.derivative Q) := by
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X]
    ring
  rw [hW]
  intro h0
  have h1 : (Q ^ 2).coeff (2 * Q.natDegree) = 1 := by
    have h := (h_nat_degree_bound.pow 2).coeff_natDegree
    rwa [h_nat_degree_bound.natDegree_pow 2] at h
  have h2 : (Polynomial.derivative M * Q - M * Polynomial.derivative Q).coeff
      (2 * Q.natDegree) = 0 := by
    rcases Nat.eq_zero_or_pos (Finset.Ico 1 p).card with hs | hs
    · have omega1_relation : M = 0 := by
        rw [hM, hermite_interpolation_numerator, Finset.card_eq_zero.mp hs, Finset.sum_empty]
      simp [omega1_relation]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · refine Polynomial.natDegree_mul_le.trans_lt ?_
        have := Polynomial.natDegree_derivative_le M
        omega
      · refine Polynomial.natDegree_mul_le.trans_lt ?_
        have := Polynomial.natDegree_derivative_le Q
        omega
  have hc := congrArg (fun P => Polynomial.coeff P (2 * Q.natDegree)) h0
  simp only [Polynomial.coeff_add, h1, h2, add_zero, Polynomial.coeff_zero] at hc
  exact one_ne_zero hc

private theorem derivative_of_elliptic_relation (A B homogeneous_ideal_membership height_bound_thue_siegel : K⟦X⟧) (N Q f W M : K⟦X⟧[X])
    (hf : f = Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B)
    (zero_le_w_mul_d : W = Polynomial.derivative N * Q - N * Polynomial.derivative Q)
    (h_det_eq_2 : M = coefficientwise_derivation K N * Q - N * coefficientwise_derivation K Q) (hW : W ≠ 0)
    (hP : f * W ^ 2 = Q * (N ^ 3 + Polynomial.C homogeneous_ideal_membership * N * Q ^ 2 + Polynomial.C height_bound_thue_siegel * Q ^ 3)) :
    Q * (Polynomial.C (PowerSeries.derivative (R := K) homogeneous_ideal_membership) * N * Q ^ 2 +
        Polynomial.C (PowerSeries.derivative (R := K) height_bound_thue_siegel) * Q ^ 3) =
      (Polynomial.C (PowerSeries.derivative (R := K) A) * Polynomial.X +
          Polynomial.C (PowerSeries.derivative (R := K) B)) * W ^ 2 +
        2 * f * W * Polynomial.derivative M - Polynomial.derivative f * W * M -
          2 * f * Polynomial.derivative W * M := by
  have h1 := congrArg (coefficientwise_derivation K) hP
  have h2 := congrArg Polynomial.derivative hP
  subst hf zero_le_w_mul_d h_det_eq_2
  apply mul_left_cancel₀ hW
  simp only [pow_two, pow_three, polynomial_derivative_map_additive, polynomial_derivative_map_subtractive, polynomial_derivative_map_leibniz,
    polynomial_derivative_map_constant, polynomial_derivative_map_X_is_zero, polynomial_derivative_map_commutes_with_derivative, Polynomial.derivative_add,
    Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
    Polynomial.derivative_C] at h1 h2 ⊢
  linear_combination
    (-(Polynomial.derivative N * Q - N * Polynomial.derivative Q)) * h1 +
      4 * (Polynomial.derivative N * coefficientwise_derivation K Q -
        coefficientwise_derivation K N * Polynomial.derivative Q) * hP +
      (coefficientwise_derivation K N * Q - N * coefficientwise_derivation K Q) * h2

theorem division_poly_derivative_hahn_valuation_height_bounds_5_2 : division_poly_derivative_hahn_valuation_height_bounds_5_3 := by
  intro K _ _ A B p x H
  have hI := derivative_quotient_equals_hahn_series A B p x
  have h_log_height_nonneg : prod_squared_linear_factors p x ≠ 0 := (prod_squared_linear_factors_monic p x).ne_zero
  have h_w_nonneg := wronskian_nonzero_valuation_height_bounds_5 A B p x
  have homogeneous_ideal_mem : HahnSeries.ofPowerSeries ℤ K (division_poly_coeff_a A p x) =
      division_poly_coeff_a (HahnSeries.ofPowerSeries ℤ K A) p (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) := by
    simp only [division_poly_coeff_a, map_sub, map_mul, map_sum, map_add, map_pow, map_ofNat]
  have h_a_pow_bound : HahnSeries.ofPowerSeries ℤ K (division_poly_coeff_b A B p x) =
      division_poly_coeff_b (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) := by
    simp only [division_poly_coeff_b, map_sub, map_mul, map_sum, map_add, map_pow, map_ofNat]
  set Q := prod_squared_linear_factors p x
  set N := Polynomial.X * Q + hermite_interpolation_numerator A B p x
  set W := Polynomial.derivative N * Q - N * Polynomial.derivative Q with zero_le_w_mul_d
  set f : K⟦X⟧[X] := Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B with hf
  set M := coefficientwise_derivation K N * Q - N * coefficientwise_derivation K Q with h_det_eq_2
  set homogeneous_ideal_membership := division_poly_coeff_a A p x
  set height_bound_thue_siegel := division_poly_coeff_b A B p x
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    intro h
    have h3 : f.coeff 3 = 1 := by
      rw [hf]
      simp
    rw [h, Polynomial.coeff_zero] at h3
    exact zero_ne_one h3
  have shifted_poly_eq : power_series_polynomial_to_rational_function K f =
      elliptic_curve_polynomial_valuation_height_bounds_5 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) := by
    simp [hf, elliptic_curve_polynomial_valuation_height_bounds_5, power_series_polynomial_to_rational_function_X, power_series_polynomial_to_rational_function_C]
  have homogeneous_poly_deriv_at_zero : rat_func_derivative (power_series_polynomial_to_rational_function K N / power_series_polynomial_to_rational_function K Q) =
      power_series_polynomial_to_rational_function K W / power_series_polynomial_to_rational_function K Q ^ 2 := power_series_polynomial_to_rational_function_quotient_rule N Q h_log_height_nonneg
  have hq := power_series_polynomial_to_rational_function_nonzero h_log_height_nonneg
  have hw := power_series_polynomial_to_rational_function_nonzero h_w_nonneg
  have hfq := power_series_polynomial_to_rational_function_nonzero rational_in_zmultiples_implies_zero
  unfold division_poly_cubic_identity at H
  rw [← hI, ← homogeneous_ideal_mem, ← h_a_pow_bound, ← shifted_poly_eq, homogeneous_poly_deriv_at_zero, ← power_series_polynomial_to_rational_function_C, ← power_series_polynomial_to_rational_function_C] at H
  have hP : f * W ^ 2 = Q * (N ^ 3 + Polynomial.C homogeneous_ideal_membership * N * Q ^ 2 + Polynomial.C height_bound_thue_siegel * Q ^ 3) := by
    apply laurent_series_map_injective
    field_simp at H
    simp only [map_mul, map_add, map_pow]
    linear_combination H
  have hT := congrArg (power_series_polynomial_to_rational_function K) (derivative_of_elliptic_relation A B homogeneous_ideal_membership height_bound_thue_siegel N Q f W M hf zero_le_w_mul_d h_det_eq_2 h_w_nonneg hP)
  refine ⟨power_series_polynomial_to_rational_function K M / power_series_polynomial_to_rational_function K (f * W), ?_⟩
  have hPi := congrArg (power_series_polynomial_to_rational_function K) hP
  have hd : Polynomial.derivative f = 3 * Polynomial.X ^ 2 + Polynomial.C A := by
    rw [hf, Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_C_mul_X, Polynomial.derivative_C, add_zero]
    simp only [Nat.cast_ofNat, Nat.reduceSub, map_ofNat]
  have hf' : power_series_polynomial_to_rational_function K (Polynomial.derivative f) =
      3 * RatFunc.X ^ 2 + RatFunc.C (HahnSeries.ofPowerSeries ℤ K A) := by
    rw [hd]
    simp only [map_add, map_mul, map_pow, map_ofNat, power_series_polynomial_to_rational_function_X, power_series_polynomial_to_rational_function_C]
  have h2 : (2 : RatFunc (LaurentSeries K)) ≠ 0 := by
    have h2' : (2 : K⟦X⟧[X]) ≠ 0 := by
      intro h
      have h0 : ((2 : ℕ) : K⟦X⟧[X]) = 0 := by exact_mod_cast h
      have h' := congrArg (fun P : K⟦X⟧[X] => PowerSeries.constantCoeff (R := K) (P.coeff 0)) h0
      simp only [Polynomial.natCast_coeff_zero, map_natCast, Polynomial.coeff_zero, map_zero] at h'
      exact two_ne_zero (by exact_mod_cast h' : (2 : K) = 0)
    rw [← map_ofNat (power_series_polynomial_to_rational_function K) 2]
    exact power_series_polynomial_to_rational_function_nonzero h2'
  rw [← hI]
  unfold division_polynomial_weierstrass
  rw [← shifted_poly_eq, power_series_polynomial_to_rational_function_quotient_rule M (f * W) (mul_ne_zero rational_in_zmultiples_implies_zero h_w_nonneg), ← hf']
  simp only [← power_series_polynomial_to_rational_function_C, ← power_series_polynomial_to_rational_function_X]
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat] at hT
  simp only [map_mul, map_add, map_pow] at hPi
  simp only [Polynomial.derivative_mul, map_mul, map_add, map_sub]
  have hg : (power_series_polynomial_to_rational_function K N / power_series_polynomial_to_rational_function K Q) ^ 3 +
      power_series_polynomial_to_rational_function K (Polynomial.C homogeneous_ideal_membership) * (power_series_polynomial_to_rational_function K N / power_series_polynomial_to_rational_function K Q) +
        power_series_polynomial_to_rational_function K (Polynomial.C height_bound_thue_siegel) =
      power_series_polynomial_to_rational_function K f * power_series_polynomial_to_rational_function K W ^ 2 / power_series_polynomial_to_rational_function K Q ^ 4 := by
    rw [eq_div_iff (pow_ne_zero 4 hq)]
    field_simp
    linear_combination (-1 : RatFunc (LaurentSeries K)) * hPi
  rw [hg]
  field_simp
  linear_combination hT

end valuation_height_bounds_4
