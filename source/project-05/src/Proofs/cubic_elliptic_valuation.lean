module

public import Proofs.cubic_height_threshold_bounds
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds NumberField IsDedekindDomain Polynomial Module Rat.HeightOneSpectrum

private theorem cubic_int_to_rat_map (A B : ℤ) :
    (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) =
      (X ^ 3 + C A * X + C B : ℤ[X]).map (Int.castRingHom ℚ) := by
  simp [Polynomial.map_add, Polynomial.map_mul]

private theorem cubic_coeff_is_integral (A B : ℤ) (i : ℕ) :
    IsIntegral ℤ ((X ^ 3 + C (A : ℚ) * X + C (B : ℚ)).coeff i) := by
  have hint : ∀ n : ℤ, IsIntegral ℤ (n : ℚ) := fun n => by
    simpa using isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := n)
  rw [cubic_int_to_rat_map, coeff_map, eq_intCast]
  exact hint _

private theorem cubic_is_monic (A B : ℤ) : (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)).Monic := by
  monicity!

private theorem cubic_nat_degree_eq_three (A B : ℤ) :
    (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)).natDegree = 3 := by
  compute_degree!

private theorem cubic_squarefree_when_discriminant_nonzero {A B : ℤ} (h : elliptic_curve_discriminant A B ≠ 0) :
    Squarefree (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) := by
  refine Polynomial.Separable.squarefree ?_
  have hD : ((elliptic_curve_discriminant A B : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h
  have homogeneous_poly_deriv_at_zero : derivative (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) = 3 * X ^ 2 + C (A : ℚ) := by
    rw [derivative_add, derivative_add, derivative_X_pow, derivative_C_mul_X, derivative_C,
      add_zero]
    norm_num [C_ofNat]
  have hC : C ((elliptic_curve_discriminant A B : ℤ) : ℚ) = 4 * C (A : ℚ) ^ 3 + 27 * C (B : ℚ) ^ 2 := by
    simp only [elliptic_curve_discriminant, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, C_add, C_mul,
      C_pow, C_ofNat]
  have key : (27 * C (B : ℚ) - 18 * C (A : ℚ) * X) * (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) +
      (6 * C (A : ℚ) * X ^ 2 - 9 * C (B : ℚ) * X + 4 * C (A : ℚ) ^ 2) *
        derivative (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) = C ((elliptic_curve_discriminant A B : ℤ) : ℚ) := by
    rw [homogeneous_poly_deriv_at_zero, hC]
    ring
  unfold Polynomial.Separable
  refine ⟨C ((elliptic_curve_discriminant A B : ℤ) : ℚ)⁻¹ * (27 * C (B : ℚ) - 18 * C (A : ℚ) * X),
    C ((elliptic_curve_discriminant A B : ℤ) : ℚ)⁻¹ * (6 * C (A : ℚ) * X ^ 2 - 9 * C (B : ℚ) * X + 4 * C (A : ℚ) ^ 2),
    ?_⟩
  have hinv : C ((elliptic_curve_discriminant A B : ℤ) : ℚ)⁻¹ * C ((elliptic_curve_discriminant A B : ℤ) : ℚ) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hD, C_1]
  linear_combination C ((elliptic_curve_discriminant A B : ℤ) : ℚ)⁻¹ * key + hinv

private theorem height_one_ideal_membership (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) :
    (n : 𝓞 ℚ) ∈ v.asIdeal ↔ natGenerator v ∣ n := by
  rw [natGenerator_dvd_iff, ← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) n,
    Ideal.apply_mem_of_equiv_iff]

private theorem valuation_bound_by_denominator (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚ) :
    v.valuation ℚ x ≤ 1 ↔ ¬ natGenerator v ∣ x.den := by
  rw [Rat.valuation_le_one_iff_den, height_one_ideal_membership]

private theorem asIdeal_eq_span_natGenerator (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal = Ideal.span {((natGenerator v : ℕ) : 𝓞 ℚ)} := by
  have h := congrArg (Ideal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm) (span_natGenerator v)
  rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.map_symm,
    Ideal.comap_map_of_bijective _ (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).bijective] at h
  exact h.symm

private theorem height_one_abs_norm_equals_generator (v : HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm v.asIdeal = natGenerator v := by
  rw [asIdeal_eq_span_natGenerator, Ideal.absNorm_span_natCast, RingOfIntegers.rank, finrank_self, pow_one]

private theorem nat_generator_injective :
    Function.Injective (natGenerator : HeightOneSpectrum (𝓞 ℚ) → ℕ) := fun _ _ h =>
  primesEquiv.injective (Subtype.ext h)

private theorem height_bound_for_integers (n : ℤ) {M : ℝ} (h1 : |(n : ℝ)| ≤ M) (h2 : 1 ≤ M) :
    ht (n : ℚ) ≤ Real.log M := by
  simp only [ht, finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max, Rat.num_intCast,
    Rat.den_intCast]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  exact max_le (by simpa using h1) h2

public theorem log_height_bound_from_condition : prop_log_height_bound_from_condition := by
  intro c hc A B hD S x y hxy hden
  set S' : Finset (HeightOneSpectrum (𝓞 ℚ)) := S.preimage natGenerator
    nat_generator_injective.injOn with hS'
  have hx : integral_outside_set S' x := fun v boolean_component_weight => by
    rw [valuation_bound_by_denominator]
    intro hdvd
    apply boolean_component_weight
    rw [hS', Finset.mem_preimage]
    exact hden _ (Nat.mem_primeFactors.2 ⟨prime_natGenerator v, hdvd, x.den_nz⟩)
  have hy : integral_outside_set S' y := fun v boolean_component_weight => by
    have hxv := hx v boolean_component_weight
    have hint : ∀ n : ℤ, v.valuation ℚ (n : ℚ) ≤ 1 := fun n => by
      rw [valuation_bound_by_denominator]
      simp [(prime_natGenerator v).ne_one]
    have h2 : v.valuation ℚ y ^ 2 ≤ 1 := by
      rw [← map_pow, hxy]
      refine (Valuation.map_add _ _ _).trans
        (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_)) (hint B))
      · rw [map_pow]
        exact pow_le_one' hxv 3
      · rw [map_mul]
        exact mul_le_one' (hint A) hxv
    by_contra hlt
    exact absurd h2 (not_le.2 (one_lt_pow' (not_le.1 hlt) two_ne_zero))
  have key := hc ℚ (finrank_self ℚ) _ (cubic_is_monic A B) (cubic_nat_degree_eq_three A B)
    (cubic_squarefree_when_discriminant_nonzero hD) (cubic_coeff_is_integral A B) S' 2 x y rfl hx hy
    (by simp [hxy])
  simp only [discr_rat, Int.cast_one, abs_one, Real.log_one, add_zero] at key
  have h_approx_bound_12 : ht x = Height.logHeight₁ x := by simp [ht]
  have hJ1 : (1 : ℝ) ≤ max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2 :=
    le_trans (by norm_num) (le_max_right _ _)
  have left_kernel_of_one_minus_eps : 0 ≤ log_height_bound_valuation_height_bounds_5_3 A B := Real.log_nonneg hJ1
  have hA : ht (A : ℚ) ≤ log_height_bound_valuation_height_bounds_5_3 A B := by
    refine height_bound_for_integers A ?_ hJ1
    rcases le_or_gt |(A : ℝ)| 1 with h | h
    · exact le_trans (by linarith) (le_max_right _ _)
    · refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_left _ _))
      exact le_self_pow₀ h.le (by norm_num)
  have hB : ht (B : ℚ) ≤ log_height_bound_valuation_height_bounds_5_3 A B := by
    refine height_bound_for_integers B ?_ hJ1
    rcases le_or_gt |(B : ℝ)| 1 with h | h
    · exact le_trans (by linarith) (le_max_right _ _)
    · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
      rw [← sq_abs]
      exact le_self_pow₀ h.le two_ne_zero
  have h0 : ht (0 : ℚ) = 0 := by simp [ht, Height.logHeight₁_zero]
  have h1 : ht (1 : ℚ) = 0 := by simp [ht, Height.logHeight₁_one]
  have h_deg : poly_height (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) ≤ 2 * log_height_bound_valuation_height_bounds_5_3 A B := by
    simp only [poly_height, cubic_nat_degree_eq_three, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    norm_num [h0, h1]
    linarith
  have hsum : 0 ≤ ∑ p ∈ S, Real.log p := Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
  have hnorm : sum_log_abs_norm_valuation_height_bounds_5 S' ≤ ∑ p ∈ S, Real.log p := by
    classical
    simp only [sum_log_abs_norm_valuation_height_bounds_5, finrank_self, Nat.cast_one, div_one, height_one_abs_norm_equals_generator]
    rw [hS', Finset.sum_preimage' natGenerator S _ (fun p : ℕ => Real.log p)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun p _ _ => Real.log_natCast_nonneg p
  rw [h_approx_bound_12] at key
  have hT : 1 + poly_height (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) + sum_log_abs_norm_valuation_height_bounds_5 S' ≤
      2 * (1 + log_height_bound_valuation_height_bounds_5_3 A B + ∑ p ∈ S, Real.log p) := by
    linarith
  have e2 := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α := ℝ) c)
  linarith

end valuation_height_bounds_4

