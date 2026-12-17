module
public import Proofs.modular_invariant_axioms

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups

private lemma primitive_root_12_satisfies_quadratic {L : Type*} [Field L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ 12) : ζ ^ 4 - ζ ^ 2 + 1 = 0 := by
  have h12 : ζ ^ 12 = 1 := hζ.pow_eq_one
  have reduction_coordinate_height_dichotomy : ζ ^ 6 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h4 : ζ ^ 4 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have a6_ne_zero : ζ ^ 6 + 1 = 0 := by
    have : (ζ ^ 6 - 1) * (ζ ^ 6 + 1) = 0 := by linear_combination h12
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) reduction_coordinate_height_dichotomy
    · exact h
  have h2 : ζ ^ 2 + 1 ≠ 0 := by
    intro h
    apply h4
    linear_combination (ζ ^ 2 - 1) * h
  have : (ζ ^ 2 + 1) * (ζ ^ 4 - ζ ^ 2 + 1) = 0 := by linear_combination a6_ne_zero
  exact (mul_eq_zero.mp this).resolve_left h2

private lemma different_ideal_norm_bound_cyclo12 {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] {ζ : L} (hζ : IsPrimitiveRoot ζ 12)
    (hgen : Algebra.adjoin K {ζ} = ⊤) :
    Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) ^ 2 ≤ 12 ^ finrank ℚ L := by
  let x : 𝓞 L := ⟨ζ, hζ.isIntegral (by norm_num)⟩
  have h_def_specialization : algebraMap (𝓞 L) L x = ζ := rfl
  have hxq : x ^ 4 - x ^ 2 + 1 = 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    simp only [map_add, map_sub, map_pow, map_one, map_zero, h_def_specialization]
    exact primitive_root_12_satisfies_quadratic hζ
  have hx12 : x ^ 12 = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    simp only [map_pow, map_one, h_def_specialization]
    exact hζ.pow_eq_one
  have hint : IsIntegral (𝓞 K) x := IsIntegralClosure.isIntegral (𝓞 K) L x
  obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd hint
    (p := (X ^ 4 - X ^ 2 + 1 : (𝓞 K)[X])) (by simp [hxq])
  set δ := aeval x (derivative (minpoly (𝓞 K) x)) with hδ
  have H_product_rule : δ * aeval x g = 4 * x ^ 3 - 2 * x := by
    have := congr_arg (fun p => aeval x (derivative p)) hg
    simp only [derivative_mul, map_add, map_mul, minpoly.aeval, zero_mul, add_zero] at this
    rw [← hδ] at this
    rw [← this]
    simp only [derivative_X_pow, derivative_one, map_sub, map_mul, aeval_X_pow, map_zero,
      map_natCast]
    norm_num
  have hsq : (4 * x ^ 3 - 2 * x) ^ 2 = algebraMap ℤ (𝓞 L) (-12) * x ^ 2 := by
    simp only [map_neg, map_ofNat]
    linear_combination (16 * x ^ 2) * hxq
  have h_descent_approx : Algebra.norm ℤ x ^ 2 = 1 := by
    have h : Algebra.norm ℤ x ^ 12 = 1 := by rw [← map_pow, hx12, map_one]
    exact Int.isUnit_sq (IsUnit.of_pow_eq_one h (by norm_num))
  have scalar_point_eq_zero : Algebra.norm ℤ (4 * x ^ 3 - 2 * x) ^ 2 = (-12) ^ finrank ℚ L := by
    rw [← map_pow, hsq, map_mul, map_pow, h_descent_approx, mul_one, Algebra.norm_algebraMap,
      RingOfIntegers.rank]
  have h_norm_ne_zero_3 : Algebra.norm ℤ (4 * x ^ 3 - 2 * x) ≠ 0 := by
    intro h
    rw [h] at scalar_point_eq_zero
    exact pow_ne_zero (finrank ℚ L) (by norm_num : (-12 : ℤ) ≠ 0) (by simpa using scalar_point_eq_zero.symm)
  have hmem : δ ∈ differentIdeal (𝓞 K) (𝓞 L) :=
    aeval_derivative_mem_differentIdeal (𝓞 K) K L x (by rw [h_def_specialization]; exact hgen)
  have hdvd : Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) ∣
      (Algebra.norm ℤ (4 * x ^ 3 - 2 * x)).natAbs := by
    have h1 := map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.mpr hmem)
    rw [Ideal.absNorm_span_singleton] at h1
    refine h1.trans (Int.natAbs_dvd_natAbs.mpr ⟨Algebra.norm ℤ (aeval x g), ?_⟩)
    rw [← map_mul, H_product_rule]
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr h_norm_ne_zero_3) hdvd
  calc Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) ^ 2
      ≤ (Algebra.norm ℤ (4 * x ^ 3 - 2 * x)).natAbs ^ 2 := Nat.pow_le_pow_left hle 2
    _ = 12 ^ finrank ℚ L := by
      rw [← Int.natAbs_pow, scalar_point_eq_zero, Int.natAbs_pow]
      rfl

theorem cyclotomic_12_degree_discriminant_bound {K : Type} [Field K] [NumberField K] :
    finrank ℚ (CyclotomicField 12 K) ≤ 4 * finrank ℚ K ∧
      |(discr (CyclotomicField 12 K) : ℝ)| ≤ |(discr K : ℝ)| ^ 4 * 144 ^ finrank ℚ K := by
  set L := CyclotomicField 12 K
  have hζ := IsCyclotomicExtension.zeta_spec 12 K L
  set ζ := IsCyclotomicExtension.zeta 12 K L
  have hgen : Algebra.adjoin K {ζ} = ⊤ := IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hrel : finrank K L ≤ 4 := by
    rw [(hζ.powerBasis K).finrank, hζ.powerBasis_dim K]
    have bounded_integral_power_and_root : aeval ζ (X ^ 4 - X ^ 2 + 1 : K[X]) = 0 := by
      simpa using primitive_root_12_satisfies_quadratic hζ
    have kernel_nonzero : (X ^ 4 - X ^ 2 + 1 : K[X]) ≠ 0 := by
      intro h
      have := congr_arg (fun p => coeff p 0) h
      simp at this
    have total_coeff_degree : (X ^ 4 - X ^ 2 + 1 : K[X]).natDegree = 4 := by compute_degree!
    calc (minpoly K ζ).natDegree ≤ (X ^ 4 - X ^ 2 + 1 : K[X]).natDegree :=
          natDegree_le_of_dvd (minpoly.dvd K ζ bounded_integral_power_and_root) kernel_nonzero
      _ = 4 := total_coeff_degree
  have fold_norm_bound : finrank ℚ L ≤ 4 * finrank ℚ K := by
    rw [← Module.finrank_mul_finrank ℚ K L, mul_comm]
    exact Nat.mul_le_mul_right _ hrel
  refine ⟨fold_norm_bound, ?_⟩
  have hD : Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) ≤ 144 ^ finrank ℚ K := by
    have h := different_ideal_norm_bound_cyclo12 (K := K) hζ hgen
    have h2 : (12 : ℕ) ^ finrank ℚ L ≤ (144 ^ finrank ℚ K) ^ 2 := by
      calc (12 : ℕ) ^ finrank ℚ L ≤ 12 ^ (4 * finrank ℚ K) :=
            Nat.pow_le_pow_right (by norm_num) fold_norm_bound
        _ = (144 ^ finrank ℚ K) ^ 2 := by
          rw [pow_mul, ← pow_mul 144, mul_comm, pow_mul]
          norm_num
    exact (Nat.pow_le_pow_iff_left two_ne_zero).mp (h.trans h2)
  have hK : 1 ≤ (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  have house_pow_le_pow_house : (discr K).natAbs ^ finrank K L ≤ (discr K).natAbs ^ 4 :=
    Nat.pow_le_pow_right hK hrel
  have logHeight_nat_bound : (discr L).natAbs ≤ (discr K).natAbs ^ 4 * 144 ^ finrank ℚ K := by
    rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L), mul_comm]
    exact Nat.mul_le_mul house_pow_le_pow_house hD
  have finrank_eq_2 : ((discr L).natAbs : ℝ) ≤ ((discr K).natAbs : ℝ) ^ 4 * 144 ^ finrank ℚ K := by
    exact_mod_cast logHeight_nat_bound
  simpa [Nat.cast_natAbs, Int.cast_abs] using finrank_eq_2

end valuation_height_bounds_4
