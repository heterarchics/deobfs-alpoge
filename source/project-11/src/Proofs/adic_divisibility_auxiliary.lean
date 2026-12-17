import Proofs.sum_type_poly_eval

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.adic_divisibility_auxiliary
open entropy_decomposition_determinant bounded_height_framework bounded_height_framework.E MvPolynomial hilbert_nullstellensatz_core tower_double_exp_bound

private theorem power_product_rearrangement_adic_divisibility_auxiliary {ι R : Type} [Fintype ι] [CommMonoid R] (q : R)
    (e d : ι → ℕ) (x : ι → R) (D : ℕ) (hD : ∑ i, e i * d i ≤ D) :
    q ^ D * ∏ i, x i ^ d i = q ^ (D - ∑ i, e i * d i) * ∏ i, (q ^ e i * x i) ^ d i := by
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hD]

private theorem p_adic_divisibility_from_rational_root {ι : Type} [Finite ι] (n q p : ℕ) (hp : p.Prime)
    (hpq : ¬ (p : ℤ) ∣ q) (y z : ι → ℤ) (e : ι → ℕ) (P : MvPolynomial ι ℤ)
    (hP : aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) P = 0)
    (hz : ∀ l, (q : ℤ) ^ e l * z l ≡ y l [ZMOD (p : ℤ) ^ n]) : (p : ℤ) ^ n ∣ eval z P := by
  have := Fintype.ofFinite ι
  have zero_character_bounded_denominator : (q : ℚ) ≠ 0 := by
    exact_mod_cast fun h : q = 0 => hpq (by simp [h])
  set D : ℕ := P.support.sup fun d => ∑ i, e i * d i
  have hD : ∀ d ∈ P.support, ∑ i, e i * d i ≤ D :=
    fun d hd => Finset.le_sup (f := fun d : ι →₀ ℕ => ∑ i, e i * d i) hd
  set N : ℤ := ∑ d ∈ P.support, P.coeff d * ((q : ℤ) ^ (D - ∑ i, e i * d i) * ∏ i, y i ^ d i)
    with hN
  have valuation_bound_submodule_2 : N = 0 := by
    have h : (N : ℚ) = (q : ℚ) ^ D * aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) P := by
      rw [aeval_def, eval₂_eq', Finset.mul_sum, hN]
      push_cast
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [algebraMap_int_eq, eq_intCast, mul_left_comm ((q : ℚ) ^ D),
        power_product_rearrangement_adic_divisibility_auxiliary (q : ℚ) e d _ D (hD d hd)]
      simp only [mul_div_cancel₀ _ (pow_ne_zero _ zero_character_bounded_denominator)]
    have h0 : (N : ℚ) = 0 := by rw [h, hP, mul_zero]
    exact_mod_cast h0
  have hcong : (q : ℤ) ^ D * eval z P ≡ N [ZMOD (p : ℤ) ^ n] := by
    rw [eval_eq', Finset.mul_sum, hN]
    refine Int.ModEq.sum fun d hd => ?_
    rw [mul_left_comm ((q : ℤ) ^ D), power_product_rearrangement_adic_divisibility_auxiliary (q : ℤ) e d z D (hD d hd)]
    exact ((Int.ModEq.prod fun i _ => (hz i).pow (d i)).mul_left _).mul_left _
  have hcop : IsCoprime ((p : ℤ) ^ n) ((q : ℤ) ^ D) := by
    refine IsCoprime.pow ?_
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => hpq (Int.natCast_dvd_natCast.mpr h)
  rw [valuation_bound_submodule_2] at hcong
  exact hcop.dvd_of_dvd_mul_left (Int.modEq_zero_iff_dvd.mp hcong)

theorem auxiliary_construction_and_divisibility :
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (pl : ℕ → φ → ι)
      (w : ℕ → φ → ℤ) (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ)
      (q p : ℕ) (z : ι → ℤ),
      p.Prime → ¬ (p : ℤ) ∣ q →
      (∀ i, aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) (ρ i) = 0) →
      (∀ j < s, ∀ f, y (pl j f) = w j f) →
      congruence_modulus_condition q ((p : ℤ) ^ n) y e z →
      (∀ v, congruence_modulus_condition q ((p : ℤ) ^ n) (evaluate_sum_on_type (s := s) (k := k) n y w ρ pl v)
          (degree_map_on_type (s := s) (k := k) n e pl v)
          (eval_sum_type_case (s := s) (k := k) n z ρ (fun j f => X (pl j f)) v)) ∧
        ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c) := by
  intro ι κ φ _ _ _ n s k pl w y e ρ q p z hp hpq hρ hw hz
  refine ⟨fun v => ?_, fun c => p_adic_divisibility_from_rational_root n q p hp hpq y z e (ρ c) (hρ c) hz⟩
  intro l
  rcases v with _ | i | ⟨i, g⟩
  · simp [evaluate_sum_on_type, degree_map_on_type, eval_sum_type_case]
  · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact hz m
    · simp [evaluate_sum_on_type, degree_map_on_type, eval_sum_type_case]
    · simp only [evaluate_sum_on_type, degree_map_on_type, eval_sum_type_case, eval_X]
      rw [← hw j j.isLt f]
      exact hz _
    · simp only [evaluate_sum_on_type, degree_map_on_type, eval_sum_type_case]
      split_ifs
      · exact hz m
      · simp
    · simp [evaluate_sum_on_type, degree_map_on_type, eval_sum_type_case]
  · simp only [evaluate_sum_on_type, degree_map_on_type, pow_zero, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _ <;> simp [eval_sum_type_case]

end multivariate_polynomial_homogeneous.adic_divisibility_auxiliary
