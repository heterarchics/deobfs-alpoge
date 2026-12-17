import Proofs.bivariate_poly_homogenization
import Proofs.bivariate_poly_reduction
import Proofs.coefficient_sum_house_bound

noncomputable section
namespace multivariate_polynomial_homogeneous.house_gauss_norm_bounds
open bounded_height_framework bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module bounded_height_framework.D

private theorem coeff_swap_bivariate {R : Type*} [CommRing R] (G : MvPolynomial (Fin 2) R) (j k : ℕ) :
    ((mv_to_univariate_eval_height_bound_transcendence G).coeff j).coeff k = G.coeff (Finsupp.single 0 k + Finsupp.single 1 j) := by
  refine MvPolynomial.induction_on' G (fun u a => ?_) (fun p q hp hq => ?_)
  · have hu : mv_to_univariate_eval_height_bound_transcendence (MvPolynomial.monomial u a) = C (C a * X ^ u 0) * X ^ u 1 := by
      rw [mv_to_univariate_eval_height_bound_transcendence, MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two]
      simp only [RingHom.coe_comp, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        C_mul, C_pow]
      ring
    have key : u = Finsupp.single 0 k + Finsupp.single 1 j ↔ u 0 = k ∧ u 1 = j := by
      constructor
      · rintro rfl
        simp
      · rintro ⟨h0, h1⟩
        ext i
        fin_cases i <;> simp [h0, h1]
    rw [hu, coeff_C_mul_X_pow, MvPolynomial.coeff_monomial]
    by_cases h1 : j = u 1
    · rw [ite_eq_left h1, coeff_C_mul_X_pow]
      by_cases h0 : k = u 0
      · rw [ite_eq_left h0, ite_eq_left (key.mpr ⟨h0.symm, h1.symm⟩)]
      · rw [ite_eq_right h0, ite_eq_right fun h => h0 (key.mp h).1.symm]
    · rw [ite_eq_right h1, coeff_zero, ite_eq_right fun h => h1 (key.mp h).2.symm]
  · rw [mv_to_univariate_eval_height_bound_transcendence, MvPolynomial.eval₂_add, ← mv_to_univariate_eval_height_bound_transcendence, ← mv_to_univariate_eval_height_bound_transcendence, coeff_add, coeff_add, hp, hq]
    simp

variable {K : Type} [Field K] [NumberField K]

private theorem house_of_natural_number_height_bound_transcendence_2 (n : ℕ) : house (((n : 𝓞 K) : K)) = n := by
  simpa using house_intCast (K := K) (n : ℤ)

private theorem house_zero_eq_zero_height_bound_transcendence_2 : house_sum_bivariate_poly (0 : (𝓞 K)[X][X]) = 0 := by
  simp [house_sum_bivariate_poly]

private theorem gauss_norm_one_poly_le_one : house_sum_bivariate_poly (1 : (𝓞 K)[X][X]) ≤ 1 := by
  simpa using house_sum_pow_le (1 : (𝓞 K)[X][X]) 0

private theorem house_of_monomial_coefficient_house_gauss_norm_bounds (n : ℕ) (a : 𝓞 K) : house_sum_bivariate_poly (C (monomial n a)) =
    house (a : K) := by
  rw [house_of_constant_poly]
  rw [Finset.sum_subset (support_monomial_subset n a) fun m _ hm => by
    rw [notMem_support_iff.mp hm]
    simp [house]]
  rw [Finset.sum_singleton, coeff_monomial_same]

private theorem house_bound_of_scaled_polynomial (δ e : ℕ) (p : (𝓞 K)[X]) {M : ℝ}
    (hM : ∀ k, house ((p.coeff k : 𝓞 K) : K) ≤ M) :
    house_sum_bivariate_poly (C (homogenized_coefficient_sum δ (e : 𝓞 K) p)) ≤ (δ + 1) * M * (e + 1) ^ δ := by
  have omega1_relation : 0 ≤ M := (house_nonneg _).trans (hM 0)
  have he : (0 : ℝ) ≤ e := e.cast_nonneg
  have h_linear_map_2 : house_sum_bivariate_poly (C (C (e : 𝓞 K) * X + 1)) ≤ e + 1 := by
    calc house_sum_bivariate_poly (C (C (e : 𝓞 K) * X + 1)) = house_sum_bivariate_poly (C (monomial 1 (e : 𝓞 K)) + 1) := by
          rw [C_mul_X_eq_monomial, map_add, map_one]
      _ ≤ house_sum_bivariate_poly (C (monomial 1 (e : 𝓞 K))) + house_sum_bivariate_poly 1 := iterated_house_add_le _ _
      _ ≤ e + 1 := by
          rw [house_of_monomial_coefficient_house_gauss_norm_bounds, house_of_natural_number_height_bound_transcendence_2]
          linarith [gauss_norm_one_poly_le_one (K := K)]
  have hX (m : ℕ) : house_sum_bivariate_poly (C (X : (𝓞 K)[X]) ^ m) ≤ 1 := by
    refine (house_sum_pow_le _ m).trans ?_
    rw [← monomial_one_one_eq_X, house_of_monomial_coefficient_house_gauss_norm_bounds]
    have h1 : house (1 : K) = 1 := by simpa using house_of_natural_number_height_bound_transcendence_2 (K := K) 1
    simp [h1]
  rw [homogenized_coefficient_sum, map_sum]
  calc house_sum_bivariate_poly (∑ k ∈ Finset.range (δ + 1), C
        (C (p.coeff k) * (C (e : 𝓞 K) * X + 1) ^ k * X ^ (δ - k)))
      ≤ ∑ k ∈ Finset.range (δ + 1),
          house_sum_bivariate_poly (C (C (p.coeff k) * (C (e : 𝓞 K) * X + 1) ^ k * X ^ (δ - k))) :=
        Finset.le_sum_of_subadditive house_sum_bivariate_poly house_zero_eq_zero_height_bound_transcendence_2.le iterated_house_add_le _ _
    _ ≤ ∑ _k ∈ Finset.range (δ + 1), M * (e + 1) ^ δ := Finset.sum_le_sum fun k hk => by
        have house_pow_le_pow_house : house_sum_bivariate_poly (C (C (e : 𝓞 K) * X + 1) ^ k) ≤ (e + 1) ^ δ :=
          (house_sum_pow_le _ k).trans <| (pow_le_pow_left₀ (by positivity)
            (max_le (by linarith) h_linear_map_2) k).trans
            (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
        rw [map_mul, map_mul, map_pow, map_pow]
        calc _ ≤ house_sum_bivariate_poly (C (C (p.coeff k))) * house_sum_bivariate_poly (C (C (e : 𝓞 K) * X + 1) ^ k) *
              house_sum_bivariate_poly (C X ^ (δ - k)) :=
              (house_mul_le_mul_height_bound_transcendence _ _).trans (mul_le_mul_of_nonneg_right (house_mul_le_mul_height_bound_transcendence _ _)
                  (iterated_house_nonneg _))
          _ ≤ M * (e + 1) ^ δ * 1 := by
              refine mul_le_mul (mul_le_mul ?_ house_pow_le_pow_house (iterated_house_nonneg _) omega1_relation) (hX _)
                  (iterated_house_nonneg _)
                (by positivity)
              rw [← monomial_zero_left (a := p.coeff k), house_of_monomial_coefficient_house_gauss_norm_bounds]
              exact hM k
          _ = M * (e + 1) ^ δ := mul_one _
    _ = (δ + 1) * M * (e + 1) ^ δ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

private theorem quadratic_exponential_inequality_house_gauss_norm_bounds (δ : ℝ) (hδ : 0 ≤ δ) : 2 * δ ^ 2 + δ + 1 ≤
    Real.exp (δ + 1) := by
  have h := Real.sum_le_exp_of_nonneg (x := δ + 1) (by linarith) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  push_cast at h
  nlinarith [mul_nonneg (sq_nonneg (δ - 3)) hδ]

theorem log_house_bound_bivariate_transform (G₀ : MvPolynomial (Fin 2) (𝓞 K)) {δ : ℕ}
    (hδ : G₀.totalDegree ≤ δ) {L : ℝ}
    (hL : 0 ≤ L) (hG : ∀ deg_lex_monomial_order, Real.log (max 1 (house ((G₀.coeff deg_lex_monomial_order : 𝓞 K) : K))) ≤ L) {e : ℕ}
    (he : e ≤ 2 * δ ^ 2 + δ)
    (i j : ℕ) :
    Real.log (max 1 (house ((((lift_univariate_from_bivariate δ (e : 𝓞 K) G₀).coeff i).coeff j : 𝓞 K) : K))) ≤
        (δ + 2) ^ 3 * (L + 1) := by
  set N := (mv_to_univariate_eval_height_bound_transcendence G₀).natDegree with hN
  have h_power_bound : N ≤ δ := (univariate_natDegree_le_totalDegree_height_bound_transcendence G₀).trans hδ
  have hd : (0 : ℝ) ≤ δ := δ.cast_nonneg
  have he0 : (0 : ℝ) ≤ e := e.cast_nonneg
  have h_deg (m k : ℕ) : house ((((mv_to_univariate_eval_height_bound_transcendence G₀).coeff m).coeff k : 𝓞 K) : K) ≤ Real.exp L := by
    have h := hG (Finsupp.single 0 k + Finsupp.single 1 m)
    rw [← coeff_swap_bivariate, Real.log_le_iff_le_exp
        (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at h
    exact (le_max_right _ _).trans h
  set B : ℝ := (δ + 1) * Real.exp L * (e + 1) ^ δ with hB
  have hB1 : 1 ≤ B := by
    have h1 : 1 ≤ ((e : ℝ) + 1) ^ δ := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ Real.exp L := Real.one_le_exp hL
    have h3 : (1 : ℝ) ≤ δ + 1 := by linarith
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ B := mul_le_mul (mul_le_mul h3 h2 zero_le_one (by linarith)) h1 zero_le_one
          (by positivity)
  have hS (m : ℕ) : house_sum_bivariate_poly (C (homogenized_coefficient_sum δ (e : 𝓞 K) ((mv_to_univariate_eval_height_bound_transcendence G₀).coeff m))) ≤ B :=
    house_bound_of_scaled_polynomial δ e _ (h_deg m)
  have hcoeff : (lift_univariate_from_bivariate δ (e : 𝓞 K) G₀).coeff i = (if i = N then 1 else 0) +
      (if i ∈ Finset.range N then homogenized_coefficient_sum δ (e : 𝓞 K) ((mv_to_univariate_eval_height_bound_transcendence G₀).coeff i) *
        homogenized_coefficient_sum δ (e : 𝓞 K) (mv_to_univariate_eval_height_bound_transcendence G₀).leadingCoeff ^ (N - 1 - i) else 0) := by
    rw [lift_univariate_from_bivariate, coeff_add, coeff_X_pow, finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  have hq : house_sum_bivariate_poly (C ((lift_univariate_from_bivariate δ (e : 𝓞 K) G₀).coeff i)) ≤ B ^ δ := by
    rw [hcoeff]
    rcases lt_trichotomy i N with h | h | h
    · rw [ite_eq_right h.ne, ite_eq_left (Finset.mem_range.mpr h), zero_add, map_mul, map_pow]
      calc _ ≤ house_sum_bivariate_poly (C (homogenized_coefficient_sum δ (e : 𝓞 K) ((mv_to_univariate_eval_height_bound_transcendence G₀).coeff i))) *
            house_sum_bivariate_poly (C (homogenized_coefficient_sum δ (e : 𝓞 K) (mv_to_univariate_eval_height_bound_transcendence G₀).leadingCoeff) ^ (N - 1 - i)) :=
                house_mul_le_mul_height_bound_transcendence _ _
        _ ≤ B * B ^ (N - 1 - i) := mul_le_mul (hS i)
            ((house_sum_pow_le _ _).trans (pow_le_pow_left₀ (by positivity) (max_le hB1 (hS N)) _))
            (iterated_house_nonneg _) (by positivity)
        _ = B ^ (N - 1 - i + 1) := (pow_succ' B _).symm
        _ ≤ B ^ δ := pow_le_pow_right₀ hB1 (by omega)
    · rw [ite_eq_left h, ite_eq_right (by simp [h]), add_zero, map_one]
      exact gauss_norm_one_poly_le_one.trans (one_le_pow₀ hB1)
    · rw [ite_eq_right h.ne', ite_eq_right (by simp; omega), add_zero, map_zero, house_zero_eq_zero_height_bound_transcendence_2]
      positivity
  have hh : house ((((lift_univariate_from_bivariate δ (e : 𝓞 K) G₀).coeff i).coeff j : 𝓞 K) : K) ≤ B ^ δ := by
    have h := coeff_house_le_iterated_house (C ((lift_univariate_from_bivariate δ (e : 𝓞 K) G₀).coeff i)) 0 j
    rw [coeff_C_zero] at h
    exact h.trans hq
  have h1 : Real.log (δ + 1) ≤ δ := by
    linarith [Real.log_le_sub_one_of_pos (x := (δ : ℝ) + 1) (by positivity)]
  have h2 : Real.log (e + 1) ≤ δ + 1 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have : (e : ℝ) ≤ 2 * δ ^ 2 + δ := by exact_mod_cast he
    linarith [quadratic_exponential_inequality_house_gauss_norm_bounds (δ : ℝ) hd]
  calc Real.log (max 1 (house ((((lift_univariate_from_bivariate δ (e : 𝓞 K) G₀).coeff i).coeff j : 𝓞 K) : K)))
      ≤ Real.log (B ^ δ) := Real.log_le_log (by positivity) (max_le (one_le_pow₀ hB1) hh)
    _ = δ * (Real.log (δ + 1) + L + δ * Real.log (e + 1)) := by
        rw [Real.log_pow, hB, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow]
    _ ≤ δ * (δ + L + δ * (δ + 1)) := by gcongr
    _ ≤ (δ + 2) ^ 3 * (L + 1) := by
        nlinarith [mul_nonneg (pow_nonneg hd 3) hL, mul_nonneg (pow_nonneg hd 2) hL,
            mul_nonneg hd hL,
          pow_nonneg hd 2, pow_nonneg hd 3]

end multivariate_polynomial_homogeneous.house_gauss_norm_bounds
