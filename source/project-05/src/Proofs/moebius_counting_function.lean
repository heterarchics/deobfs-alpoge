module
public import Proofs.squarefree_counting_conjecture

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial Filter Topology

private def moebius_weighted_count (f : ℤ[X]) (k d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * count_roots_mod_n f (d ^ k) / (d : ℝ) ^ k

private lemma counting_function_linear_bound (f : ℤ[X]) (n : ℕ) : count_roots_mod_n f n ≤ n :=
  (Finset.card_filter_le _ _).trans (Finset.card_range n).le

private lemma counting_function_agrees_with_alt (f : ℤ[X]) (n : ℕ) : valuation_height_bounds_4.squarefree_value_density.count_roots_mod_q f n = count_roots_mod_n f n := rfl

private lemma moebius_weighted_at_zero (f : ℤ[X]) (k : ℕ) : moebius_weighted_count f k 0 = 0 := by
  simp [moebius_weighted_count]

private lemma moebius_weighted_at_one (f : ℤ[X]) (k : ℕ) : moebius_weighted_count f k 1 = 1 := by
  simp [moebius_weighted_count, count_roots_mod_n]

private lemma moebius_weighted_multiplicative (hM : eval_mod_divisibility) (f : ℤ[X]) (k : ℕ) {m n : ℕ} (h : m.Coprime n) :
    moebius_weighted_count f k (m * n) = moebius_weighted_count f k m * moebius_weighted_count f k n := by
  have hμ := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h
  have hρ : count_roots_mod_n f ((m * n) ^ k) = count_roots_mod_n f (m ^ k) * count_roots_mod_n f (n ^ k) := by
    rw [mul_pow]; exact hM f _ _ (Nat.Coprime.pow k k h)
  rw [moebius_weighted_count, moebius_weighted_count, moebius_weighted_count, hμ, hρ]
  push_cast
  ring

private lemma moebius_weighted_euler_factor (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, moebius_weighted_count f k (p ^ e) = 1 - (count_roots_mod_n f (p ^ k) : ℝ) / (p : ℝ) ^ k := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, moebius_weighted_count, count_roots_mod_n, ArithmeticFunction.moebius_apply_prime hp]
    ring
  · intro e he
    have e2_intertwining : 2 ≤ e := by simp at he; omega
    have he1 : e ≠ 1 := by omega
    rw [moebius_weighted_count, ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
    simp [he1]

private lemma separable_polynomial_nonzero {f : ℤ[X]} (hf : (f.map (Int.castRingHom ℚ)).Separable) : f ≠ 0 := by
  rintro rfl
  exact Polynomial.not_separable_zero (by simpa using hf)

private lemma constant_poly_counting_zero (f : ℤ[X]) {k : ℕ} (hk : k ≠ 0) (hf : f ≠ 0) (h0 : f.natDegree = 0) {d : ℕ}
    (hd : (f.coeff 0).natAbs < d) : moebius_weighted_count f k d = 0 := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ x : ℤ, f.eval x = f.coeff 0 := fun x => by
    conv_lhs => rw [eq_C_of_natDegree_eq_zero h0]
    simp
  have hc : f.coeff 0 ≠ 0 := by
    intro hc
    exact hf (by rw [eq_C_of_natDegree_eq_zero h0, hc, map_zero])
  have hρ : count_roots_mod_n f (d ^ k) = 0 := by
    simp only [count_roots_mod_n, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    rw [homogeneous_form_eval_diophantine_approximation_main_2, Int.natCast_dvd] at hx
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) hx
    have h2 := Nat.le_self_pow hk d
    omega
  simp [moebius_weighted_count, hρ]

private lemma counting_function_polynomial_bound (hR : squarefree_power_growth_bound) (hO : real_power_inequality) {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) (total_coeff_degree : 1 ≤ f.natDegree) {k : ℕ} (hk : 2 ≤ k) :
    ∃ K : ℝ, ∀ d : ℕ, ‖moebius_weighted_count f k d‖ ≤ K * (d : ℝ) ^ ((1 / 2 : ℝ) - 2) := by
  obtain ⟨C, hC⟩ := hR f k hf total_coeff_degree (by omega)
  obtain ⟨C', hC'⟩ := hO f.natDegree (1 / 2) (by norm_num)
  have h_witness_cond : 1 ≤ C' := by simpa using hC' 1 le_rfl
  have h_nonneg_c_prime : 0 ≤ C' := by linarith
  refine ⟨C * C', fun d => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [moebius_weighted_at_zero, norm_zero]
    positivity
  by_cases hsq : Squarefree d
  · have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hρ : (count_roots_mod_n f (d ^ k)  : ℝ) ≤ C * C' * (d : ℝ) ^ (1 / 2 : ℝ) := by
      calc (count_roots_mod_n f (d ^ k) :   ℝ) ≤ C * (f.natDegree : ℝ) ^ d.primeFactors.card := by
            exact_mod_cast hC d hsq
        _ ≤ C * (C' * (d : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hC' d hd) (Nat.cast_nonneg _)
        _ = C * C' * (d : ℝ) ^ (1 / 2 : ℝ) := by ring
    have house_pow_le_pow_house : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ k := pow_le_pow_right₀ (by exact_mod_cast hd) hk
    have hsplit : (d : ℝ) ^ ((1 / 2 : ℝ) - 2) = (d : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ 2 := by
      rw [Real.rpow_sub hd', Real.rpow_two]
    rw [hsplit, Real.norm_eq_abs, moebius_weighted_count, abs_div, abs_mul, Nat.abs_cast, abs_pow, Nat.abs_cast]
    calc |(ArithmeticFunction.moebius d : ℝ)| * count_roots_mod_n f (d ^ k) / (d : ℝ) ^ k
        ≤ 1 * (C * C' * (d : ℝ) ^ (1 / 2 : ℝ)) / (d : ℝ) ^ k := by
          gcongr
      _ ≤ C * C' * ((d : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ 2) := by
          rw [one_mul, mul_div_assoc]
          gcongr
  · have hμ : ArithmeticFunction.moebius d = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
    simp only [moebius_weighted_count, hμ, Int.cast_zero, zero_mul, zero_div, norm_zero]
    positivity

private lemma counting_function_summable (hR : squarefree_power_growth_bound) (hO : real_power_inequality) {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun d => ‖moebius_weighted_count f k d‖) := by
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | total_coeff_degree
  · refine summable_of_ne_finset_zero (s := Finset.range ((f.coeff 0).natAbs + 1)) fun d hd => ?_
    rw [constant_poly_counting_zero f (by omega) (separable_polynomial_nonzero hf) h0 (by simp at hd; omega), norm_zero]
  · obtain ⟨K, hK⟩ := counting_function_polynomial_bound hR hO hf total_coeff_degree hk
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hK
      ((Real.summable_nat_rpow.mpr (by norm_num)).mul_left K)

private lemma partial_count_euler_product_formula (f : ℤ[X]) (k z : ℕ) :
    valuation_height_bounds_4.squarefree_value_density.product_density_primes_upto_z f k z = ∏ p ∈ Nat.primesBelow (z + 1), ∑' e : ℕ, moebius_weighted_count f k (p ^ e) := by
  unfold valuation_height_bounds_4.squarefree_value_density.product_density_primes_upto_z Nat.primesBelow
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [moebius_weighted_euler_factor f k (Finset.mem_filter.mp hp).2, valuation_height_bounds_4.squarefree_value_density.local_density_factor_valuation_height_bounds_5, counting_function_agrees_with_alt]

private lemma local_factor_bounded (f : ℤ[X]) (k p : ℕ) :
    0 ≤ valuation_height_bounds_4.squarefree_value_density.local_density_factor_valuation_height_bounds_5 f k p ∧ valuation_height_bounds_4.squarefree_value_density.local_density_factor_valuation_height_bounds_5 f k p ≤ 1 := by
  rw [valuation_height_bounds_4.squarefree_value_density.local_density_factor_valuation_height_bounds_5, counting_function_agrees_with_alt]
  have h : (count_roots_mod_n f (p ^ k) : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast counting_function_linear_bound f (p ^ k)
  constructor
  · rw [sub_nonneg]; exact div_le_one_of_le₀ h (by positivity)
  · have : 0 ≤ (count_roots_mod_n f (p ^ k) : ℝ) / (p : ℝ) ^ k := by positivity
    linarith

private lemma partial_count_antitone (f : ℤ[X]) (k : ℕ) : Antitone (valuation_height_bounds_4.squarefree_value_density.product_density_primes_upto_z f k) := by
  intro y z hyz
  unfold valuation_height_bounds_4.squarefree_value_density.product_density_primes_upto_z
  have hsub : (Finset.range (y + 1)).filter Nat.Prime ⊆ (Finset.range (z + 1)).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.range_subset_range.mpr (by omega))
  rw [← Finset.prod_sdiff hsub]
  refine mul_le_of_le_one_left (Finset.prod_nonneg fun p _ => (local_factor_bounded f k p).1)
    (Finset.prod_le_one₀ (fun p _ => (local_factor_bounded f k p).1) fun p _ => (local_factor_bounded f k p).2)

theorem main_result_squarefree_value_density_3 (hM : eval_mod_divisibility) (hR : squarefree_power_growth_bound) (hO : real_power_inequality) : separable_counting_conjecture := by
  intro f hf k hk
  have hfd : dirichlet_series_root_count f k = ∑' d : ℕ, moebius_weighted_count f k d := rfl
  have hlim : Tendsto (valuation_height_bounds_4.squarefree_value_density.product_density_primes_upto_z f k) atTop (𝓝 (dirichlet_series_root_count f k)) := by
    rw [hfd]
    have h := (EulerProduct.eulerProduct (moebius_weighted_at_one f k) (fun h => moebius_weighted_multiplicative hM f k h)
      (counting_function_summable hR hO hf hk) (moebius_weighted_at_zero f k)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, ← partial_count_euler_product_formula] using h
  have hinf := tendsto_atTop_ciInf (partial_count_antitone f k)
    ⟨0, by rintro _ ⟨z, rfl⟩; exact Finset.prod_nonneg fun p _ => (local_factor_bounded f k p).1⟩
  exact tendsto_nhds_unique hlim hinf

end bounded_height_framework.squarefree_value_density_3
