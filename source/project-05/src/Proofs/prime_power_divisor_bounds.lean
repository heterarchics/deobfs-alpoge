module
public import Proofs.radical_abc_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Finset

private lemma exists_order_divisor_of_prime_power_div {a n p : ℕ} (hp : p.Prime) (hn : 0 < n) (ha : 1 ≤ a)
    (h : p ∣ a ^ n - 1) : ∃ d, 0 < d ∧ d ∣ n ∧ d ∣ p - 1 ∧ p ∣ a ^ d - 1 := by
  have := Fact.mk hp
  have cast_eq_one {m : ℕ} : ((a : ZMod p) ^ m = 1) ↔ p ∣ a ^ m - 1 := by
    rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ ha), Nat.ModEq.comm,
      ← ZMod.natCast_eq_natCast_iff]
    push_cast
    rfl
  have h1 := cast_eq_one.2 h
  have hdn : orderOf (a : ZMod p) ∣ n := orderOf_dvd_of_pow_eq_one h1
  refine ⟨_, Nat.pos_of_dvd_of_pos hdn hn, hdn, ZMod.orderOf_dvd_card_sub_one ?_,
    cast_eq_one.1 (pow_orderOf_eq_one _)⟩
  rintro h0
  rw [h0, zero_pow hn.ne'] at h1
  exact zero_ne_one h1

private lemma bound_on_largest_prime_factor_of_power_minus_one {a n Y : ℕ} (ha : 2 ≤ a) (hn : 0 < n) (hY : 1 ≤ Y)
    (h : ∀ p : ℕ, p.Prime → p ∣ a ^ n - 1 → p ≤ Y) :
    radical_diophantine_approximation_height_bounds (a ^ n - 1) ≤ (a * Y) ^ (Y.sqrt * n.divisors.card) := by
  classical
  set s := Y.sqrt
  set τ := n.divisors.card
  have house_pow_le_pow_house {d : ℕ} (hd : 0 < d) : 0 < a ^ d - 1 := by
    have := Nat.pow_le_pow_left ha d
    have := Nat.one_lt_two_pow hd.ne'
    omega
  set small := fun p => ∃ d ∈ n.divisors, d ≤ s ∧ p ∣ a ^ d - 1
  have h_j_bound_5 : ∏ p ∈ (a ^ n - 1).primeFactors with small p, p ≤ a ^ (s * τ) := by
    have H_product_rule : ∏ p ∈ (a ^ n - 1).primeFactors with small p, p ∣
        ∏ d ∈ n.divisors with d ≤ s, (a ^ d - 1) := by
      refine Finset.prod_primes_dvd _ (fun p hp => ?_) fun p hp => ?_
      · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).prime
      · obtain ⟨d, hd, hds, hpd⟩ := (Finset.mem_filter.1 hp).2
        exact hpd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hd, hds⟩))
    refine (Nat.le_of_dvd (Finset.prod_pos fun d hd => house_pow_le_pow_house ?_) H_product_rule).trans ?_
    · exact Nat.pos_of_mem_divisors (Finset.mem_filter.1 hd).1
    calc ∏ d ∈ n.divisors with d ≤ s, (a ^ d - 1)
        ≤ (a ^ s) ^ #{d ∈ n.divisors | d ≤ s} := Finset.prod_le_pow_card _ _ _ fun d hd =>
          (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by omega) (Finset.mem_filter.1 hd).2)
      _ ≤ (a ^ s) ^ τ := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega))
          (Finset.card_filter_le _ _)
      _ = a ^ (s * τ) := (pow_mul _ _ _).symm
  have h_vanishing_graded : ∏ p ∈ (a ^ n - 1).primeFactors with ¬ small p, p ≤ Y ^ (s * τ) := by
    set cubic_growth_dominance := {p ∈ (a ^ n - 1).primeFactors | ¬ small p}
    have hsub : cubic_growth_dominance.image (fun p : ℕ => p - 1) ⊆
        (n.divisors.filter (s < ·)).biUnion fun d => {k ∈ Ioc 0 Y | d ∣ k} := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk
      obtain ⟨hpf, hps⟩ := Finset.mem_filter.1 hp
      have hpp := Nat.prime_of_mem_primeFactors hpf
      have hpd := Nat.dvd_of_mem_primeFactors hpf
      obtain ⟨d, moller_character_formula, hdn, factorial_smul_divided_power, h_deriv_degree_2⟩ := exists_order_divisor_of_prime_power_div hpp hn (by omega) hpd
      have log_height_division_bound : d ∈ n.divisors := Nat.mem_divisors.2 ⟨hdn, hn.ne'⟩
      have theorem_aux : s < d := lt_of_not_ge fun hds => hps ⟨d, log_height_division_bound, hds, h_deriv_degree_2⟩
      have := hpp.two_le
      have := h p hpp hpd
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨d, ⟨log_height_division_bound, theorem_aux⟩, ⟨by omega, by omega⟩, factorial_smul_divided_power⟩
    have hinj : Set.InjOn (fun p : ℕ => p - 1) cubic_growth_dominance := fun p hp q hq hpq => by
      have := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).two_le
      have := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1).two_le
      simp only at hpq
      omega
    have hcard : #cubic_growth_dominance ≤ s * τ := by
      rw [← Finset.card_image_of_injOn hinj]
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      refine (Finset.sum_le_card_nsmul _ _ s fun d hd => ?_).trans ?_
      · rw [Nat.Ioc_filter_dvd_card_eq_div]
        have hlt : Y / (s + 1) < s + 1 :=
          (Nat.div_lt_iff_lt_mul (Nat.succ_pos s)).2 (Nat.lt_succ_sqrt Y)
        have log_height_division_bound : Y / d ≤ Y / (s + 1) :=
          Nat.div_le_div_left (Finset.mem_filter.1 hd).2 (Nat.succ_pos s)
        omega
      · rw [smul_eq_mul, mul_comm]
        exact Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)
    calc ∏ p ∈ cubic_growth_dominance, p ≤ Y ^ #cubic_growth_dominance := Finset.prod_le_pow_card _ _ _ fun p hp =>
          h p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1)
            (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.1 hp).1)
      _ ≤ Y ^ (s * τ) := Nat.pow_le_pow_right hY hcard
  calc radical_diophantine_approximation_height_bounds (a ^ n - 1) = (∏ p ∈ (a ^ n - 1).primeFactors with small p, p) *
        ∏ p ∈ (a ^ n - 1).primeFactors with ¬ small p, p :=
        (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    _ ≤ a ^ (s * τ) * Y ^ (s * τ) := Nat.mul_le_mul h_j_bound_5 h_vanishing_graded
    _ = (a * Y) ^ (s * τ) := (mul_pow _ _ _).symm

private lemma prime_divisor_of_pow_minus_one (hτ : divisor_count_polynomial_bound_valuation_height_bounds_5_2) (delta_bound_hypothesis : lower_bound_largest_prime_factor_exponential)
    {a : ℕ} (ha : 2 ≤ a) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ (n : ℝ) ^ (2 - δ) ≤ p := by
  set h := δ / 8 with hh
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := by positivity
  obtain ⟨C, hC⟩ := hτ h height_bound_with_discriminant_height_and_lattice_definitions
  have valuation_compat_3 : 0 ≤ C := zero_le_one.trans (by simpa using hC 1 le_rfl)
  obtain ⟨c, hc, derivation_valuation_transfer_from_hypotheses⟩ := delta_bound_hypothesis a ha (-1) (by norm_num) (1 / 2) (by norm_num)
  have ha0 : (0 : ℝ) < a := by positivity
  have log_a_pos : 0 < Real.log a := Real.log_pos (by exact_mod_cast ha)
  set K := C * (a : ℝ) ^ h / h
  have hlim : Filter.Tendsto (fun n : ℕ => K * (n : ℝ) ^ (-h) - Real.log c * (n : ℝ)⁻¹)
      Filter.atTop (nhds 0) := by
    have h1 := (tendsto_rpow_neg_atTop height_bound_with_discriminant_height_and_lattice_definitions).comp tendsto_natCast_atTop_atTop
    have h2 := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using (h1.const_mul K).sub (h2.const_mul (Real.log c))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1
    (hlim.eventually (gt_mem_nhds (half_pos log_a_pos)))
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by linarith
  by_contra ht_result
  push Not at ht_result
  set Y := ⌊(n : ℝ) ^ (2 - δ)⌋₊
  have h_card_sum_bound : (Y : ℝ) ≤ (n : ℝ) ^ (2 - δ) := Nat.floor_le (by positivity)
  have h_r_bound_le_qy : 1 ≤ Y := Nat.le_floor (by simpa using Real.one_le_rpow hnR (by linarith))
  have h_vanishes_2 := bound_on_largest_prime_factor_of_power_minus_one ha hn1 h_r_bound_le_qy fun p hp hpd => Nat.le_floor (ht_result p hp hpd).le
  have house_pow_le_pow_house : 1 ≤ a ^ n := Nat.one_le_pow _ _ (by omega)
  have ideal_restriction_norm_bound : c * (a : ℝ) ^ ((n : ℝ) * (1 - 1 / 2)) ≤ radical_diophantine_approximation_height_bounds (a ^ n - 1) := by
    have hcast : (a : ℤ) ^ n + -1 = ((a ^ n - 1 : ℕ) : ℤ) := by push_cast [house_pow_le_pow_house]; ring
    have kernel_nonzero : (a : ℤ) ^ n + -1 ≠ 0 := by
      have : (a : ℤ) ≤ (a : ℤ) ^ n := le_self_pow₀ (by omega) (by omega)
      omega
    simpa [def_abs_int_to_nat, hcast] using derivation_valuation_transfer_from_hypotheses n kernel_nonzero
  set s : ℕ := Y.sqrt
  set τ : ℕ := n.divisors.card
  have h_scaled_bound_13 : (1 : ℝ) ≤ a * Y := by
    have : (1 : ℝ) ≤ Y := by exact_mod_cast h_r_bound_le_qy
    have : (2 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith
  have nonvanishing_log_representation : Real.log c + n / 2 * Real.log a ≤ s * τ * Real.log (a * Y) := by
    calc Real.log c + n / 2 * Real.log a = Real.log (c * (a : ℝ) ^ ((n : ℝ) * (1 - 1 / 2))) := by
          rw [Real.log_mul hc.ne' (by positivity), Real.log_rpow ha0]; ring
      _ ≤ Real.log (((a * Y) ^ (s * τ) : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (ideal_restriction_norm_bound.trans (by exact_mod_cast h_vanishes_2))
      _ = s * τ * Real.log (a * Y) := by push_cast; rw [Real.log_pow]; push_cast; ring
  have hs : (s : ℝ) ≤ (n : ℝ) ^ (1 - 4 * h) := by
    calc (s : ℝ) ≤ √(Y : ℝ) := Real.nat_sqrt_le_real_sqrt
      _ ≤ √((n : ℝ) ^ (2 - δ)) := Real.sqrt_le_sqrt h_card_sum_bound
      _ = (n : ℝ) ^ (1 - 4 * h) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul quadratic_form_real_part_nonnegativity.le, hh]; congr 1; ring
  have h_log_y_eq : Real.log (a * Y) ≤ (a : ℝ) ^ h * (n : ℝ) ^ (2 * h) / h := by
    have h_bound_plus_kappa : (Y : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
      h_card_sum_bound.trans (Real.rpow_le_rpow_of_exponent_le hnR (by linarith))
    calc Real.log (a * Y) ≤ (a * Y : ℝ) ^ h / h := Real.log_le_rpow_div (by positivity) height_bound_with_discriminant_height_and_lattice_definitions
      _ ≤ (a * (n : ℝ) ^ (2 : ℝ)) ^ h / h := by gcongr
      _ = (a : ℝ) ^ h * (n : ℝ) ^ (2 * h) / h := by
          rw [Real.mul_rpow ha0.le (by positivity), ← Real.rpow_mul quadratic_form_real_part_nonnegativity.le]
  have bound_monotone_exponent : s * τ * Real.log (a * Y) ≤ K * (n : ℝ) ^ (1 - h) := by
    calc (s : ℝ) * τ * Real.log (a * Y)
        ≤ (n : ℝ) ^ (1 - 4 * h) * (C * (n : ℝ) ^ h) * ((a : ℝ) ^ h * (n : ℝ) ^ (2 * h) / h) :=
          mul_le_mul (mul_le_mul hs (hC n hn1) (by positivity) (by positivity)) h_log_y_eq
            (Real.log_nonneg h_scaled_bound_13) (mul_nonneg (by positivity) (mul_nonneg valuation_compat_3 (by positivity)))
      _ = K * (n : ℝ) ^ (1 - h) := by
          rw [show 1 - h = 1 - 4 * h + h + 2 * h by ring, Real.rpow_add quadratic_form_real_part_nonnegativity, Real.rpow_add quadratic_form_real_part_nonnegativity]
          simp only [K]
          field_simp
  have hmul : (K * (n : ℝ) ^ (-h) - Real.log c * (n : ℝ)⁻¹) * n =
      K * (n : ℝ) ^ (1 - h) - Real.log c := by
    rw [show 1 - h = -h + 1 by ring, Real.rpow_add_one quadratic_form_real_part_nonnegativity.ne', sub_mul, mul_assoc, mul_assoc,
      inv_mul_cancel₀ quadratic_form_real_part_nonnegativity.ne', mul_one]
  have key := mul_lt_mul_of_pos_right (hn₀ n (le_of_max_le_left hn)) quadratic_form_real_part_nonnegativity
  rw [hmul] at key
  linarith

theorem cond_two_hypotheses_implies_prop : divisor_count_and_zsygmondt_implication := by
  intro hτ delta_bound_hypothesis a ha δ hδ
  obtain ⟨n₀, hn₀⟩ :=
    prime_divisor_of_pow_minus_one hτ delta_bound_hypothesis ha (lt_min hδ one_pos) (min_le_right δ 1)
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  obtain ⟨p, hp, hpd, hle⟩ := hn₀ n (le_of_max_le_left hn)
  refine ⟨p, hp, hpd, le_trans ?_ hle⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast le_of_max_le_right hn)
    (by linarith [min_le_left δ 1])

end valuation_height_bounds_4
