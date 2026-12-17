module
public import Proofs.fibonacci_ratio_bounds

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4 bounded_height_framework.squarefree_gap_density Finset

namespace counting_bound_from_chain

private lemma squarefree_kernel_divides_m_golden_ratio_fibonacci_bounds_3 (m : ℕ) : squarefree_kernel m ∣ m :=
  prod_primes_dvd m (fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).prime)
    fun _ hp => Nat.dvd_of_mem_primeFactors (mem_filter.1 hp).1

private lemma golden_ratio_gt_one : (1 : ℝ) < (1 + Real.sqrt 5) / 2 := by
  have : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma fib_product_bound (h_eventually_le_log : golden_ratio_fibonacci_bounds) (n : ℕ) :
    ((∏ l ∈ n.primeFactors, Nat.fib (n / l) : ℕ) : ℝ) ≤
      ((1 + Real.sqrt 5) / 2) ^ ((n : ℝ) * ∑ l ∈ n.primeFactors, (1 / l : ℝ)) := by
  have hφ := golden_ratio_gt_one
  set φ := (1 + Real.sqrt 5) / 2
  have reduce_polynomial_identity_to_S : ∀ l ∈ n.primeFactors, (Nat.fib (n / l) : ℝ) ≤ φ ^ (n / l) := fun l hl => by
    have h_last_bound : 0 < l := Nat.pos_of_mem_primeFactors hl
    have hle : l ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (by rintro rfl; simp at hl))
      (Nat.dvd_of_mem_primeFactors hl)
    exact (h_eventually_le_log (n / l) (Nat.div_pos hle h_last_bound)).2
  calc ((∏ l ∈ n.primeFactors, Nat.fib (n / l) : ℕ) : ℝ)
      = ∏ l ∈ n.primeFactors, (Nat.fib (n / l) : ℝ) := by push_cast; rfl
    _ ≤ ∏ l ∈ n.primeFactors, φ ^ (n / l) :=
        prod_le_prod₀ (fun _ _ => by positivity) reduce_polynomial_identity_to_S
    _ = φ ^ (∑ l ∈ n.primeFactors, n / l) := prod_pow_eq_pow_sum _ _ _
    _ = φ ^ ((∑ l ∈ n.primeFactors, n / l : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ φ ^ ((n : ℝ) * ∑ l ∈ n.primeFactors, (1 / l : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le hφ.le
        rw [Nat.cast_sum, mul_sum]
        refine sum_le_sum fun l _ => ?_
        rw [mul_one_div]
        exact Nat.cast_div_le

private lemma fib_log_inequality (h_flatness : radical_lower_bound_product) (h_eventually_le_log : golden_ratio_fibonacci_bounds)
    {C : ℝ} (spectrum_map_comp : 1 ≤ C) {n : ℕ} (hn : 1 ≤ n) (hno : ∀ p : ℕ, ¬ prime_exact_fib_divisor p n)
    (house_pow_le_pow_house : ((Nat.fib n / squarefree_kernel (Nat.fib n) : ℕ) : ℝ) ≤ C * (Nat.fib n : ℝ) ^ (1 / 16 : ℝ)) :
    15 / 16 * ((n : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) - Real.log 3) ≤
      (n : ℝ) * (∑ l ∈ n.primeFactors, (1 / l : ℝ)) * Real.log ((1 + Real.sqrt 5) / 2) +
        Real.log C := by
  have hφ := golden_ratio_gt_one
  set φ := (1 + Real.sqrt 5) / 2
  set S := ∑ l ∈ n.primeFactors, (1 / l : ℝ)
  set F := (Nat.fib n : ℝ)
  have spectrum_map_composition_2 : 1 ≤ F := by
    have h : 1 ≤ Nat.fib n := Nat.fib_pos.2 hn
    show (1 : ℝ) ≤ (Nat.fib n : ℝ)
    exact_mod_cast h
  have hF0 : 0 < F := by linarith
  have valuation_compat_3 : 0 < C := by linarith
  have hsplit : F = (squarefree_kernel (Nat.fib n) : ℝ) *
      ((Nat.fib n / squarefree_kernel (Nat.fib n) : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (squarefree_kernel_divides_m_golden_ratio_fibonacci_bounds_3 _)]
  have h_e_eq_zero : (squarefree_kernel (Nat.fib n) : ℝ) ≤
      ((∏ l ∈ n.primeFactors, Nat.fib (n / l) : ℕ) : ℝ) := by
    exact_mod_cast h_flatness n hn hno
  have hE : (squarefree_kernel (Nat.fib n) : ℝ) ≤ φ ^ ((n : ℝ) * S) :=
    h_e_eq_zero.trans (fib_product_bound h_eventually_le_log n)
  have bound_monotone_exponent : F ≤ φ ^ ((n : ℝ) * S) * (C * F ^ (1 / 16 : ℝ)) := by
    rw [hsplit] at house_pow_le_pow_house ⊢
    exact mul_le_mul hE house_pow_le_pow_house (Nat.cast_nonneg _) (by positivity)
  have log_f_upper_bound : Real.log F ≤ (n : ℝ) * S * Real.log φ + Real.log C +
      1 / 16 * Real.log F := by
    have h := Real.log_le_log hF0 bound_monotone_exponent
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul valuation_compat_3.ne' (by positivity),
      Real.log_rpow (by linarith) _, Real.log_rpow hF0 _] at h
    linarith
  have log_phi_bound : (n : ℝ) * Real.log φ ≤ Real.log 3 + Real.log F := by
    have h := Real.log_le_log (by positivity) (h_eventually_le_log n hn).1
    rw [Real.log_pow, Real.log_mul (by norm_num) hF0.ne'] at h
    exact h
  linarith

private lemma golden_ratio_ge_three_halves : (3 / 2 : ℝ) ≤ (1 + Real.sqrt 5) / 2 := by
  have : (2 : ℝ) ≤ Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

private lemma log_golden_ratio_ge_one_third : (1 / 3 : ℝ) ≤ Real.log ((1 + Real.sqrt 5) / 2) := by
  have hφ := golden_ratio_ge_three_halves
  have h := Real.one_sub_inv_le_log_of_pos (x := (1 + Real.sqrt 5) / 2) (by linarith)
  have hinv : ((1 + Real.sqrt 5) / 2)⁻¹ ≤ 2 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  linarith

private lemma log_bound_monotone_in_level (C : ℕ) {n : ℕ} (hn : 48 * C + 101 ≤ n) :
    16 * (Real.log (max (C : ℝ) 1) + Real.log 3) ≤
      (n : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) := by
  have hL := log_golden_ratio_ge_one_third
  have valuation_compat_3 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have h_log_bound_45 : Real.log (max (C : ℝ) 1) ≤ C := by
    have := Real.log_le_sub_one_of_pos (x := max (C : ℝ) 1) (by positivity)
    have : max (C : ℝ) 1 ≤ C + 1 := max_le (by linarith) (by linarith)
    linarith
  have h_constants_bound : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (x := (3 : ℝ)) (by norm_num)
    linarith
  have hn' : 48 * (C : ℝ) + 101 ≤ n := by exact_mod_cast hn
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end counting_bound_from_chain

open counting_bound_from_chain in
theorem main_theorem_restatement_2 : counting_bound_from_chain := by
  intro C₀ hC₀ h_flatness h_factorization_7 h_eventually_le_log N hN
  set C := max (C₀ : ℝ) 1
  have spectrum_map_comp : 1 ≤ C := le_max_right _ _
  have hφ := golden_ratio_gt_one
  set φ := (1 + Real.sqrt 5) / 2
  have hL : 0 < Real.log φ := Real.log_pos hφ
  set M := 48 * C₀ + 101
  set good := {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ prime_exact_fib_divisor p n}
  set option_condition := {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (7 / 8 : ℝ) ≤ ∑ l ∈ n.primeFactors, (1 / l : ℝ)}
  set small := Set.Icc 1 M
  have h_vanishing_graded : ∀ n : ℕ, M < n → (∀ p : ℕ, ¬ prime_exact_fib_divisor p n) →
      (7 / 8 : ℝ) ≤ ∑ l ∈ n.primeFactors, (1 / l : ℝ) := fun n hm_root hno => by
    have hn : 1 ≤ n := by omega
    have hb := fib_log_inequality h_flatness h_eventually_le_log spectrum_map_comp hn hno
      ((hC₀ n hn).trans (by gcongr; exact le_max_left _ _))
    have scaled_bound_lower : 16 * (Real.log C + Real.log 3) ≤ n * Real.log φ := log_bound_monotone_in_level C₀ hm_root.le
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by exact_mod_cast hn
    by_contra hS
    push Not at hS
    have : (n : ℝ) * (∑ l ∈ n.primeFactors, (1 / l : ℝ)) * Real.log φ <
        n * (7 / 8) * Real.log φ := by gcongr
    nlinarith
  have hcover : Set.Icc 1 N ⊆ good ∪ option_condition ∪ small := fun n hn => by
    obtain ⟨hn1, hnN⟩ := hn
    by_cases hm_root : n ≤ M
    · exact Or.inr ⟨hn1, hm_root⟩
    by_cases hg : ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ prime_exact_fib_divisor p n
    · exact Or.inl (Or.inl ⟨hn1, hnN, hg⟩)
    refine Or.inl (Or.inr ⟨hn1, hnN, h_vanishing_graded n (by omega) fun p hp => ?_⟩)
    have h5 : 5 ≤ M := by omega
    by_cases hp2 : p = 2
    · subst hp2
      exact hp.2.2.2 3 (by norm_num) (by omega) (by decide)
    by_cases p_ge_five : p = 5
    · subst p_ge_five
      exact hp.2.2.2 5 (by norm_num) (by omega) (by decide)
    exact hg ⟨p, hp2, p_ge_five, hp⟩
  have hfin : (good ∪ option_condition ∪ small).Finite :=
    (((Set.finite_Iic N).subset fun n hn => hn.2.1).union
      ((Set.finite_Iic N).subset fun n hn => hn.2.1)).union (Set.finite_Icc 1 M)
  have h_card_icc : ∀ K : ℕ, (Set.Icc 1 K).ncard = K := fun K => by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
  have expr_b_monotonicity : (N : ℝ) ≤ good.ncard + option_condition.ncard + M := by
    have h1 := Set.ncard_le_ncard hcover hfin
    have h2 := Set.ncard_union_le (good ∪ option_condition) small
    have h3 := Set.ncard_union_le good option_condition
    rw [h_card_icc] at h1
    rw [h_card_icc] at h2
    have h : N ≤ good.ncard + option_condition.ncard + M := by omega
    exact_mod_cast h
  have ht_result : (option_condition.ncard : ℝ) ≤ 16 / 21 * N := h_factorization_7 N
  have hNM : (27 * M : ℝ) ≤ N := by
    have : 27 * M ≤ N := hN
    exact_mod_cast this
  linarith

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
