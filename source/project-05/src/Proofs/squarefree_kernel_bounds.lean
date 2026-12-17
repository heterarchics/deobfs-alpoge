module
public import Proofs.fibonacci_ratio_bounds
public import Proofs.radical_submultiplicative

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4 bounded_height_framework.squarefree_gap_density

namespace radical_quotient_bounds

theorem largest_divisor_property {m : ℕ} (hm : m ≠ 0) :
    def_kth_power_free 2 (m / squarefree_kernel m) ∧ squarefree_kernel m * (m / squarefree_kernel m) = m := by
  classical
  set Q := ∏ p ∈ m.primeFactors with ¬ m.factorization p = 1, p ^ m.factorization p
  have h_m_ne_zero_2 : squarefree_kernel m * Q = m := by
    calc squarefree_kernel m * Q
        = (∏ p ∈ m.primeFactors with m.factorization p = 1, p ^ m.factorization p) * Q := by
          congr 1
          exact Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.1 hp).2, pow_one]
      _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
          Finset.prod_filter_mul_prod_filter_not _ _ _
      _ = m := (Nat.prod_primeFactors_pow_factorization hm).symm
  have he : 0 < squarefree_kernel m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (h_m_ne_zero_2 ▸ hm))
  have log_height_division_bound : m / squarefree_kernel m = Q := Nat.div_eq_of_eq_mul_right he h_m_ne_zero_2.symm
  rw [log_height_division_bound]
  refine ⟨⟨Finset.prod_pos fun p hp ↦
    pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hp).1) _, fun l hl h_l_bound ↦ ?_⟩, h_m_ne_zero_2⟩
  obtain ⟨p, hp, ring_equiv_mul_div_identity⟩ := (Nat.prime_iff.1 hl).dvd_finsetProd_iff _ |>.1 h_l_bound
  have hp' := Finset.mem_filter.1 hp
  have hpp := Nat.prime_of_mem_primeFactors hp'.1
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hl hpp).1 (hl.dvd_of_dvd_pow ring_equiv_mul_div_identity)
  have hpos := hpp.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hp'.1)
  exact (pow_dvd_pow l (by omega)).trans (Finset.dvd_prod_of_mem _ hp)

theorem square_times_odd_part_bound (term_zudnvw : perfect_power_bound) {m : ℕ} (hm : m ≠ 0) :
    radical_diophantine_approximation_height_bounds m ^ 2 * (m / squarefree_kernel m) ≤ m ^ 2 := by
  obtain ⟨hQ, h_m_ne_zero_2⟩ := largest_divisor_property hm
  set Q := m / squarefree_kernel m
  have he : 0 < squarefree_kernel m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (h_m_ne_zero_2 ▸ hm))
  have delta_bound_hypothesis : radical_diophantine_approximation_height_bounds m ≤ squarefree_kernel m * radical_diophantine_approximation_height_bounds Q :=
    calc radical_diophantine_approximation_height_bounds m = radical_diophantine_approximation_height_bounds (squarefree_kernel m * Q) := by rw [h_m_ne_zero_2]
      _ ≤ radical_diophantine_approximation_height_bounds (squarefree_kernel m) * radical_diophantine_approximation_height_bounds Q := radical_submultiplicative_properties_bundle.1 _ _
      _ ≤ squarefree_kernel m * radical_diophantine_approximation_height_bounds Q := Nat.mul_le_mul_right _ (radical_submultiplicative_properties_bundle.2.2.1 _ he)
  calc radical_diophantine_approximation_height_bounds m ^ 2 * Q ≤ (squarefree_kernel m * radical_diophantine_approximation_height_bounds Q) ^ 2 * Q := by gcongr
    _ = squarefree_kernel m ^ 2 * (radical_diophantine_approximation_height_bounds Q ^ 2 * Q) := by ring
    _ ≤ squarefree_kernel m ^ 2 * (Q * Q) := by gcongr; exact term_zudnvw 2     Q hQ
    _ = (squarefree_kernel m * Q) ^ 2 := by ring
    _ = m ^ 2 := by rw [h_m_ne_zero_2]

theorem linear_bound_30_pow_64th (k : ℕ) :
    4 * (k : ℝ) * (30 : ℝ) ^ (1 + 1 / 64 : ℝ) ≤ 3600 * k := by
  have h : (30 : ℝ) ^ (1 + 1 / 64 : ℝ) ≤ 30 ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2 : (30 : ℝ) ^ (2 : ℝ) = 900 := by norm_num
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  nlinarith

end radical_quotient_bounds

open radical_quotient_bounds in
theorem conditional_implication_chain_result : radical_quotient_bounds := by
  intro term_zudnvw k hK n hn
  set δ : ℝ := 1 / 64 with hδ
  set A : ℝ := 4 * (k : ℝ) * 30 ^ (1 + δ)
  have h_poly_coeff_nonneg : 0 ≤ A := by positivity
  have hA : A ≤ 3600 * k := linear_bound_30_pow_64th k
  set m := Nat.fib n
  have hm0 : 0 < m := Nat.fib_pos.2 (by omega)
  obtain ⟨hQ, -⟩ := largest_divisor_property hm0.ne'
  set P := m / squarefree_kernel m
  have hR : radical_diophantine_approximation_height_bounds m ^ 2 * P ≤ m ^ 2 := square_times_odd_part_bound term_zudnvw hm0.ne'
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hP : (1 : ℝ) ≤ P := by exact_mod_cast hQ.1
  have hR' : ((radical_diophantine_approximation_height_bounds m : ℕ) : ℝ) ^ 2 * P ≤ (m : ℝ) ^ 2 := by exact_mod_cast hR
  set r : ℝ := ((radical_diophantine_approximation_height_bounds m : ℕ) : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hb : (m : ℝ) ^ 2 ≤ A * ((m : ℝ) * r) ^ (1 + δ) := by
    have := hK n hn
    rw [mul_assoc 30, Real.mul_rpow (by norm_num) (by positivity)] at this
    simpa only [A, mul_assoc] using this
  have hsq : (m : ℝ) ^ 4 ≤ A ^ 2 * (((m : ℝ) * r) ^ 2) ^ (1 + δ) := by
    rw [← Real.rpow_pow_comm (by positivity), ← mul_pow,
      show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) hb 2
  have exp_nilpotent_intertiner : ((m : ℝ) ^ 4) ^ (1 + δ) = (m : ℝ) ^ (1 / 16 : ℝ) * (m : ℝ) ^ 4 := by
    rw [← Real.rpow_natCast (m : ℝ) 4, ← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity)]
    congr 1
    push_cast
    rw [hδ]
    ring
  have key : (P : ℝ) ^ (1 + δ) * (m : ℝ) ^ 4 ≤ A ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) * (m : ℝ) ^ 4 :=
    calc (P : ℝ) ^ (1 + δ) * (m : ℝ) ^ 4
        ≤ (P : ℝ) ^ (1 + δ) * (A ^ 2 * (((m : ℝ) * r) ^ 2) ^ (1 + δ)) := by gcongr
      _ = A ^ 2 * (((m : ℝ) * r) ^ 2 * P) ^ (1 + δ) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
          ring
      _ ≤ A ^ 2 * ((m : ℝ) ^ 4) ^ (1 + δ) := by
          gcongr
          calc ((m : ℝ) * r) ^ 2 * P = (m : ℝ) ^ 2 * (r ^ 2 * P) := by ring
            _ ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ 2 := by gcongr
            _ = (m : ℝ) ^ 4 := by ring
      _ = A ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) * (m : ℝ) ^ 4 := by rw [exp_nilpotent_intertiner]; ring
  have h_bound_41 := le_of_mul_le_mul_right key (by positivity)
  calc ((m / squarefree_kernel m : ℕ) : ℝ) = (P : ℝ) := rfl
    _ ≤ (P : ℝ) ^ (1 + δ) := Real.self_le_rpow_of_one_le hP (by norm_num)
    _ ≤ A ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) := h_bound_41
    _ ≤ (3600 * (k : ℝ)) ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) := by gcongr
    _ = ((k_squared_scaled k : ℕ) : ℝ) * (Nat.fib n : ℝ) ^ (1 / 16 : ℝ) := by
          simp only [k_squared_scaled, m]
          push_cast
          ring

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
