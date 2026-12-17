module

public import Proofs.radical_abc_bound

public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

private theorem largest_divisor_property {m : ℕ} (hm : m ≠ 0) :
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

private theorem square_times_odd_part_bound (h_closed_bound : radical_submultiplicative_properties) (term_zudnvw : perfect_power_bound)
    {m : ℕ} (hm : m ≠ 0) : radical_diophantine_approximation_height_bounds m ^ 2 * (m / squarefree_kernel m) ≤ m ^ 2 := by
  obtain ⟨hQ, h_m_ne_zero_2⟩ := largest_divisor_property hm
  set Q := m / squarefree_kernel m
  have he : 0 < squarefree_kernel m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (h_m_ne_zero_2 ▸ hm))
  have delta_bound_hypothesis : radical_diophantine_approximation_height_bounds m ≤ squarefree_kernel m * radical_diophantine_approximation_height_bounds Q :=
    calc radical_diophantine_approximation_height_bounds m = radical_diophantine_approximation_height_bounds (squarefree_kernel m * Q) := by rw [h_m_ne_zero_2]
      _ ≤ radical_diophantine_approximation_height_bounds (squarefree_kernel m) * radical_diophantine_approximation_height_bounds Q := h_closed_bound.1 _ _
      _ ≤ squarefree_kernel m * radical_diophantine_approximation_height_bounds Q := Nat.mul_le_mul_right _ (h_closed_bound.2.2.1 _ he)
  calc radical_diophantine_approximation_height_bounds m ^ 2 * Q ≤ (squarefree_kernel m * radical_diophantine_approximation_height_bounds Q) ^ 2 * Q := by gcongr
    _ = squarefree_kernel m ^ 2 * (radical_diophantine_approximation_height_bounds Q ^ 2 * Q) := by ring
    _ ≤ squarefree_kernel m ^ 2 * (Q * Q) := by gcongr; exact term_zudnvw 2     Q hQ
    _ = (squarefree_kernel m * Q) ^ 2 := by ring
    _ = m ^ 2 := by rw [h_m_ne_zero_2]

theorem unit_bound_epsilon_implies_digit_sum_bound : prop_unit_bound_epsilon_implies_conclusion_d := by
  intro h_closed_bound term_zudnvw ε K hε hK habc a n ha hn
  set m := a ^ n - 1
  have house_pow_le_pow_house : 2 ≤ a ^ n := ha.trans (Nat.le_self_pow (by omega) a)
  have hm0 : 0 < m := by omega
  obtain ⟨hQ, -⟩ := largest_divisor_property hm0.ne'
  set P := m / squarefree_kernel m
  have hR : radical_diophantine_approximation_height_bounds (m * a ^ n) ^ 2 * P ≤ a ^ (2 * n + 2) := by
    have hra : radical_diophantine_approximation_height_bounds (m * a ^ n) ≤ radical_diophantine_approximation_height_bounds m * a := (h_closed_bound.1 _ _).trans <|
      Nat.mul_le_mul_left _ ((h_closed_bound.2.1 a n (by omega)).le.trans (h_closed_bound.2.2.1 a (by omega)))
    calc radical_diophantine_approximation_height_bounds (m * a ^ n) ^ 2 * P ≤ (radical_diophantine_approximation_height_bounds m * a) ^ 2 * P := by gcongr
      _ = radical_diophantine_approximation_height_bounds m ^ 2 * P * a ^ 2 := by ring
      _ ≤ m ^ 2 * a ^ 2 := by gcongr; exact square_times_odd_part_bound                   h_closed_bound term_zudnvw hm0.ne'
      _ ≤ (a ^ n) ^ 2 * a ^ 2 := by gcongr; omega
      _ = a ^ (2 * n + 2) := by ring
  have h_abc_apply := habc 1 m (a ^ n) one_pos hm0 (Nat.coprime_one_left m) (by omega)
  rw [one_mul] at h_abc_apply
  push_cast at h_abc_apply
  have hA : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have h_poly_coeff_nonneg : (0 : ℝ) < a := by linarith
  have hP : (1 : ℝ) ≤ P := by exact_mod_cast hQ.1
  have hR' : ((radical_diophantine_approximation_height_bounds (m * a ^ n) : ℕ) : ℝ) ^ 2 * P ≤ (a : ℝ) ^ (2 * n + 2) := by exact_mod_cast hR
  rcases le_or_gt ε 1 with epsilon_minus_one_mem | epsilon_minus_one_mem
  · have hsq : (a : ℝ) ^ (2 * n) ≤ K ^ 2 * (((radical_diophantine_approximation_height_bounds (m * a ^ n) : ℕ) : ℝ) ^ 2) ^ (1 + ε) := by
      rw [← Real.rpow_pow_comm (Nat.cast_nonneg _), pow_mul', ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h_abc_apply 2
    have exp_nilpotent_intertiner : ((a : ℝ) ^ (2 * n + 2)) ^ (1 + ε) =
        (a : ℝ) ^ (2 * (1 + ε)) * (a : ℝ) ^ (2 * ε * n) * (a : ℝ) ^ (2 * n) := by
      rw [← Real.rpow_natCast (a : ℝ) (2 * n + 2), ← Real.rpow_natCast (a : ℝ) (2 * n),
        ← Real.rpow_mul h_poly_coeff_nonneg.le, ← Real.rpow_add h_poly_coeff_nonneg, ← Real.rpow_add h_poly_coeff_nonneg]
      congr 1
      push_cast
      ring
    have key : (P : ℝ) ^ (1 + ε) * (a : ℝ) ^ (2 * n) ≤
        K ^ 2 * (a : ℝ) ^ (2 * (1 + ε)) * (a : ℝ) ^ (2 * ε * n) * (a : ℝ) ^ (2 * n) :=
      calc (P : ℝ) ^ (1 + ε) * (a : ℝ) ^ (2 * n)
          ≤ (P : ℝ) ^ (1 + ε) * (K ^ 2 * (((radical_diophantine_approximation_height_bounds (m * a ^ n) : ℕ) : ℝ) ^ 2) ^ (1 + ε)) := by
            gcongr
        _ = K ^ 2 * (((radical_diophantine_approximation_height_bounds (m * a ^ n) : ℕ) : ℝ) ^ 2 * P) ^ (1 + ε) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
            ring
        _ ≤ K ^ 2 * ((a : ℝ) ^ (2 * n + 2)) ^ (1 + ε) := by gcongr
        _ = _ := by rw [exp_nilpotent_intertiner]; ring
    have h_bound_41 := le_of_mul_le_mul_right key (by positivity)
    have h4 : (a : ℝ) ^ (2 * (1 + ε)) ≤ (a : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    calc (P : ℝ) ≤ (P : ℝ) ^ (1 + ε) := Real.self_le_rpow_of_one_le hP (by linarith)
      _ ≤ K ^ 2 * (a : ℝ) ^ (2 * (1 + ε)) * (a : ℝ) ^ (2 * ε * n) := h_bound_41
      _ ≤ K ^ 2 * (a : ℝ) ^ 4 * (a : ℝ) ^ (2 * ε * n) := by gcongr
      _ = (K * (a : ℝ) ^ 2) ^ 2 * (a : ℝ) ^ (2 * ε * n) := by ring
  · have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (P : ℝ) ≤ (a : ℝ) ^ n := by exact_mod_cast (Nat.div_le_self _ _).trans (by omega)
      _ = (a : ℝ) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (a : ℝ) ^ (2 * ε * n) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
      _ ≤ (K * (a : ℝ) ^ 2) ^ 2 * (a : ℝ) ^ (2 * ε * n) := by
          refine le_mul_of_one_le_left (by positivity) (one_le_pow₀ ?_)
          exact one_le_mul_of_one_le_of_one_le hK (by nlinarith)

end valuation_height_bounds_4
