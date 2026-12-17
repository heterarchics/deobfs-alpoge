module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure

theorem sum_linear_bound (ν T : ℕ) :
    2 * ∑ j ∈ Finset.range (T + 1), (ν - j) ≤ ν * (ν + 1) := by
  have hν : (∑ j ∈ Finset.range (ν + 1), (ν - j)) * 2 = (ν + 1) * ν := by
    have h := Finset.sum_range_reflect (fun j => j) (ν + 1)
    simp only [Nat.add_sub_cancel] at h
    rw [h, Finset.sum_range_id_mul_two, Nat.add_sub_cancel]
  have hle : ∑ j ∈ Finset.range (T + 1), (ν - j) ≤ ∑ j ∈ Finset.range (ν + 1), (ν - j) := by
    rcases le_total T ν with h | h
    · exact Finset.sum_le_sum_of_subset (fun j hj => Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega))
    · refine le_of_eq (Finset.sum_subset (fun j hj => Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega)) ?_).symm
      intro j _ hj
      simp only [Finset.mem_range, not_lt] at hj
      omega
  nlinarith

theorem nat_mul_sub_cast_int (p ν j : ℕ) : ((p * ν - p * j : ℕ) : ℤ) = p * ((ν - j : ℕ) : ℤ) := by
  rcases le_total j ν with h | h
  · rw [Nat.cast_sub (Nat.mul_le_mul_left p h), Nat.cast_sub h]
    push_cast
    ring
  · rw [Nat.sub_eq_zero_of_le (Nat.mul_le_mul_left p h), Nat.sub_eq_zero_of_le h]
    simp

set_option maxHeartbeats 1000000 in
theorem weight_bound_implies_parameter_bounds_for_vanishing (h_weight_bound_7 : weight_bound_inequality_weighted_homogeneity_frobenius_approximation) : parameter_bounds_for_vanishing := by
  intro a b δ ν p ha hab hcop hδ hdvd hν hp
  obtain ⟨D, hD⟩ := hdvd
  have hb : 0 < b := by omega
  have h_mul_eq_one_3 : 0 < a * b := Nat.mul_pos ha hb
  have hD0 : 0 < D := Nat.pos_of_ne_zero (by rintro rfl; simp at hD; omega)
  have ab_le_delta : a * b ≤ δ := hD ▸ Nat.le_mul_of_pos_right (a * b) hD0
  have h_dist_bound_3 : δ / (a * b) = D := by rw [hD, Nat.mul_div_cancel_left _ h_mul_eq_one_3]
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℕ, ∀ T, S T = ∑ j ∈ Finset.range (T + 1), (ν - j) := ⟨_, fun _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℕ, ∀ T, A T = (a + b) * T * (T + 1) + 2 * δ * S T :=
    ⟨_, fun _ => rfl⟩
  have hS2 : ∀ T, 2 * S T ≤ ν * (ν + 1) := fun T => (hS T) ▸ sum_linear_bound ν T
  have hcpos : (0 : ℝ) < (a : ℝ) + b := by positivity
  have norm_inv_two_complex_le_one : (2 : ℝ) ≤ (a : ℝ) + b := by
    have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have h2 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have hδr : (0 : ℝ) < δ := by exact_mod_cast (show 0 < δ by omega)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.sqrt (δ * (a + b)) * (2 * ν + 1) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx2 : x ^ 2 = δ * (a + b) * (2 * ν + 1) ^ 2 := by
    rw [hx, mul_pow, Real.sq_sqrt (by positivity)]
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈x / (2 * ((a : ℝ) + b))⌉₊ := ⟨_, rfl⟩
  have height_eq_one_when_in_ring : x / (2 * ((a : ℝ) + b)) ≤ t := by rw [ht]; exact Nat.le_ceil _
  have height_of_pair_u_one : (t : ℝ) < x / (2 * ((a : ℝ) + b)) + 1 := by
    rw [ht]; exact Nat.ceil_lt_add_one (by positivity)
  have h_t_pos : 0 < t := by rw [ht]; exact Nat.ceil_pos.2 (by positivity)
  have valuation_ring_hom_prop_2 : x ≤ 2 * ((a : ℝ) + b) * t := by
    rw [div_le_iff₀ (by positivity)] at height_eq_one_when_in_ring; linarith
  have two_ab_t_bound : 2 * ((a : ℝ) + b) * (t - 1) < x := by
    have h : (t : ℝ) - 1 < x / (2 * ((a : ℝ) + b)) := by linarith
    rw [lt_div_iff₀ (by positivity)] at h; linarith
  obtain ⟨T, h_primes_iff, h_min_image_7⟩ := Finset.exists_min_image (Finset.range t)
    (fun T => (A T : ℝ) / (T + 1)) ⟨0, Finset.mem_range.2 h_t_pos⟩
  have h_tendsto_2 : T < t := Finset.mem_range.1 h_primes_iff
  have h_alg_independent_4 : ∀ T', T' ≤ T → A T * (T' + 1) ≤ A T' * (T + 1) := by
    intro T' hT'
    have h := h_min_image_7 T' (Finset.mem_range.2 (by omega))
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
    exact_mod_cast h
  have h_extra_27 : (A (t - 1) : ℝ) ≤ ((a : ℝ) + b) * (t - 1) * t + δ * (ν * (ν + 1)) := by
    have h2 := Nat.mul_le_mul_left δ (hS2 (t - 1))
    have hn : A (t - 1) ≤ (a + b) * (t - 1) * t + δ * (ν * (ν + 1)) := by
      rw [hA, Nat.sub_add_cancel h_t_pos]; nlinarith
    have h := (Nat.cast_le (α := ℝ)).2 hn
    push_cast [Nat.cast_sub h_t_pos] at h
    exact h
  have key : ((a : ℝ) + b) * (t - 1) * t + δ * (ν * (ν + 1)) ≤ x * t := by
    have hK : 4 * ((a : ℝ) + b) * (δ * (ν * (ν + 1))) ≤ x ^ 2 := by
      rw [hx2]; nlinarith [mul_pos hδr hcpos]
    have hy2 : (2 * ((a : ℝ) + b) * t - x) ^ 2 ≤ (2 * ((a : ℝ) + b)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have pred_trace : (1 : ℝ) ≤ t := by exact_mod_cast h_t_pos
    have h4 : (0 : ℝ) < 4 * ((a : ℝ) + b) := by positivity
    refine le_of_mul_le_mul_left ?_ h4
    nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.2 pred_trace) (sq_nonneg (2 * ((a : ℝ) + b)))]
  have complex_sign_to_zmod2 : (A T : ℝ) / (T + 1) ≤ x := by
    have h1 := h_min_image_7 (t - 1) (Finset.mem_range.2 (by omega))
    have hcast : ((t - 1 : ℕ) : ℝ) + 1 = t := by rw [Nat.cast_sub h_t_pos, Nat.cast_one]; ring
    rw [hcast] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    exact h_extra_27.trans key
  have cast_expansion_eq : 8 * T ^ 2 < δ * (2 * ν + 1) ^ 2 := by
    have h_symplectic_invariance : (T : ℝ) ≤ t - 1 := by
      have h : ((T + 1 : ℕ) : ℝ) ≤ t := by exact_mod_cast h_tendsto_2
      push_cast at h; linarith
    have h1 : 2 * ((a : ℝ) + b) * T < x := by
      have := mul_le_mul_of_nonneg_left h_symplectic_invariance (by positivity : (0 : ℝ) ≤ 2 * ((a : ℝ) + b))
      linarith
    have h2 : (2 * ((a : ℝ) + b) * T) ^ 2 < x ^ 2 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
    rw [hx2] at h2
    have h4 : 8 * (T : ℝ) ^ 2 * ((a : ℝ) + b) ≤ 4 * ((a : ℝ) + b) ^ 2 * T ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hcpos.le (sub_nonneg.2 norm_inv_two_complex_le_one)) (sq_nonneg (T : ℝ))]
    have h5 : 8 * (T : ℝ) ^ 2 * ((a : ℝ) + b) < δ * (2 * ν + 1) ^ 2 * ((a : ℝ) + b) := by nlinarith
    have h3 : 8 * (T : ℝ) ^ 2 < δ * (2 * ν + 1) ^ 2 := lt_of_mul_lt_mul_right h5 hcpos.le
    exact_mod_cast h3
  obtain ⟨q, hq⟩ : ∃ q, q = p * A T / (2 * (T + 1)) := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod (p * A T) (2 * (T + 1))
  have infimum_related_value := Nat.mod_lt (p * A T) (show 0 < 2 * (T + 1) by omega)
  rw [← hq] at hdm
  have integral_valued_implies_bounded_denominator : q * (2 * (T + 1)) ≤ p * A T := by rw [hq]; exact Nat.div_mul_le_self _ _
  have norm_inv_two_rat_le_one : p * A T < 2 * (T + 1) * (q + 1) := by linarith only [hdm, infimum_related_value]
  refine ⟨T, q + a * b + 1, ?_, ?_, ?_⟩
  ·
    by_contra h
    push_neg at h
    have h1 : ((δ + ν + 2) ^ 3) ^ 2 < (2 * δ * T) ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
    have h2 : δ ^ 3 ≤ (δ + ν + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : (2 * ν + 1) ^ 2 ≤ (δ + ν + 2) ^ 3 := by
      have reduction_coordinate_height_dichotomy : (ν + 2) ^ 3 ≤ (δ + ν + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      nlinarith only [reduction_coordinate_height_dichotomy, Nat.zero_le (ν ^ 3), Nat.zero_le (ν ^ 2), Nat.zero_le ν]
    have h4 : δ ^ 2 * (8 * T ^ 2) < δ ^ 2 * (δ * (2 * ν + 1) ^ 2) :=
      Nat.mul_lt_mul_of_pos_left cast_expansion_eq (pow_pos (show 0 < δ by omega) 2)
    generalize (δ + ν + 2) ^ 3 = Y at h1 h2 h3
    have h5 := Nat.mul_le_mul h2 h3
    nlinarith only [h1, h4, h5, Nat.zero_le (Y * Y)]
  ·
    rw [h_dist_bound_3]
    have log_height_bound_2 : ∀ j ∈ Finset.range (T + 1), q + 2 ≤ a * b * (if p * (a + b) * j ≤ q + a * b + 1 then
        padic_definable_families a b (q + a * b + 1 - p * (a + b) * j) else 0) + p * (a + b) * j := by
      intro j _
      split_ifs with h
      · have h1 := h_weight_bound_7 a b (q + a * b + 1 - p * (a + b) * j) ha hb hcop
        have h2 := Nat.sub_add_cancel h
        linarith only [h1, h2]
      · push_neg at h
        simp only [mul_zero, zero_add]
        omega
    have hsum := Finset.sum_le_sum log_height_bound_2
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hG := Finset.sum_range_id_mul_two (T + 1)
    rw [Nat.add_sub_cancel] at hG
    have hG' := congrArg (fun y => p * (a + b) * y) hG
    have hL : ∑ j ∈ Finset.range (T + 1), p * (ν - j) * D = p * D * S T := by
      rw [hS, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hL]
    rw [hA, hD] at norm_inv_two_rat_le_one
    refine lt_of_mul_lt_mul_left (a := a * b) ?_ (Nat.zero_le _)
    linarith only [hsum, hG', norm_inv_two_rat_le_one]
  · intro T' i hT' h_nilpotent_5
    have bound_inequality : 2 * (T' + 1) * q ≤ p * A T' := by
      have h1 : 2 * (T' + 1) * q * (T + 1) ≤ p * A T' * (T + 1) := by
        calc 2 * (T' + 1) * q * (T + 1) = (T' + 1) * (q * (2 * (T + 1))) := by ring
          _ ≤ (T' + 1) * (p * A T) := Nat.mul_le_mul_left _ integral_valued_implies_bounded_denominator
          _ = p * (A T * (T' + 1)) := by ring
          _ ≤ p * (A T' * (T + 1)) := Nat.mul_le_mul_left _ (h_alg_independent_4 T' hT')
          _ = p * A T' * (T + 1) := by ring
      exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos T)
    rw [Finset.sum_congr rfl (fun j _ => nat_mul_sub_cast_int p ν j), ← Finset.mul_sum,
      ← Nat.cast_sum, ← hS] at h_nilpotent_5
    have hi : (i : ℤ) ≤ ∑ j ∈ Finset.range (T' + 1), ((i - p * j : ℕ) : ℤ) := by
      have h := Finset.single_le_sum (f := fun j => ((i - p * j : ℕ) : ℤ)) (fun j _ => by positivity)
        (Finset.mem_range.2 (Nat.succ_pos T'))
      simpa using h
    have q_le_exp_z : (2 * (T' + 1) * q : ℤ) ≤ p * ((a + b) * T' * (T' + 1) + 2 * δ * S T') := by
      have h := bound_inequality
      rw [hA] at h
      exact_mod_cast h
    push_cast at h_nilpotent_5
    have h_ineq_bound_2 : (2 * (a * b) * i : ℤ) ≤ 2 * (T' + 1) * (a * b + 1) + (δ + a * b) * T' * (T' + 1) := by
      linarith only [h_nilpotent_5, q_le_exp_z, mul_le_mul_of_nonneg_left hi (by positivity : (0 : ℤ) ≤ (a : ℤ) * b)]
    have epsilon_bound_v2 : 2 * (a * b) * i ≤ 2 * (T' + 1) * (a * b + 1) + (δ + a * b) * T' * (T' + 1) := by
      exact_mod_cast h_ineq_bound_2
    have h3 : 2 * (T' + 1) * (a * b + 1) ≤ a * b * (4 * (T' + 1)) := by
      linarith only [Nat.mul_le_mul_right (T' + 1) h_mul_eq_one_3]
    have h4 : (δ + a * b) * T' * (T' + 1) ≤ a * b * ((δ + 1) * T' * (T' + 1)) := by
      have h : δ + a * b ≤ a * b * (δ + 1) := by
        linarith only [Nat.mul_le_mul_right δ h_mul_eq_one_3]
      calc (δ + a * b) * T' * (T' + 1) = (δ + a * b) * (T' * (T' + 1)) := by ring
        _ ≤ a * b * (δ + 1) * (T' * (T' + 1)) := Nat.mul_le_mul_right _ h
        _ = _ := by ring
    have h5 : 4 * (T' + 1) + (δ + 1) * T' * (T' + 1) ≤ 4 * (T + 1) + (δ + 1) * T * (T + 1) := by
      have h := Nat.mul_le_mul hT' (Nat.succ_le_succ hT')
      have h' := Nat.mul_le_mul_left (δ + 1) h
      linarith only [h', hT']
    have reduction_coordinate_height_dichotomy : a * b * (2 * i) ≤ a * b * (4 * (T + 1) + (δ + 1) * T * (T + 1)) := by
      linarith only [epsilon_bound_v2, h3, h4, Nat.mul_le_mul_left (a * b) h5]
    have h2i : 2 * i ≤ 4 * (T + 1) + (δ + 1) * T * (T + 1) := Nat.le_of_mul_le_mul_left reduction_coordinate_height_dichotomy h_mul_eq_one_3
    have hW : 2 * T ^ 2 ≤ δ * (ν + 1) ^ 2 := by
      have h := Nat.mul_le_mul_left δ (show (2 * ν + 1) ^ 2 ≤ 4 * (ν + 1) ^ 2 by nlinarith only [Nat.zero_le ν])
      linarith only [h, cast_expansion_eq]
    have h_indep_family : T ≤ T ^ 2 := Nat.le_self_pow (by norm_num) T
    have hmid : δ * (4 * (T + 1) + (δ + 1) * T * (T + 1)) ≤ 4 * δ + 4 * (δ ^ 3 * (ν + 1) ^ 2) := by
      have e1 := Nat.mul_le_mul_left (δ ^ 2 + 5 * δ) h_indep_family
      have e2 := Nat.mul_le_mul_right (T ^ 2) (Nat.le_self_pow (n := 2) (by norm_num) δ)
      have eval_rename_sum_inr_eq_aeval_map := Nat.mul_le_mul_left (δ ^ 2) hW
      linarith only [e1, e2, eval_rename_sum_inr_eq_aeval_map]
    have morphism_evaluation_at_points : (δ + (ν + 1)) ^ 5 ≤ (δ + ν + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have exp_nilpotent_intertiner : (δ + (ν + 1)) ^ 5 = δ ^ 5 + 5 * δ ^ 4 * (ν + 1) + 10 * (δ ^ 3 * (ν + 1) ^ 2) +
        10 * δ ^ 2 * (ν + 1) ^ 3 + 5 * δ * (ν + 1) ^ 4 + (ν + 1) ^ 5 := by ring
    have delta_bound_4 : δ ≤ δ ^ 4 * (ν + 1) :=
      (Nat.le_self_pow (by norm_num) δ).trans (Nat.le_mul_of_pos_right _ (by omega))
    have fiber_product_construction : i * (δ - a) ≤ i * δ := Nat.mul_le_mul_left i (Nat.sub_le δ a)
    have h_delta_mul_bound : δ * (2 * i) ≤ δ * (4 * (T + 1) + (δ + 1) * T * (T + 1)) := Nat.mul_le_mul_left δ h2i
    have hpb : a * b + 1 + i * (δ - a) ≤ p := by
      linarith only [hmid, h_delta_mul_bound, fiber_product_construction, ab_le_delta, morphism_evaluation_at_points, exp_nilpotent_intertiner, delta_bound_4, Nat.succ_le_of_lt hp, Nat.zero_le (δ ^ 5),
        Nat.zero_le (δ ^ 3 * (ν + 1) ^ 2),
        Nat.zero_le (10 * δ ^ 2 * (ν + 1) ^ 3), Nat.zero_le (5 * δ * (ν + 1) ^ 4), Nat.zero_le ((ν + 1) ^ 5)]
    have hii : i ≤ i * (δ - a) := Nat.le_mul_of_pos_right _ (by omega)
    refine ⟨by omega, ?_⟩
    have logHeight_nat_bound : q + a * b + 1 + i * (δ - a) ≤ q + p := by omega
    have hA' : (A T : ℝ) ≤ x * (T + 1) := by rwa [div_le_iff₀ (by positivity)] at complex_sign_to_zmod2
    have hq' : (q : ℝ) * (2 * (T + 1)) ≤ p * A T := by exact_mod_cast integral_valued_implies_bounded_denominator
    have q_pair : (q : ℝ) ≤ p * x / 2 := by
      have h := mul_le_mul_of_nonneg_left hA' (by positivity : (0 : ℝ) ≤ p)
      nlinarith only [h, hq', (by positivity : (0 : ℝ) < T + 1)]
    calc ((q + a * b + 1 + i * (δ - a) : ℕ) : ℝ) ≤ ((q + p : ℕ) : ℝ) := by exact_mod_cast logHeight_nat_bound
      _ = q + p := by push_cast; ring
      _ ≤ p * x / 2 + p := by linarith
      _ = p * (Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1) := by rw [hx]; ring

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
