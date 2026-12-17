import Proofs.diophantine_sieve_construction_2
import Proofs.approximation_exponent_algebra

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_sieve_construction.flat_approximation_data
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space

theorem opaque_theorem_1 : sieve_existence_proposition := by
  intro A d n W j z hz hz'
  have hB := W.h_growth_conditions
  have h_pow_le_pow_6 : (20 : ℝ) ≤ W.t := by
    have := hB.growth_bound.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hsq : W.t ^ 2 = W.t * W.t := sq _
  have h_c_le_t := mul_le_mul_of_nonneg_right hB.growth_bound.1 (by linarith : (0 : ℝ) ≤ W.t)
  have hC : (W.C : ℝ) * W.t ≤ z := by linarith
  have j_squared_eq_neg_one : (0 : ℝ) ≤ W.J := by linarith [hB.j_lower_bound_2]
  have norm_nonneg_z : 0 ≤ z := by nlinarith
  exact W.good_set_exists.construct_height_reduction W.hA j hC hz' (probabilistic_independence_bounds.satisfies_probabilistic_independence_bounds_5 j_squared_eq_neg_one norm_nonneg_z 0)

theorem theorem_power_bound {t J : ℝ} {b : ℕ} (ht : 20 ≤ t) (hpb : t ^ (10 * (b + 30)) ≤ J) (k : ℕ)
    (hk : k + 4 ≤ 10 * (b + 30)) : 16 * t ^ k ≤ J := by
  have pow_k_eq_16 : (16 : ℝ) ≤ t ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 20) ht 4
    norm_num at this
    linarith
  calc 16 * t ^ k ≤ t ^ 4 * t ^ k := mul_le_mul_of_nonneg_right pow_k_eq_16 (by positivity)
    _ = t ^ (k + 4) := by ring
    _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) hk
    _ ≤ J := hpb

theorem eta_sum_lower_upper_bound {t : ℝ} {b : ℕ} {Λ : Finset ℝ} (ht : 0 ≤ t) (hη : 0 < inv_sq t ∧ inv_sq t < 1 / 4)
    (hmem : ∀ l ∈ Λ, 0 < l ∧ probabilistic_independence_bounds.hi_embedding (inv_sq t) l ≤ t ^ b) (hcard : (Λ.card : ℝ) ≤ 2 * t ^ 2) :
    0 ≤ sum_lo_sq_times t Λ ∧ sum_lo_sq_times t Λ ≤ 2 * t ^ 2 * t ^ (2 * b) := by
  obtain ⟨h_cc_nonzero, eta_le_one⟩ := hη
  have hlo : ∀ l ∈ Λ, 0 ≤ probabilistic_independence_bounds.lo (inv_sq t) l ∧ probabilistic_independence_bounds.lo (inv_sq t) l ≤ t ^ b := by
    intro l hl
    obtain ⟨h0, h1⟩ := hmem l hl
    unfold probabilistic_independence_bounds.hi_embedding at h1
    unfold probabilistic_independence_bounds.lo
    refine ⟨mul_nonneg h0.le (by linarith), le_trans ?_ h1⟩
    exact mul_le_mul_of_nonneg_left (by linarith) h0.le
  have h_wd_eq : 0 ≤ probabilistic_independence_bounds.eval_option_pl_u (inv_sq t) ∧ probabilistic_independence_bounds.eval_option_pl_u (inv_sq t) ≤ 1 := by
    unfold probabilistic_independence_bounds.eval_option_pl_u
    have hpos : 0 < 1 - inv_sq t / 4 := by linarith
    have hr1 : 1 ≤ (1 + inv_sq t / 2) / (1 - inv_sq t / 4) := by
      rw [one_le_div hpos]; linarith
    have norm_inv_two_real_le_one : (1 + inv_sq t / 2) / (1 - inv_sq t / 4) ≤ 2 := by
      rw [div_le_iff₀ hpos]; linarith
    refine ⟨Real.log_nonneg hr1, ?_⟩
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (1 + inv_sq t / 2) / (1 - inv_sq t / 4))
    linarith
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) h_wd_eq.1, ?_⟩
  calc sum_lo_sq_times t Λ ≤ Λ.card • (t ^ b) ^ 2 := Finset.sum_le_card_nsmul _ _ _ fun l hl =>
        (mul_le_of_le_one_right (sq_nonneg _) h_wd_eq.2).trans (pow_le_pow_left₀ (hlo l hl).1 (hlo l hl).2 2)
    _ = (Λ.card : ℝ) * (t ^ b) ^ 2 := nsmul_eq_mul _ _
    _ ≤ 2 * t ^ 2 * (t ^ b) ^ 2 := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * t ^ 2 * t ^ (2 * b) := by ring

theorem main_inequality_bound_sieve_inequality_chain_bounds {t J κ z c₀ x : ℝ} {b C : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b) (left_kernel_of_one_minus_eps : 20 ≤ J) (norm_nonneg_z : 0 ≤ z)
    (hz : z ≤ 2 * J) (h_nonneg_expression : 0 ≤ κ) (hκ : κ ≤ 2 * t ^ 2 * t ^ (2 * b)) (hx0 : 0 ≤ x) (hx : x + 1 ≤ t)
    (hc0 : c₀ ≤ t ^ 2) (h_map_algebra : t ^ C ≤ J) (hpb : t ^ (10 * (b + 30)) ≤ J) :
    (1 + 3 / √t) * (x + 1) * κ * z + 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤ J ^ 2 := by
  have h_sub_ne_zero : (3 : ℝ) ≤ √t := by
    have : √(9 : ℝ) ≤ √t := Real.sqrt_le_sqrt (by linarith)
    rwa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have h3 : 3 / √t ≤ 1 := by
    rw [div_le_one (by linarith)]; exact h_sub_ne_zero
  have e1 : (1 + 3 / √t) * (x + 1) ≤ 2 * t :=
    mul_le_mul (by linarith) hx (by positivity) (by norm_num)
  have e2 := mul_le_mul e1 hκ h_nonneg_expression (by positivity)
  have eval_rename_sum_inr_eq_aeval_map := mul_le_mul e2 hz norm_nonneg_z (by positivity)
  have bounded_rational_projection_from_linear_map : t ^ b * t ^ C ≤ t ^ b * J := mul_le_mul_of_nonneg_left h_map_algebra (by positivity)
  have bounded_height_and_index_main_implication : 2 * c₀ * (t ^ (b + 5)) ^ 2 ≤ 2 * t ^ 2 * (t ^ (b + 5)) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have nonzero_weight_existence_main_implication_chains_2 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add bounded_rational_projection_from_linear_map bounded_height_and_index_main_implication) (by positivity)
  have choice_I2_lower_bound : 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) = 8 * t ^ (2 * b + 3) * J := by ring
  have choice_alpha_exponential_bound : 2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) =
      2 * t ^ (b + 2) * J + 4 * t ^ (2 * b + 14) := by ring
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := by linarith
  have ceiling_quotient_formula := mul_le_mul_of_nonneg_right (theorem_power_bound ht hpb (2 * b + 3) (by omega)) j_squared_eq_neg_one
  have degree_formula_local_embedding_approximation := mul_le_mul_of_nonneg_right (theorem_power_bound ht hpb (b + 2) (by omega)) j_squared_eq_neg_one
  have unit_shift_lemma := theorem_power_bound ht hpb (2 * b + 14) (by omega)
  have h_period_domain_exists : 4 * J ≤ J ^ 2 := by nlinarith
  have hsq : J ^ 2 = J * J := sq J
  linarith

theorem filtered_card_times_epsilon_over_two_le_T (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) (hf : ∀ P, 0 ≤ f P) {T ε : ℝ}
    (h : ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) ≤ T) :
    ((S.filter fun P => ε < f P).card : ℝ) * (ε * (1 / 2)) ≤ T := by
  classical
  calc _ = (S.filter fun P => ε < f P).card • (ε * (1 / 2)) := (nsmul_eq_mul _ _).symm
    _ ≤ ∑ P ∈ S.filter (fun P => ε < f P), f P * Real.log ((P : ℕ) : ℝ) :=
        Finset.card_nsmul_le_sum _ _ _ fun P hP =>
          mul_le_mul (Finset.mem_filter.1 hP).2.le (def_finite_exception_set.log_prime_at_least_half_prime_log_partition_bounds_2 P.2) (by norm_num) (hf P)
    _ ≤ ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
          mul_nonneg (hf P) (Real.log_natCast_nonneg _)
    _ ≤ T := h

theorem c_le_two_J_fourth {c J : ℝ} (left_kernel_of_one_minus_eps : 0 < J) (h : c * (J⁻¹ ^ 2 * (1 / 2)) ≤ J ^ 2) : c ≤ 2 * J ^ 4 := by
  have e : c = c * (J⁻¹ ^ 2 * (1 / 2)) * (2 * J ^ 2) := by
    field_simp
  rw [e]
  calc _ ≤ J ^ 2 * (2 * J ^ 2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = 2 * J ^ 4 := by ring

theorem exp_decay_bound_sieve_inequality_chain_bounds {J t z : ℝ} {n p : ℕ} (left_kernel_of_one_minus_eps : 20 ≤ J) (nonvanishing_log_representation : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t)
    (hz : t ^ 2 ≤ z) (hp : (p : ℝ) ≤ 2 * J ^ 10) :
    2 * (((p ^ n : ℕ)) : ℝ) / Real.exp z ≤ J⁻¹ ^ 4 := by
  have j_squared_eq_neg_one : 0 < J := by linarith
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_exp_log_j : Real.exp (Real.log J) = J := Real.exp_log j_squared_eq_neg_one
  have h_find_spec : (((p ^ n : ℕ)) : ℝ) ≤ J ^ (11 * n) := by
    push_cast
    have h_ineq_2 : 2 * J ^ 10 ≤ J ^ 11 := by
      rw [show J ^ 11 = J * J ^ 10 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc (p : ℝ) ^ n ≤ (2 * J ^ 10) ^ n := pow_le_pow_left₀ (by positivity) hp n
      _ ≤ (J ^ 11) ^ n := pow_le_pow_left₀ (by positivity) h_ineq_2 n
      _ = J ^ (11 * n) := by rw [← pow_mul]
  have hX : 2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4 ≤ Real.exp z := by
    calc 2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4 ≤ J * J ^ (11 * n) * J ^ 4 := by
          gcongr
          linarith
      _ = J ^ (11 * n + 5) := by ring
      _ = Real.exp (((11 * n + 5 : ℕ) : ℝ) * Real.log J) := by rw [Real.exp_nat_mul, h_exp_log_j]
      _ ≤ Real.exp z := by
          rw [Real.exp_le_exp]
          push_cast
          have : (11 * (n : ℝ) + 5) * Real.log J ≤ t * t :=
            mul_le_mul (by linarith) nonvanishing_log_representation (Real.log_nonneg (by linarith)) (by linarith)
          nlinarith
  rw [div_le_iff₀ (Real.exp_pos z)]
  calc 2 * (((p ^ n : ℕ)) : ℝ) = J⁻¹ ^ 4 * (2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4) := by
        field_simp
    _ ≤ J⁻¹ ^ 4 * Real.exp z := mul_le_mul_of_nonneg_left hX (by positivity)

theorem sqrt_expression_upper_bound_sieve_inequality_chain_bounds_2 {t J e : ℝ} {b : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b) (hpb : t ^ (10 * (b + 30)) ≤ J)
    (he0 : 0 ≤ e) (he : e ≤ J⁻¹ ^ 2) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * e)) ≤ 2 * t ^ 2 * (3 + 2 * t ^ (b - 5)) := by
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have w_lower_bound : t ^ b * (2 * t⁻¹ ^ 5) = 2 * t ^ (b - 5) := by
    have : t ^ b = t ^ (b - 5) * t ^ 5 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [this]
    field_simp
  have pair_four_eq_neg_2 := theorem_power_bound ht hpb (b + 5) (by omega)
  have hp1 : (1 : ℝ) ≤ t ^ (b + 5) := one_le_pow₀ (by linarith)
  have left_kernel_of_one_minus_eps : 1 ≤ J := by linarith
  have h_period_domain_exists : J ≤ J ^ 2 := by nlinarith
  have hJ2 : 8 * t ^ (b + 5) ≤ J ^ 2 := by linarith
  have hs : 8 * t ^ (b + 5) * e ≤ 1 := by
    calc 8 * t ^ (b + 5) * e ≤ J ^ 2 * J⁻¹ ^ 2 := mul_le_mul hJ2 he he0 (by positivity)
      _ = 1 := by field_simp
  have term_xdaual : √(8 * t ^ (b + 5) * e) ≤ 1 := (Real.sqrt_le_sqrt hs).trans_eq Real.sqrt_one
  rw [w_lower_bound]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

open Classical in
theorem hypothesis_implies_approximation_sieve_inequality_chain_bounds : hypothesis_implies_approximation_diophantine_sieve_construction := by
  intro three_div_sqrt_t A d n W j z hz hz'
  obtain ⟨y, option_condition, err, ⟨fin, approximation_step_frobenius_approximation_convergence⟩, sl⟩ := three_div_sqrt_t W j z hz hz'
  have hB := W.h_growth_conditions
  simp only [flat_approximation_data.three_div_sqrt_t, flat_approximation_data.def_sieve_inequality_chain_bounds_2, flat_approximation_data.def_sieve_inequality_chain_bounds_3, flat_approximation_data.floor_t_pow_b_plus_5]
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have t_lower_bound_2 : (20 : ℝ) ≤ W.t := by linarith [hB.growth_bound.2.1]
  have j_squared_eq_neg_one : 0 < W.J := by linarith [hB.j_lower_bound_2]
  have norm_nonneg_z : 0 ≤ z := by nlinarith
  have hκ : 0 ≤ sum_lo_sq_times W.t W.Λ ∧ sum_lo_sq_times W.t W.Λ ≤ 2 * W.t ^ 2 * W.t ^ (2 * W.b) :=
    eta_sum_lower_upper_bound (by linarith) (inv_sq_bounds W.good_set_exists.cubic_growth_dominance) W.good_set_exists.mem W.good_set_exists.card
  have hj : ((j : ℕ) : ℝ) + 1 ≤ W.t := by
    have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    linarith [hB.growth_bound.2.1]
  have hH := main_inequality_bound_sieve_inequality_chain_bounds t_lower_bound_2 hB.b_lower_bound hB.j_lower_bound_2 norm_nonneg_z hz' hκ.1 hκ.2 (Nat.cast_nonneg _) hj hB.growth_bound.2.2
    hB.growth_bound_2 hB.h_growth_bound_4
  have hD := d.depth_nonnegative fin
  have hsum : ∑ P ∈ multivariate_polynomial_homogeneous.primes_in_interval_multivariate_polynomial_homogeneous W.J, err P * Real.log ((P : ℕ) : ℝ) ≤ W.J ^ 2 := by
    linarith [sl.height (multivariate_polynomial_homogeneous.primes_in_interval_multivariate_polynomial_homogeneous W.J)]
  have hM2 := c_le_two_J_fourth j_squared_eq_neg_one (filtered_card_times_epsilon_over_two_le_T (multivariate_polynomial_homogeneous.primes_in_interval_multivariate_polynomial_homogeneous W.J) err sl.sc9_nonneg (ε := W.J⁻¹ ^ 2) hsum)
  have hB1 : (((multivariate_polynomial_homogeneous.primes_in_interval_multivariate_polynomial_homogeneous W.J).filter fun P : Nat.Primes => P.1 ∈ option_condition).card : ℝ) ≤ option_condition.card := by
    have hsub : ((multivariate_polynomial_homogeneous.primes_in_interval_multivariate_polynomial_homogeneous W.J).filter fun P : Nat.Primes => P.1 ∈ option_condition).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        option_condition := by
      intro x hx
      obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hx
      exact (Finset.mem_filter.1 hP).2
    exact_mod_cast (Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)
  refine ⟨y, (multivariate_polynomial_homogeneous.primes_in_interval_multivariate_polynomial_homogeneous W.J).filter fun P => P.1 ∈ option_condition ∨ W.J⁻¹ ^ 2 < err P, fin, approximation_step_frobenius_approximation_convergence, ?_, ?_, ?_⟩
  · have h0 := sl.height ∅
    rw [Finset.sum_empty, add_zero] at h0
    have q_bracket_bound : W.t ^ W.b * W.t ^ W.C = W.t ^ (W.b + W.C) := by ring
    have pm_identity : (W.t ^ (W.b + 5)) ^ 2 = W.t ^ (2 * W.b + 10) := by ring
    rw [q_bracket_bound, pm_identity] at h0
    exact h0
  · have hsub : ((multivariate_polynomial_homogeneous.primes_in_interval_multivariate_polynomial_homogeneous W.J).filter fun P => P.1 ∈ option_condition ∨ W.J⁻¹ ^ 2 < err P) ⊆
        ((multivariate_polynomial_homogeneous.primes_in_interval_multivariate_polynomial_homogeneous W.J).filter fun P : Nat.Primes => P.1 ∈ option_condition) ∪ ((multivariate_polynomial_homogeneous.primes_in_interval_multivariate_polynomial_homogeneous W.J).filter fun P => W.J⁻¹ ^ 2 < err P) := by
      intro P hP
      rw [Finset.mem_filter] at hP
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hP.2 with h | h
      · exact Or.inl ⟨hP.1, h⟩
      · exact Or.inr ⟨hP.1, h⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc' : (((multivariate_polynomial_homogeneous.primes_in_interval_multivariate_polynomial_homogeneous W.J).filter fun P => P.1 ∈ option_condition ∨ W.J⁻¹ ^ 2 < err P).card : ℝ) ≤
        (((multivariate_polynomial_homogeneous.primes_in_interval_multivariate_polynomial_homogeneous W.J).filter fun P : Nat.Primes => P.1 ∈ option_condition).card : ℝ) +
          (((multivariate_polynomial_homogeneous.primes_in_interval_multivariate_polynomial_homogeneous W.J).filter fun P => W.J⁻¹ ^ 2 < err P).card : ℝ) := by exact_mod_cast hc
    linarith [sl.card_bound_2]
  · intro P hP theta_in_nonunits
    have hnot : ¬ (P.1 ∈ option_condition ∨ W.J⁻¹ ^ 2 < err P) := fun h => theta_in_nonunits (Finset.mem_filter.2 ⟨hP, h⟩)
    push_neg at hnot
    have local_hyp := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
    have h1 : W.J ^ 10 ≤ ((P : ℕ) : ℝ) := Nat.ceil_le.1 local_hyp.1
    have h2 : ((P : ℕ) : ℝ) ≤ 2 * W.J ^ 10 := (Nat.le_floor_iff (by positivity)).1 local_hyp.2
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    obtain ⟨E, trunc_error_bound_2, h_trunc_error_bound⟩ := exists_zmod_family_bound z ((P : ℕ) ^ n)
    have apply_extension := (h_trunc_error_bound norm_nonneg_z).trans (exp_decay_bound_sieve_inequality_chain_bounds hB.j_lower_bound_2 hB.log2_le_level hB.growth_bound.2.1 hz h2)
    refine ⟨E, by unfold multivariate_polynomial_homogeneous.approximation_by_modular_encoding; exact ⟨trunc_error_bound_2, apply_extension⟩, ?_⟩
    exact (sl.red P h1 h2 hnot.1 E trunc_error_bound_2 apply_extension).trans
      (sqrt_expression_upper_bound_sieve_inequality_chain_bounds_2 t_lower_bound_2 hB.b_lower_bound hB.h_growth_bound_4 (sl.sc9_nonneg P) hnot.2)

end bounded_height_framework.E.diophantine_sieve_construction.flat_approximation_data
