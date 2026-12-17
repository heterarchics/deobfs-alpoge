import Proofs.growth_witness_sieve
import Proofs.gaussian_measure_approximation_2
import Proofs.prime_log_partition_bounds

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space

def diophantine_approximation_statement_multivariate_polynomial_homogeneous : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (W : witness_data_multivariate_polynomial_homogeneous d n)
  (j : Fin n) (z : ℝ), W.witness_log_scale ^ 2 ≤ z → z ≤ 2 * W.scale →
  ∃ (y : A.M.F) (option_condition : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ⌊W.witness_log_scale ^ (W.witness_degree + 5)⌋₊) ∧
    height_reduction_structure d W.degree_bound_formula_smooth_frame_approximation_height_bounds W.witness_degree W.nat_degree W.scale
      (sum_lo_sq_times W.scale W.witness_sieve_set_construction) W.construct_jacket_instance j z (probabilistic_independence_bounds.shifted_exp_index z 0) y option_condition err

def diophantine_approximation_refined : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (W : witness_data_multivariate_polynomial_homogeneous d n)
  (j : Fin n) (z : ℝ), W.witness_log_scale ^ 2 ≤ z → z ≤ 2 * W.scale →
  ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y W.witness_exponent_floor ∧
    d.D y ≤ (1 + W.witness_reciprocal_log) * ((j : ℕ) + 1) * sum_lo_sq_times W.scale W.witness_sieve_set_construction * z + W.expr_a_scale_weighted_power_sum ∧
    (B.card : ℝ) ≤ 2 * W.witness_log_scale⁻¹ ^ 3 * prime_count_in_range W.scale + 2 * W.scale ^ 4 ∧
    ∀ P ∈ primes_in_interval_multivariate_polynomial_homogeneous W.scale, P ∉ B →
      ∃ E, approximation_by_modular_encoding ((P : ℕ) ^ n) (fun _ : Unit => probabilistic_independence_bounds.shifted_exp_index z 0) E (W.scale⁻¹ ^ 4) ∧
        dist (A.res_functorial_map P y) (W.construct_jacket_instance P E (Pi.single ((), j) 1)) ≤ W.expr_b_scale_weighted_power_sum

def approximation_implication_multivariate_polynomial_homogeneous : Prop := diophantine_approximation_statement_multivariate_polynomial_homogeneous → diophantine_approximation_refined

namespace witness_data_multivariate_polynomial_homogeneous
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (W : witness_data_multivariate_polynomial_homogeneous d n)

private theorem scale_log_lower_bound : 11 * (n : ℝ) + 20 ≤ Real.log W.scale := W.cubic_growth_dominance.growth_bound.2.1

private theorem scale_log_at_least_20 : 20 ≤ Real.log W.scale := by
  linarith [W.scale_log_lower_bound, (n.cast_nonneg : (0 : ℝ) ≤ n)]

end witness_data_multivariate_polynomial_homogeneous

theorem diophantine_approximation_proved : diophantine_approximation_statement_multivariate_polynomial_homogeneous := by
  intro A d n W j z hz hz'
  have ht := W.scale_log_at_least_20
  have hC : (W.nat_degree : ℝ) * Real.log W.scale ≤ z :=
    (mul_le_mul_of_nonneg_right W.cubic_growth_dominance.growth_bound.1 (by linarith)).trans (by rw [← sq]; exact hz)
  exact W.good_set_exists.construct_height_reduction W.height_basic_properties_hold j hC hz'
    (probabilistic_independence_bounds.satisfies_probabilistic_independence_bounds_5 (by linarith [W.cubic_growth_dominance.j_lower_bound_2])
      (le_trans (sq_nonneg _) hz) 0)

private theorem power_bound_le_J {t J : ℝ} {b : ℕ} (ht : 20 ≤ t) (left_kernel_of_one_minus_eps : t ^ (10 * (b + 30)) ≤ J)
    (k : ℕ) (hk : k + 4 ≤ 10 * (b + 30)) : 16 * t ^ k ≤ J := by
  have pow_k_eq_16 : (16 : ℝ) ≤ t ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht 4]
  calc 16 * t ^ k ≤ t ^ 4 * t ^ k := by gcongr
    _ = t ^ (k + 4) := by ring
    _ ≤ J := (pow_le_pow_right₀ (by linarith) hk).trans left_kernel_of_one_minus_eps

private theorem sum_bound_for_small_set {J t : ℝ} {b : ℕ} {Λ : Finset ℝ}
    (hη : 0 < inv_sq J ∧ inv_sq J < 1 / 4) (hmem : ∀ l ∈ Λ, 0 < l ∧ probabilistic_independence_bounds.hi_embedding (inv_sq J) l ≤ t ^ b)
    (hcard : (Λ.card : ℝ) ≤ 2 * t ^ 2) :
    0 ≤ sum_lo_sq_times J Λ ∧ sum_lo_sq_times J Λ ≤ 2 * t ^ 2 * t ^ (2 * b) := by
  obtain ⟨h_cc_nonzero, eta_le_one⟩ := hη
  have hlo : ∀ l ∈ Λ, 0 ≤ probabilistic_independence_bounds.lo (inv_sq J) l ∧ probabilistic_independence_bounds.lo (inv_sq J) l ≤ t ^ b := by
    intro l hl
    obtain ⟨h0, h1⟩ := hmem l hl
    unfold probabilistic_independence_bounds.hi_embedding at h1
    unfold probabilistic_independence_bounds.lo
    exact ⟨mul_nonneg h0.le (by linarith), le_trans (by gcongr; linarith) h1⟩
  have h_wd_eq : 0 ≤ probabilistic_independence_bounds.eval_option_pl_u (inv_sq J) ∧ probabilistic_independence_bounds.eval_option_pl_u (inv_sq J) ≤ 1 := by
    unfold probabilistic_independence_bounds.eval_option_pl_u
    have hpos : 0 < 1 - inv_sq J / 4 := by linarith
    have hr : 0 < (1 + inv_sq J / 2) / (1 - inv_sq J / 4) := by positivity
    refine ⟨Real.log_nonneg ((one_le_div hpos).2 (by linarith)), ?_⟩
    have h2 : (1 + inv_sq J / 2) / (1 - inv_sq J / 4) ≤ 2 := (div_le_iff₀ hpos).2 (by linarith)
    linarith [Real.log_le_sub_one_of_pos hr]
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) h_wd_eq.1, ?_⟩
  calc sum_lo_sq_times J Λ ≤ Λ.card • (t ^ b) ^ 2 := Finset.sum_le_card_nsmul _ _ _ fun l hl =>
        (mul_le_of_le_one_right (sq_nonneg _) h_wd_eq.2).trans
          (pow_le_pow_left₀ (hlo l hl).1 (hlo l hl).2 2)
    _ = (Λ.card : ℝ) * (t ^ b) ^ 2 := nsmul_eq_mul _ _
    _ ≤ 2 * t ^ 2 * (t ^ b) ^ 2 := by gcongr
    _ = 2 * t ^ 2 * t ^ (2 * b) := by ring

private theorem key_polynomial_inequality_multivariate_polynomial_homogeneous {t J κ z c x : ℝ} {b C : ℕ} (ht : 20 ≤ t) (left_kernel_of_one_minus_eps : 20 ≤ J)
    (norm_nonneg_z : 0 ≤ z) (hz : z ≤ 2 * J) (h_nonneg_expression : 0 ≤ κ) (hκ : κ ≤ 2 * t ^ 2 * t ^ (2 * b)) (hx0 : 0 ≤ x)
    (hx : x + 1 ≤ t) (hc : c ≤ t ^ 2) (hC : t ^ C ≤ J) (hb : t ^ (10 * (b + 30)) ≤ J) :
    (1 + 3 / √t) * (x + 1) * κ * z +
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤ J ^ 2 := by
  have h3 : 3 / √t ≤ 1 := by
    rw [div_le_one (by positivity), show (3 : ℝ) = √(3 ^ 2) by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have e1 : (1 + 3 / √t) * (x + 1) * κ * z ≤ 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) := by
    gcongr
    linarith
  have e2 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) := by
    gcongr
  have ceiling_quotient_formula := power_bound_le_J ht hb (2 * b + 3) (by omega)
  have degree_formula_local_embedding_approximation := power_bound_le_J ht hb (b + 2) (by omega)
  have unit_shift_lemma := power_bound_le_J ht hb (2 * b + 14) (by omega)
  have choice_I2_lower_bound : 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) = 8 * t ^ (2 * b + 3) * J := by ring
  have choice_alpha_exponential_bound : 2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) =
      2 * t ^ (b + 2) * J + 4 * t ^ (2 * b + 14) := by ring
  nlinarith

private theorem exp_decay_bound_multivariate_polynomial_homogeneous {J z : ℝ} {n p : ℕ} (left_kernel_of_one_minus_eps : 20 ≤ J)
    (ht : 11 * (n : ℝ) + 20 ≤ Real.log J) (hz : Real.log J ^ 2 ≤ z) (hp : (p : ℝ) ≤ 2 * J ^ 10) :
    2 * ((p ^ n : ℕ) : ℝ) / Real.exp z ≤ J⁻¹ ^ 4 := by
  have j_squared_eq_neg_one : 0 < J := by linarith
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := n.cast_nonneg
  have hp' : ((p ^ n : ℕ) : ℝ) ≤ J ^ (11 * n) := by
    rw [Nat.cast_pow, pow_mul]
    gcongr
    calc (p : ℝ) ≤ 2 * J ^ 10 := hp
      _ ≤ J * J ^ 10 := by gcongr; linarith
      _ = J ^ 11 := by ring
  have exp_nilpotent_intertiner : J ^ (11 * n + 5) ≤ Real.exp z := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos j_squared_eq_neg_one, Real.exp_le_exp]
    push_cast
    nlinarith
  rw [div_le_iff₀ (Real.exp_pos z), ← div_le_iff₀' (by positivity), div_eq_mul_inv, inv_pow,
    inv_inv]
  calc 2 * ((p ^ n : ℕ) : ℝ) * J ^ 4 ≤ J * J ^ (11 * n) * J ^ 4 := by gcongr; linarith
    _ = J ^ (11 * n + 5) := by ring
    _ ≤ Real.exp z := exp_nilpotent_intertiner

private theorem polynomial_inequality_bound_multivariate_polynomial_homogeneous {t J e : ℝ} {b : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b)
    (left_kernel_of_one_minus_eps : t ^ (10 * (b + 30)) ≤ J) (he0 : 0 ≤ e) (he : e ≤ J⁻¹ ^ 2) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * e)) ≤
      2 * t ^ 2 * (3 + 2 * t ^ (b - 5)) := by
  have w_lower_bound : t ^ b * (2 * t⁻¹ ^ 5) = 2 * t ^ (b - 5) := by
    rw [← Nat.sub_add_cancel (show 5 ≤ b by omega), pow_add, Nat.add_sub_cancel]
    field_simp
  have k := power_bound_le_J ht left_kernel_of_one_minus_eps (b + 5) (by omega)
  have hJ1 : 1 ≤ J := by nlinarith [one_le_pow₀ (M₀ := ℝ) (a := t) (n := b + 5) (by linarith)]
  have hs : 8 * t ^ (b + 5) * e ≤ 1 :=
    calc 8 * t ^ (b + 5) * e ≤ J ^ 2 * J⁻¹ ^ 2 := by gcongr; nlinarith
      _ = 1 := by field_simp
  have := Real.sqrt_le_one.mpr hs
  rw [w_lower_bound]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem large_weight_counting_bound (S : Finset Nat.Primes) {f : Nat.Primes → ℝ}
    (hf : ∀ P, 0 ≤ f P) {T ε : ℝ} (h : ∑ P ∈ S, f P * Real.log (P : ℕ) ≤ T) :
    ((S.filter fun P => ε < f P).card : ℝ) * ε ≤ 2 * T := by
  have nonvanishing_log_representation : ∀ P : Nat.Primes, 0 ≤ Real.log (P : ℕ) := fun P => Real.log_natCast_nonneg _
  calc ((S.filter fun P => ε < f P).card : ℝ) * ε
      = 2 * ((S.filter fun P => ε < f P).card • (ε * (1 / 2))) := by rw [nsmul_eq_mul]; ring
    _ ≤ 2 * ∑ P ∈ S.filter (fun P => ε < f P), f P * Real.log (P : ℕ) := by
        gcongr
        exact Finset.card_nsmul_le_sum _ _ _ fun P hP =>
          mul_le_mul (Finset.mem_filter.1 hP).2.le (def_finite_exception_set.log_prime_at_least_half_prime_log_partition_bounds_2 P.2) (by norm_num) (hf P)
    _ ≤ 2 * T := by
        gcongr
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun P _ _ => mul_nonneg (hf P) (nonvanishing_log_representation P)).trans h

private theorem prime_near_power_bound {J : ℝ} {P : Nat.Primes}
    (hP : P ∈ primes_in_interval_multivariate_polynomial_homogeneous J) : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem main_approximation_implication_instance_multivariate_polynomial_homogeneous : approximation_implication_multivariate_polynomial_homogeneous := by
  intro hL A d n W j z hz hz'
  obtain ⟨y, option_condition, err, ⟨fin, approximation_step_frobenius_approximation_convergence⟩, sl⟩ := hL W j z hz hz'
  have hl := W.cubic_growth_dominance
  have ht := W.scale_log_at_least_20
  simp only [witness_data_multivariate_polynomial_homogeneous.witness_reciprocal_log, witness_data_multivariate_polynomial_homogeneous.expr_a_scale_weighted_power_sum, witness_data_multivariate_polynomial_homogeneous.expr_b_scale_weighted_power_sum,
    witness_data_multivariate_polynomial_homogeneous.witness_log_scale] at hz ⊢
  have j_squared_eq_neg_one : 0 < W.scale := by linarith [hl.j_lower_bound_2]
  have norm_nonneg_z : 0 ≤ z := by nlinarith
  have hκ : 0 ≤ sum_lo_sq_times W.scale W.witness_sieve_set_construction ∧ _ :=
    sum_bound_for_small_set (inv_sq_bounds W.good_set_exists.cubic_growth_dominance) W.good_set_exists.mem W.good_set_exists.card
  have hj : ((j : ℕ) : ℝ) + 1 ≤ Real.log W.scale := by
    have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    linarith [W.scale_log_lower_bound]
  have hH := key_polynomial_inequality_multivariate_polynomial_homogeneous ht hl.j_lower_bound_2 norm_nonneg_z hz' hκ.1 hκ.2 (Nat.cast_nonneg _) hj
    hl.growth_bound.2.2 hl.growth_bound_2 hl.h_growth_bound_4
  have hsum := large_weight_counting_bound (primes_in_interval_multivariate_polynomial_homogeneous W.scale) sl.sc9_nonneg
    (T := W.scale ^ 2) (ε := W.scale⁻¹ ^ 2)
    (by linarith [sl.height (primes_in_interval_multivariate_polynomial_homogeneous W.scale), d.depth_nonnegative fin])
  have h_vanishing_graded : (((primes_in_interval_multivariate_polynomial_homogeneous W.scale).filter fun P => W.scale⁻¹ ^ 2 < err P).card : ℝ) ≤
      2 * W.scale ^ 4 :=
    calc _ = (((primes_in_interval_multivariate_polynomial_homogeneous W.scale).filter fun P => W.scale⁻¹ ^ 2 < err P).card : ℝ) *
          W.scale⁻¹ ^ 2 * W.scale ^ 2 := by field_simp
      _ ≤ 2 * W.scale ^ 2 * W.scale ^ 2 := by gcongr
      _ = 2 * W.scale ^ 4 := by ring
  have ht_result : (((primes_in_interval_multivariate_polynomial_homogeneous W.scale).filter fun P : Nat.Primes => P.1 ∈ option_condition).card : ℝ) ≤
      option_condition.card := by
    exact_mod_cast Finset.card_le_card_of_injOn Subtype.val
      (fun P hP => (Finset.mem_filter.1 hP).2) Subtype.val_injective.injOn
  refine ⟨y, (primes_in_interval_multivariate_polynomial_homogeneous W.scale).filter fun P => P.1 ∈ option_condition ∨ W.scale⁻¹ ^ 2 < err P, fin, approximation_step_frobenius_approximation_convergence,
    ?_, ?_, ?_⟩
  · have h0 := sl.height ∅
    rw [Finset.sum_empty, add_zero] at h0
    convert h0 using 3
    ring
  · rw [Finset.filter_or]
    exact (Nat.cast_le.2 (Finset.card_union_le _ _)).trans
      (by push_cast; exact add_le_add (ht_result.trans sl.card_bound_2) h_vanishing_graded)
  · intro P hP theta_in_nonunits
    simp only [Finset.mem_filter, hP, true_and, not_or, not_lt] at theta_in_nonunits
    obtain ⟨h1, h2⟩ := prime_near_power_bound hP
    obtain ⟨E, hE, h_trunc_error_bound⟩ := exists_zmod_family_bound z ((P : ℕ) ^ n)
    have hat := (h_trunc_error_bound norm_nonneg_z).trans (exp_decay_bound_multivariate_polynomial_homogeneous hl.j_lower_bound_2 W.scale_log_lower_bound hz h2)
    exact ⟨E, ⟨hE, hat⟩, (sl.red P h1 h2 theta_in_nonunits.1 E hE hat).trans
      (polynomial_inequality_bound_multivariate_polynomial_homogeneous ht hl.b_lower_bound hl.h_growth_bound_4 (sl.sc9_nonneg P) theta_in_nonunits.2)⟩

end multivariate_polynomial_homogeneous
