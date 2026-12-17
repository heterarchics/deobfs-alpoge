module
public import Proofs.finite_measure_entropy
public import Proofs.entropy_pushforward_measure

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.log_sum_inequalities
open Finset Real
open scoped Classical

variable {Ω : Type}

theorem sum_pow_natAbs_bounded_by_geometric (s : Finset ℤ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    ∑ j ∈ s, r ^ j.natAbs ≤ 2 / (1 - r) := by
  have h_sum_bound_18 : ∀ t : Finset ℕ, ∑ n ∈ t, r ^ n ≤ 1 / (1 - r) := by
    intro t
    rw [one_div, ← tsum_geometric_of_lt_one h0 h1]
    exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum t fun n _ => pow_nonneg h0 n
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ t : Finset ℤ, (∀ j ∈ t, 0 ≤ j) ∨ (∀ j ∈ t, j < 0) →
      ∑ j ∈ t, r ^ j.natAbs ≤ 1 / (1 - r) := by
    intro t ht
    have hinj : ∀ x ∈ t, ∀ y ∈ t, x.natAbs = y.natAbs → x = y := by
      intro x hx y hy hxy
      rcases Int.natAbs_eq_natAbs_iff.1 hxy with h | h
      · exact h
      · rcases ht with ht | ht
        · have := ht x hx; have := ht y hy; omega
        · have := ht x hx; have := ht y hy; omega
    rw [← sum_image hinj]
    exact h_sum_bound_18 _
  rw [← sum_filter_add_sum_filter_not s (fun j => 0 ≤ j)]
  have h2 : (2 : ℝ) / (1 - r) = 1 / (1 - r) + 1 / (1 - r) := by ring
  rw [h2]
  refine add_le_add (valuation_bound_estimate_discriminant_solution_decomposition _ (Or.inl fun j hj => (mem_filter.1 hj).2)) (valuation_bound_estimate_discriminant_solution_decomposition _ (Or.inr fun j hj => ?_))
  exact lt_of_not_ge (mem_filter.1 hj).2

theorem neg_mul_log_inequality_log_sum_inequalities (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) : negMulLog p ≤ -p * Real.log q + (q - p) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [hq.le]
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at h
  have h' : p * (Real.log q - Real.log p) ≤ p * (q / p - 1) := mul_le_mul_of_nonneg_left h hp.le
  have hqp : p * (q / p - 1) = q - p := by field_simp
  rw [negMulLog]
  nlinarith [h', hqp]

theorem integral_of_integer_function_decomposition (μ : finitely_supported_weighted_measure Ω) (J : Ω → ℤ) (f : ℤ → ℝ) :
    μ.expected_value (fun ω => f (J ω)) = ∑ j ∈ μ.supp.image J, (μ.measure_of_event fun ω => J ω = j) * f j := by
  unfold finitely_supported_weighted_measure.expected_value finitely_supported_weighted_measure.measure_of_event
  rw [← sum_fiberwise_of_maps_to (g := J) (t := μ.supp.image J) fun ω hω => mem_image_of_mem J hω]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  refine sum_congr (by ext; simp) fun ω hω => ?_
  simp only [mem_filter] at hω
  simp only [hω.2]

theorem entropy_bound_via_log_absolute_value (μ : finitely_supported_weighted_measure Ω) (J : Ω → ℤ) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) :
    μ.entropy_of_map J ≤ 3 + Real.log (1 + μ.expected_value fun ω => |(J ω : ℝ)|) := by
  set M := μ.expected_value fun ω => |(J ω : ℝ)| with hM
  have omega1_relation : 0 ≤ M := sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (abs_nonneg _)
  set r : ℝ := (M + 1) / (M + 2) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; linarith
  set q : ℤ → ℝ := fun j => r ^ j.natAbs / (2 * (M + 2)) with hq
  have pos_power_term : ∀ j, 0 < q j := fun j => by positivity
  set s := μ.supp.image J
  set p : ℤ → ℝ := fun j => μ.measure_of_event fun ω => J ω = j with hp
  have hp0 : ∀ j, 0 ≤ p j := fun j => sum_nonneg fun ω _ => hμ.1 ω
  have he1 : μ.expected_value (fun _ => (1 : ℝ)) = 1 := by
    simp only [finitely_supported_weighted_measure.expected_value, mul_one]
    exact hμ.2
  have radical_sum : ∑ j ∈ s, p j = 1 := by
    rw [← he1, integral_of_integer_function_decomposition μ J (fun _ => 1)]
    simp only [mul_one]
    rfl
  have hq_bound_4 : ∑ j ∈ s, q j ≤ 1 := by
    rw [hq, ← sum_div, div_le_one (by positivity)]
    have := sum_pow_natAbs_bounded_by_geometric s hr0.le hr1
    have h1r : 1 - r = 1 / (M + 2) := by rw [hr]; field_simp; ring
    rw [h1r] at this
    calc ∑ j ∈ s, r ^ j.natAbs ≤ 2 / (1 / (M + 2)) := this
      _ = 2 * (M + 2) := by field_simp
  have h_log_inverse_eq : ∀ j, -Real.log (q j) = Real.log (2 * (M + 2)) + |(j : ℝ)| * Real.log (1 / r) := by
    intro j
    rw [hq]
    dsimp only
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, one_div, Real.log_inv,
      Nat.cast_natAbs, Int.cast_abs]
    ring
  have entropy_det_bound : μ.entropy_of_map J ≤ ∑ j ∈ s, p j * (-Real.log (q j)) := by
    rw [entropy_and_uniform_measure.entropy_finite_support_sum μ J (s := s) fun x hx => by simpa [s] using hx]
    calc ∑ j ∈ s, negMulLog (p j) ≤ ∑ j ∈ s, (-p j * Real.log (q j) + (q j - p j)) :=
          sum_le_sum fun j _ => neg_mul_log_inequality_log_sum_inequalities _ _ (hp0 j) (pos_power_term j)
      _ = ∑ j ∈ s, p j * (-Real.log (q j)) + (∑ j ∈ s, q j - ∑ j ∈ s, p j) := by
          rw [sum_add_distrib, sum_sub_distrib]
          congr 1
          exact sum_congr rfl fun j _ => by ring
      _ ≤ _ := by linarith
  have h_sieve_weight : ∑ j ∈ s, p j * (-Real.log (q j)) = Real.log (2 * (M + 2)) + M * Real.log (1 / r) := by
    simp only [h_log_inverse_eq, mul_add, sum_add_distrib, ← sum_mul, radical_sum, one_mul]
    congr 1
    rw [hM, integral_of_integer_function_decomposition μ J (fun j => |(j : ℝ)|), sum_mul]
    exact sum_congr rfl fun j _ => by ring
  have h_log_bound_6 : Real.log (1 / r) ≤ 1 / (M + 1) := by
    have : 1 / r = (M + 2) / (M + 1) := by rw [hr]; field_simp
    rw [this]
    have := Real.log_le_sub_one_of_pos (show 0 < (M + 2) / (M + 1) by positivity)
    have h' : (M + 2) / (M + 1) - 1 = 1 / (M + 1) := by field_simp; ring
    linarith
  have h_log_reciprocal : M * Real.log (1 / r) ≤ 1 := by
    calc M * Real.log (1 / r) ≤ M * (1 / (M + 1)) := mul_le_mul_of_nonneg_left h_log_bound_6 omega1_relation
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
  have h_log_two_nonneg : Real.log (2 * (M + 2)) ≤ 2 + Real.log (1 + M) := by
    have h4 : 2 * (M + 2) ≤ 4 * (1 + M) := by linarith
    have := Real.log_le_log (by positivity) h4
    have bounded_rational_projection_from_linear_map : Real.log (4 * (1 + M)) = Real.log 4 + Real.log (1 + M) :=
      Real.log_mul (by norm_num) (by positivity)
    have log_4_le_3 : Real.log 4 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / Real.exp 1 by positivity)
      rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at this
      have he : (2.7 : ℝ) < Real.exp 1 := by
        have := Real.exp_one_gt_d9; linarith
      have : 4 / Real.exp 1 < 4 / 2.7 := div_lt_div_of_pos_left (by norm_num) (by norm_num) he
      linarith
    linarith
  linarith [entropy_det_bound, h_sieve_weight]

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.log_sum_inequalities
