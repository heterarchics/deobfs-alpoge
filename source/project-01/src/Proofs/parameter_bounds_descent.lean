import Proofs.sieve_bilinear_implication_chain

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions

private theorem parameter_lower_bounds_main_estimates_and_descent {n Q V U p r : ℕ} (hQ : 100 ≤ Q) (hV : 1 ≤ V) (hn : 0 < n)
    (hc : Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U) :
    10000 ≤ U ∧ V ≤ U ∧ Q ≤ U ∧ r + 1 ≤ U := by
  have h_q_plus_one_bound : 1 ≤ Q := by omega
  have hB : 0 < (p + 1) ^ n * (r + 1) ^ n := by positivity
  have hA : Q ^ 100 * V ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_right _ hB
  have lam_ge_hundred : 0 < Q ^ 100 := by positivity
  have dvr_unique : V ≤ Q ^ 100 * V := Nat.le_mul_of_pos_left _ lam_ge_hundred
  have bounded_section_degree : Q ^ 100 ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  have h_q_ge_100 : Q ≤ Q ^ 100 := le_self_pow h_q_plus_one_bound (by norm_num)
  have h2 : 100 ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hQ 2
  have h2' : Q ^ 2 ≤ Q ^ 100 := Nat.pow_le_pow_right h_q_plus_one_bound (by norm_num)
  have hr : r + 1 ≤ (r + 1) ^ n := le_self_pow (by omega) hn.ne'
  have h_ih_result_3 : (r + 1) ^ n ≤ (p + 1) ^ n * (r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
  have hAB : (p + 1) ^ n * (r + 1) ^ n ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  norm_num at h2
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem real_parameter_bounds {J u v x z : ℝ} (hu : 0 < u) (ratio_le_sum_cross : v ≤ u ^ 4) (left_kernel_of_one_minus_eps : 0 ≤ J)
    (hx : x ≤ z) (hz : z * u ^ 4 ≤ v * J) : x ≤ z ∧ z ≤ 2 * J ∧ z ≤ v * J / u ^ 4 := by
  have eta_in_interval : 0 < u ^ 4 := by positivity
  have h1 : z ≤ v * J / u ^ 4 := (le_div_iff₀ eta_in_interval).2 hz
  have h2 : v * J / u ^ 4 ≤ J := by
    rw [div_le_iff₀ eta_in_interval, mul_comm J]
    exact mul_le_mul_of_nonneg_right ratio_le_sum_cross left_kernel_of_one_minus_eps
  exact ⟨hx, by linarith, h1⟩

private theorem bound_z_prime_and_product {W u x z z' : ℝ} {p : ℕ} (hx : 0 ≤ x) (hp₁ : 4 * u ^ 4 ≤ 2 ^ p)
    (hp₂ : 2 ^ p ≤ 8 * u ^ 4) (xu4_le_z : 8 * x * u ^ 4 ≤ z) (h_witness_118 : z ≤ W)
    (hlo : z / 2 ^ p ≤ z') (hhi : z' ≤ z / 2 ^ p + 6 * x) :
    x ≤ z' ∧ z' * u ^ 4 ≤ W := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hap : z / 2 ^ p * 2 ^ p = z := div_mul_cancel₀ z h2p.ne'
  have norm_nonneg_z : 0 ≤ z := le_trans (by positivity) xu4_le_z
  have ha0 : 0 ≤ z / 2 ^ p := div_nonneg norm_nonneg_z h2p.le
  constructor
  · have h1 : x * 2 ^ p ≤ x * (8 * u ^ 4) := mul_le_mul_of_nonneg_left hp₂ hx
    have h2 : x * 2 ^ p ≤ z / 2 ^ p * 2 ^ p := by linarith
    have : x ≤ z / 2 ^ p := le_of_mul_le_mul_right h2 h2p
    linarith
  · have h1 : z / 2 ^ p * (4 * u ^ 4) ≤ z / 2 ^ p * 2 ^ p := mul_le_mul_of_nonneg_left hp₁ ha0
    have h2 : z' * u ^ 4 ≤ (z / 2 ^ p + 6 * x) * u ^ 4 :=
      mul_le_mul_of_nonneg_right hhi (by positivity)
    linarith

theorem condition_h_dyadic_partition_bound : condition_h_dyadic_partition_to_configuration_bound := by
  intro hL F _ _ n Q V U p j₀ J t G hP
  obtain ⟨hQ, hn, n_lt_q, hV, hUt⟩ := hP.q_lower_bound
  obtain ⟨hp₁, hp₂, -⟩ := hP.depth
  obtain ⟨left_kernel_of_one_minus_eps, -, -, -⟩ := hP.size
  obtain ⟨-, hKW, -⟩ := hP.level
  obtain ⟨hU, hVU, h_pow_le_2, ball_subset_3⟩ := parameter_lower_bounds_main_estimates_and_descent hQ (by omega) hn (hP.count G.r G.r_le)
  obtain ⟨hℓ, ell_r_le_ell_r⟩ := G.weight
  have hu : (10000 : ℝ) ≤ U := by exact_mod_cast hU
  have hu0 : (0 : ℝ) < U := by linarith
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have deriv_u_eq_one : (V : ℝ) ≤ U := by exact_mod_cast hVU
  have h_vol_lower_bound : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have norm_sq_eq_4 : (n : ℝ) ≤ U := by exact_mod_cast n_lt_q.trans h_pow_le_2
  have h_reduce : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast ball_subset_3
  have hP₁ : 4 * (U : ℝ) ^ 4 ≤ 2 ^ p := by exact_mod_cast hp₁
  have hP₂ : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hp₂
  have flat_subproperty_from_valuation_separation : (1 : ℝ) ≤ t := (one_le_pow₀ hu1).trans hUt
  have analytic_approx_2 : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ flat_subproperty_from_valuation_separation
  have hV4 : (V : ℝ) ≤ (U : ℝ) ^ 4 := deriv_u_eq_one.trans (le_self_pow₀ hu1 (by norm_num))
  have hK : 4 ≤ E.main_result_estimates.exponent_bound_formula_main_result_estimates n * 530 := by
    unfold E.main_result_estimates.exponent_bound_formula_main_result_estimates
    omega
  have conjecture_main_2 : t ^ 4 ≤ J := (pow_le_pow_right₀ flat_subproperty_from_valuation_separation hK).trans hKW
  have l_pos_pow5 : 100 * (U : ℝ) ^ 5 ≤ t :=
    calc 100 * (U : ℝ) ^ 5 ≤ U * (U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (U : ℝ) ^ 6 := by ring
      _ ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
      _ ≤ t := hUt
  have h_norm_sq_nonneg : t ≤ t ^ 2 := le_self_pow₀ flat_subproperty_from_valuation_separation (by norm_num)
  have equiv_invariance : 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ J :=
    calc 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ t ^ 2 * t ^ 2 :=
          mul_le_mul_of_nonneg_right (l_pos_pow5.trans h_norm_sq_nonneg) (sq_nonneg t)
      _ = t ^ 4 := by ring
      _ ≤ J := conjecture_main_2
  have j_squared_eq_neg_one : 0 ≤ J := le_trans (by positivity) equiv_invariance
  have h_mul_le_mul_6 : J ≤ V * J := le_mul_of_one_le_left j_squared_eq_neg_one (by linarith)
  have ut_sq_leq_u5t2 : (U : ℝ) * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hu1 (by norm_num)) (sq_nonneg t)
  have u_pow4_t2_le_u_pow5_t2 : (U : ℝ) ^ 4 * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu1 (by norm_num)) (sq_nonneg t)
  have h_nonneg_prod_4 : 0 ≤ (U : ℝ) ^ 4 * t ^ 2 := by positivity
  have hW : 8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J := by linarith
  have hstart : ∀ i ∈ Finset.range (G.r + 1),
      8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J - (G.ℓ + 4 * t ^ 2) * i ∧
        V * J - (G.ℓ + 4 * t ^ 2) * i ≤ V * J := by
    intro i hi
    have hi' : (i : ℝ) ≤ G.r := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hc0 : 0 ≤ G.ℓ + 4 * t ^ 2 := by positivity
    have h1 : (G.ℓ + 4 * t ^ 2) * i ≤ (G.ℓ + 4 * t ^ 2) * G.r :=
      mul_le_mul_of_nonneg_left hi' hc0
    have h2 : t ^ 2 * G.r ≤ t ^ 2 * U := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    have h3 : 0 ≤ (G.ℓ + 4 * t ^ 2) * i := by positivity
    constructor <;> nlinarith
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [grid_finite_set, Finset.mem_insert, Finset.mem_biUnion] at hz
    rcases hz with rfl | rfl | ⟨i, hi, hz'⟩
    · exact real_parameter_bounds hu0 hV4 j_squared_eq_neg_one le_rfl (by linarith)
    · exact real_parameter_bounds hu0 hV4 j_squared_eq_neg_one (by linarith) (by linarith)
    · obtain ⟨hlo, hhi⟩ := (hL (t ^ 2) p _ analytic_approx_2 (by linarith [hstart i hi])).2 z hz'
      obtain ⟨h1, h2⟩ := bound_z_prime_and_product (sq_nonneg t) hP₁ hP₂ (hstart i hi).1
        (hstart i hi).2 hlo hhi
      exact real_parameter_bounds hu0 hV4 j_squared_eq_neg_one h1 h2
  · have hcard : (grid_finite_set p G.r (V * J) G.ℓ t).card ≤ 2 + U * (8 * U ^ 4) := by
      unfold grid_finite_set
      refine (Finset.card_insert_le _ _).trans ?_
      refine (Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans ?_
      have hb := Finset.card_biUnion_le_card_mul (Finset.range (G.r + 1))
        (fun i : ℕ => auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset (t ^ 2) p (V * J - (G.ℓ + 4 * t ^ 2) * i)) (2 ^ p)
        fun i hi =>
        (hL (t ^ 2) p _ analytic_approx_2 (by linarith [hstart i hi])).1
      rw [Finset.card_range] at hb
      have hm : (G.r + 1) * 2 ^ p ≤ U * (8 * U ^ 4) := Nat.mul_le_mul ball_subset_3 hp₂
      omega
    have h_antidiag_card_bound : ((grid_finite_set p G.r (V * J) G.ℓ t).card : ℝ) ≤ 2 + U * (8 * (U : ℝ) ^ 4) := by
      exact_mod_cast hcard
    have H_product_rule : 100 * (n : ℝ) * (grid_finite_set p G.r (V * J) G.ℓ t).card ≤
        100 * U * (2 + U * (8 * (U : ℝ) ^ 4)) :=
      mul_le_mul (by linarith) h_antidiag_card_bound (Nat.cast_nonneg _) (by positivity)
    have reduction_coordinate_height_dichotomy : (U : ℝ) ≤ (U : ℝ) ^ 6 := le_self_pow₀ hu1 (by norm_num)
    have h7 : 1000 * (U : ℝ) ^ 6 ≤ (U : ℝ) ^ 7 :=
      calc 1000 * (U : ℝ) ^ 6 ≤ U * (U : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 7 := by ring
    have h_div_le_self : (U : ℝ) ^ 7 ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
    have height_of_triple_le_sum : t ≤ t ^ 3 := le_self_pow₀ flat_subproperty_from_valuation_separation (by norm_num)
    have e : 100 * (U : ℝ) * (2 + U * (8 * (U : ℝ) ^ 4)) = 200 * U + 800 * (U : ℝ) ^ 6 := by ring
    linarith

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
