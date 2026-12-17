module
public import Proofs.galois_twist_approximation
public import Proofs.field_galois_weight_data
public import Proofs.field_isometry_surjection
public import Proofs.lattice_projection_approx
public import Proofs.arithmetic_progression_sum
public import Proofs.valuation_multiplicative_props
public import Proofs.continuous_lub_embedding
public import Proofs.projection_orth_decomp

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_dyadic_ratio_existence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

theorem dyadic_interval_existence_field_dyadic_ratio_existence {x : ℝ} (hx : 1 ≤ x) :
    ∃ K : ℕ, 1 ≤ K ∧ 4 * x < 2 ^ (K + 1) ∧ (2 : ℝ) ^ (K + 1) ≤ 8 * x := by
  obtain ⟨m, hm1, exponential_inverse_for_level_two⟩ := exists_nat_pow_near (show 1 ≤ 4 * x by linarith) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨m, ?_, exponential_inverse_for_level_two, ?_⟩
  · by_contra h
    push_neg at h
    rcases Nat.lt_one_iff.mp h with rfl
    norm_num at exponential_inverse_for_level_two
    linarith
  · rw [pow_succ]
    linarith

theorem log_bound_from_dyadic {x : ℝ} {K : ℕ} (h : (2 : ℝ) ^ (K + 1) ≤ 8 * x) :
    4 * ((K : ℝ) + 1) ≤ 6 * Real.log (8 * x) := by
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at h2
  push_cast at h2
  have hl := Real.log_two_gt_d9
  have transition_matrix_existence : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
  nlinarith

theorem ratio_bound_with_gap {x β C : ℝ} {s r t : ℕ} (hx : 0 < x) (hβ : 0 ≤ β) (hC : 6 * C ≤ x ^ r)
    (ht : t = s + 50 + r) : C * β * x ^ s / x ^ t ≤ β * (x ^ 50)⁻¹ / 6 := by
  subst ht
  rw [div_le_div_iff₀ (by positivity) (by norm_num), pow_add, pow_add]
  have scaled_lambda_le_2 : (x ^ 50)⁻¹ * x ^ 50 = 1 := inv_mul_cancel₀ (by positivity)
  have hbs : 0 ≤ β * x ^ s := by positivity
  calc C * β * x ^ s * 6 = β * x ^ s * (6 * C) := by ring
    _ ≤ β * x ^ s * x ^ r := mul_le_mul_of_nonneg_left hC hbs
    _ = β * (x ^ 50)⁻¹ * (x ^ s * x ^ 50 * x ^ r) := by
        rw [show β * (x ^ 50)⁻¹ * (x ^ s * x ^ 50 * x ^ r) = β * x ^ s * x ^ r * ((x ^ 50)⁻¹ * x ^ 50) by ring,
          scaled_lambda_le_2, mul_one]

theorem sum_of_ratios_bound {x β : ℝ} (hx : 100 ≤ x) (hβ : 0 ≤ β) :
    16 * β * x ^ 9 / x ^ 60 + 8 * β * x ^ 6 / x ^ 270 + 24 * β * x ^ 0 / x ^ 870 ≤ β * x ^ (-50 : ℤ) / 2 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have e1 := ratio_bound_with_gap (C := 16) (s := 9) (r := 1) (t := 60) hx0 hβ (by rw [pow_one]; linarith) rfl
  have e2 := ratio_bound_with_gap (C := 8) (s := 6) (r := 214) (t := 270) hx0 hβ
    (by have := le_self_pow₀ hx1 (show (214 : ℕ) ≠ 0 by norm_num); linarith) rfl
  have g_inverse_lipschitz := ratio_bound_with_gap (C := 24) (s := 0) (r := 820) (t := 870) hx0 hβ
    (by
      have h2 := pow_le_pow_right₀ hx1 (show 2 ≤ 820 by norm_num)
      nlinarith) rfl
  have hz : x ^ (-50 : ℤ) = (x ^ 50)⁻¹ := by rw [zpow_neg, zpow_ofNat]
  rw [hz]
  linarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem existence_of_good_indices_in_diophantine_approximation {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
    {N : ℕ} [NeZero N] {algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C)
    (linear_recurrence_and_polynomial_bounds : main_construction_data_field_galois_approximation signed_divisors ∅) (sieve_card_bound : w.full_approximation_property_field_sieve_construction c sc g) (hc : 1000 ≤ c) (r_val : ℝ) (hT : sc.T = r_val ^ 30)
    (h_hundred_le : 100 ≤ r_val) (hβ : r_val ^ 39 ≤ g.β) (log_beta_bound : Real.log g.β ≤ sc.T) (p : transcendental_witness L) (hP : (prime_ideal_degree p : ℝ) ≤ r_val) (h_key_result_3 : signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function = g.β)
    (z : w.W.M.F) (hz : field_surj_onto w.tomasking_structure z) (h_z_eq_neg_sum : p_adic_norm_formula z ≤ g.β * r_val ^ 3) (xs : ℕ → w.W.M.F)
    (hxs : ∀ u : ℕ, (u : ℝ) ≤ 8 * prime_ideal_degree p * g.β * sc.T ^ 2 →
      dist (((linear_recurrence_and_polynomial_bounds.k : ℝ≥0))⁻¹ • (linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing.box_sum_over_finite_set (((u : 𝓞 L) : L), 1)).is_rat_of) (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • xs u) ≤ g.β / sc.T ^ 9)
    (hxn : ∀ u, p_adic_norm_formula (xs u) ≤ r_val ^ 3) :
    ∃ u₀ u₁ : ℕ, u₀ % prime_ideal_degree p = 0 ∧ u₁ % prime_ideal_degree p = 1 ∧ (u₀ : ℝ) ≤ 8 * prime_ideal_degree p * g.β * sc.T ^ 2 ∧
      (u₁ : ℝ) ≤ 8 * prime_ideal_degree p * g.β * sc.T ^ 2 ∧
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (xs u₀) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one z) ≤ (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (xs u₁) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one z) +
        6 * Real.log (8 * g.β * sc.T ^ 2) * max signed_divisors.D₁ 0 / g.β + g.β * r_val ^ (-50 : ℤ) / 2 := by
  classical
  have hm : lift_sum_formula (w.W.M.Sub Unit) = 1 := (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).sub_unit_trivial
  have valuation_subring_integral : 0 < r_val := by linarith
  have analytic_approx_3 : (1 : ℝ) ≤ r_val := by linarith
  have upper_tail_sup_2 : r_val ≤ sc.T := by rw [hT]; exact le_self_pow₀ analytic_approx_3 (by norm_num)
  have h_indep_family_2 : (1 : ℝ) ≤ sc.T := analytic_approx_3.trans upper_tail_sup_2
  have beta_ne_zero : 0 < g.β := g.beta_pos_x
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ analytic_approx_3).trans hβ
  have imaginary_part_inequality : 1 ≤ g.β * sc.T ^ 2 := one_le_mul_of_one_le_of_one_le one_le_exp_beta (one_le_pow₀ h_indep_family_2)
  have ha0 : 0 < g.β * sc.T ^ 2 := by linarith
  obtain ⟨n, quadratic_form_real_part_nonnegativity, hnb, hnd⟩ := lattice_point_approximation.exists_lattice_point_near_projection_relative w.tomasking_structure p hz
    (a := (g.β * sc.T ^ 2).toNNReal) (by simpa using ha0)
  rw [Real.coe_toNNReal _ ha0.le] at hnb hnd
  set D := 4 * p_adic_norm_formula z ^ 2 / (g.β * sc.T ^ 2) with hd_def
  have h_norm_nonneg_2 : 0 ≤ p_adic_norm_formula z := dist_nonneg
  have hD0 : 0 ≤ D := by positivity
  have h_t_squared : sc.T ^ 2 = r_val ^ 60 := by rw [hT]; ring
  have hD : D ≤ 4 * g.β * r_val ^ 6 / r_val ^ 60 := by
    have hz2 : p_adic_norm_formula z ^ 2 ≤ (g.β * r_val ^ 3) ^ 2 := pow_le_pow_left₀ h_norm_nonneg_2 h_z_eq_neg_sum 2
    rw [hd_def, ← h_t_squared, div_le_div_iff₀ ha0 (by positivity)]
    have h4 : 4 * p_adic_norm_formula z ^ 2 * sc.T ^ 2 ≤ 4 * (g.β * r_val ^ 3) ^ 2 * sc.T ^ 2 := by gcongr
    linarith [h4, show 4 * (g.β * r_val ^ 3) ^ 2 * sc.T ^ 2 = 4 * g.β * r_val ^ 6 * (g.β * sc.T ^ 2) by ring]
  have rep_zero_witness : D ≤ g.β * r_val ^ 6 := by
    have h_div_le_self : (4 : ℝ) ≤ r_val ^ 60 := by
      have := le_self_pow₀ analytic_approx_3 (show (60 : ℕ) ≠ 0 by norm_num); linarith
    have : 4 * g.β * r_val ^ 6 / r_val ^ 60 ≤ g.β * r_val ^ 6 := by
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ g.β * r_val ^ 6 := by positivity
      nlinarith
    linarith
  have hno : dist n chain_of_boxes.o ≤ D + g.β * r_val ^ 3 := by
    have h1 := dist_triangle n ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one z) chain_of_boxes.o
    rw [(w.valuation_subring_from_prime_ideal_valuation_galois_descent p).dist_projection_to_origin_eq_norm z] at h1
    have h2 := step_function_structure_entropy_decomposition_determinant.le_R hm z
    linarith
  obtain ⟨K, hK1, hK2, h_one_le_pow⟩ := dyadic_interval_existence_field_dyadic_ratio_existence imaginary_part_inequality
  obtain ⟨ib, hib⟩ := additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms.p_adic_basis_index_existence (w.fromBlocks_2 p)
  have hPp : (prime_ideal_degree p).Prime := p.1.P.2
  have h_extra_24 : (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).T.scalar_map_padic_val_property (prime_ideal_degree p) := (w.fromBlocks_2 p).val_is_valuation
  obtain ⟨j₀, sieve_bound_2, j₁, hj₁, h_bundle_exists⟩ := additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms.exists_close_element_arithmetic_progression (w.valuation_subring_from_prime_ideal_valuation_galois_descent p) ib (fun S => hib Unit S) hPp h_extra_24
    hK1 n quadratic_form_real_part_nonnegativity hnb (by linarith) linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing 0 1
  have last_component_5 : ∀ u : ℕ, linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing.box_sum_over_finite_set ((((u : ℤ)) : L), 1) = linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing.box_sum_over_finite_set ((((u : 𝓞 L)) : L), 1) := by
    intro u
    rw [show (((u : ℤ)) : L) = (((u : 𝓞 L)) : L) by simp]
  have c0 : ((0 : ℤ) + (prime_ideal_degree p : ℤ) * (j₀ : ℤ)) = ((prime_ideal_degree p * j₀ : ℕ) : ℤ) := by push_cast; ring
  have c1 : ((1 : ℤ) + (prime_ideal_degree p : ℤ) * (j₁ : ℤ)) = ((1 + prime_ideal_degree p * j₁ : ℕ) : ℤ) := by push_cast; ring
  rw [c0, c1, last_component_5, last_component_5] at h_bundle_exists
  have h_t_2 : (2 : ℝ) ≤ prime_ideal_degree p := by exact_mod_cast hPp.two_le
  have house_pow_le_pow_house : (2 : ℝ) ^ (K + 1) = 4 * 2 ^ (K - 1) := by
    rw [show K + 1 = (K - 1) + 2 by omega, pow_add]; ring
  have h2K : (2 : ℝ) ^ (K - 1) ≤ 2 * (g.β * sc.T ^ 2) := by linarith
  have hPa : 0 ≤ (prime_ideal_degree p : ℝ) * (g.β * sc.T ^ 2) := by positivity
  have h_degree_lower_bound : 2 ≤ (prime_ideal_degree p : ℝ) * (g.β * sc.T ^ 2) := by nlinarith
  have hu0 : ((prime_ideal_degree p * j₀ : ℕ) : ℝ) ≤ 8 * prime_ideal_degree p * g.β * sc.T ^ 2 := by
    have hj : (j₀ : ℝ) + 1 ≤ 2 ^ (K - 1) := by exact_mod_cast Nat.lt_iff_add_one_le.mp sieve_bound_2
    have := mul_le_mul_of_nonneg_left (show (j₀ : ℝ) ≤ 2 * (g.β * sc.T ^ 2) by linarith)
      (show (0 : ℝ) ≤ prime_ideal_degree p by linarith)
    push_cast
    nlinarith
  have hu1 : ((1 + prime_ideal_degree p * j₁ : ℕ) : ℝ) ≤ 8 * prime_ideal_degree p * g.β * sc.T ^ 2 := by
    have hj : (j₁ : ℝ) + 1 ≤ 2 ^ (K - 1) := by exact_mod_cast Nat.lt_iff_add_one_le.mp hj₁
    have := mul_le_mul_of_nonneg_left (show (j₁ : ℝ) ≤ 2 * (g.β * sc.T ^ 2) by linarith)
      (show (0 : ℝ) ≤ prime_ideal_degree p by linarith)
    push_cast
    nlinarith
  have hk : (sc.T ^ 60 : ℝ) ≤ linear_recurrence_and_polynomial_bounds.k := by rw [linear_recurrence_and_polynomial_bounds.hk]; exact Nat.le_ceil _
  have transition_matrix_existence : (0 : ℝ) < linear_recurrence_and_polynomial_bounds.k := lt_of_lt_of_le (by positivity) hk
  have hbs : ∀ (ξ : ℝ≥0) (y : w.W.M.F) (m : (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X),
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (ξ • y) m = ξ * (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y m := by
    intro ξ y m
    simpa using (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b_scales_linearly ξ 0 y m
  have h_val_ideal : ∀ (y : w.W.M.F) (m : (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X), (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y.is_rat_of m = (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y m := by
    intro y m
    have h' := (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b_scales_linearly 1 (-y.step_mean) y m
    rw [one_smul, NNReal.coe_one, one_mul] at h'
    exact h'
  have hY : ∀ u : ℕ, (u : ℝ) ≤ 8 * prime_ideal_degree p * g.β * sc.T ^ 2 →
      dist (xs u) ((g.β.toNNReal)⁻¹ • (((linear_recurrence_and_polynomial_bounds.k : ℝ≥0))⁻¹ • (linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing.box_sum_over_finite_set (((u : 𝓞 L) : L), 1)).is_rat_of)) ≤
        (sc.T ^ 9)⁻¹ := by
    intro u hu
    have h1 := hxs u hu
    rw [h_key_result_3] at h1
    have hb' : g.β.toNNReal ≠ 0 := by simpa using beta_ne_zero
    have kernel_nonzero := beta_ne_zero.ne'
    rw [← inv_smul_smul₀ hb' (xs u), entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_eq_mul_dist_v2, dist_comm, NNReal.coe_inv,
      Real.coe_toNNReal _ beta_ne_zero.le]
    calc g.β⁻¹ * dist _ _ ≤ g.β⁻¹ * (g.β / sc.T ^ 9) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (sc.T ^ 9)⁻¹ := by field_simp
  have h_abs_le : ∀ u : ℕ,
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b ((g.β.toNNReal)⁻¹ • (((linear_recurrence_and_polynomial_bounds.k : ℝ≥0))⁻¹ • (linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing.box_sum_over_finite_set (((u : 𝓞 L) : L), 1)).is_rat_of)) n =
        g.β⁻¹ * ((linear_recurrence_and_polynomial_bounds.k : ℝ)⁻¹ * (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing.box_sum_over_finite_set (((u : 𝓞 L) : L), 1)) n) := by
    intro u
    rw [hbs, hbs, h_val_ideal, NNReal.coe_inv, Real.coe_toNNReal _ beta_ne_zero.le, NNReal.coe_inv, NNReal.coe_natCast]
  have hR : ∀ u : ℕ, |(w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (xs u) n - (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (xs u) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one z)| ≤
      2 * r_val ^ 3 * D := by
    intro u
    refine ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b_lipschitz_in_n_continuous_lub_embedding_3 (xs u) quadratic_form_real_part_nonnegativity (lattice_point_approximation.projection_kills_element _ z)).trans ?_
    have h3 := hxn u
    have hd := hnd
    gcongr
  have hL : ∀ u : ℕ, (u : ℝ) ≤ 8 * prime_ideal_degree p * g.β * sc.T ^ 2 →
      |(w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (xs u) n -
        (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b ((g.β.toNNReal)⁻¹ • (((linear_recurrence_and_polynomial_bounds.k : ℝ≥0))⁻¹ • (linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing.box_sum_over_finite_set (((u : 𝓞 L) : L), 1)).is_rat_of)) n| ≤
        2 * (sc.T ^ 9)⁻¹ * (D + g.β * r_val ^ 3) := by
    intro u hu
    refine ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b_lipschitz_in_y_continuous_lub_embedding_3 _ _ quadratic_form_real_part_nonnegativity).trans ?_
    have h3 := hY u hu
    gcongr
  have h_c_bound_2 : linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing.digit_weighted_with_piecewise_gamma ≤ (linear_recurrence_and_polynomial_bounds.k : ℝ) * max signed_divisors.D₁ 0 + linear_recurrence_and_polynomial_bounds.err := by
    have := mul_le_mul_of_nonneg_left (le_max_left signed_divisors.D₁ 0) transition_matrix_existence.le
    linarith [linear_recurrence_and_polynomial_bounds.minpoly_degree_le_dim]
  have log_eight_eq : 4 * ((K : ℝ) + 1) ≤ 6 * Real.log (8 * g.β * sc.T ^ 2) := by
    have := log_bound_from_dyadic h_one_le_pow
    rwa [← mul_assoc] at this
  have h_log_abs_norm : Real.log (8 * g.β * sc.T ^ 2) ≤ 4 * sc.T := by
    have z_sub_x_ne_zero : (0 : ℝ) < 8 * g.β := by positivity
    rw [Real.log_mul z_sub_x_ne_zero.ne' (by positivity), Real.log_mul (by norm_num) beta_ne_zero.ne', Real.log_pow]
    have not_dvd_eight := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)
    have h_lattice_le_t := Real.log_le_sub_one_of_pos (show (0 : ℝ) < sc.T by linarith)
    push_cast
    linarith
  have h_bound_22 : g.β⁻¹ * ((linear_recurrence_and_polynomial_bounds.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing.digit_weighted_with_piecewise_gamma)) ≤
      6 * Real.log (8 * g.β * sc.T ^ 2) * max signed_divisors.D₁ 0 / g.β + 24 * g.β * r_val ^ 0 / r_val ^ 870 := by
    have h_poly_coeff_nonneg : (0 : ℝ) ≤ 4 * ((K : ℝ) + 1) := by positivity
    have kernel_nonzero := beta_ne_zero.ne'
    have k_ne_m := transition_matrix_existence.ne'
    have mixed_sub : g.β⁻¹ * ((linear_recurrence_and_polynomial_bounds.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * linear_recurrence_and_polynomial_bounds.D.prime_power_vanishing.digit_weighted_with_piecewise_gamma)) ≤
        g.β⁻¹ * ((linear_recurrence_and_polynomial_bounds.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * ((linear_recurrence_and_polynomial_bounds.k : ℝ) * max signed_divisors.D₁ 0 + linear_recurrence_and_polynomial_bounds.err))) := by
      gcongr
    have matrix_inverse_approximation : g.β⁻¹ * ((linear_recurrence_and_polynomial_bounds.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * ((linear_recurrence_and_polynomial_bounds.k : ℝ) * max signed_divisors.D₁ 0 + linear_recurrence_and_polynomial_bounds.err))) =
        4 * ((K : ℝ) + 1) * max signed_divisors.D₁ 0 / g.β + 4 * ((K : ℝ) + 1) * linear_recurrence_and_polynomial_bounds.err / (g.β * linear_recurrence_and_polynomial_bounds.k) := by
      field_simp
    have step3 : 4 * ((K : ℝ) + 1) * max signed_divisors.D₁ 0 / g.β ≤ 6 * Real.log (8 * g.β * sc.T ^ 2) * max signed_divisors.D₁ 0 / g.β := by
      have := le_max_right signed_divisors.D₁ 0
      gcongr
    have step4 : 4 * ((K : ℝ) + 1) * linear_recurrence_and_polynomial_bounds.err / (g.β * linear_recurrence_and_polynomial_bounds.k) ≤ 24 * g.β * r_val ^ 0 / r_val ^ 870 := by
      have k_plus_one_bound : 4 * ((K : ℝ) + 1) ≤ 24 * sc.T := by linarith
      have hnum : 4 * ((K : ℝ) + 1) * linear_recurrence_and_polynomial_bounds.err ≤ (24 * sc.T) * (g.β ^ 2 * sc.T ^ 30) :=
        mul_le_mul k_plus_one_bound linear_recurrence_and_polynomial_bounds.bound_N_times_T_inv linear_recurrence_and_polynomial_bounds.sc9_nonneg (by positivity)
      have hden : g.β * sc.T ^ 60 ≤ g.β * linear_recurrence_and_polynomial_bounds.k := mul_le_mul_of_nonneg_left hk beta_ne_zero.le
      calc 4 * ((K : ℝ) + 1) * linear_recurrence_and_polynomial_bounds.err / (g.β * linear_recurrence_and_polynomial_bounds.k) ≤ (24 * sc.T) * (g.β ^ 2 * sc.T ^ 30) / (g.β * sc.T ^ 60) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 24 * g.β * r_val ^ 0 / r_val ^ 870 := by
            have log_lower_bound := valuation_subring_integral.ne'
            have h_pow_succ : sc.T ^ 30 = r_val ^ 900 := by rw [hT]; ring
            have antitone_bound : sc.T ^ 60 = r_val ^ 1800 := by rw [hT]; ring
            rw [h_pow_succ, antitone_bound, hT]
            field_simp
    linarith
  have fourier_parity : 4 * r_val ^ 3 * D ≤ 16 * g.β * r_val ^ 9 / r_val ^ 60 := by
    calc 4 * r_val ^ 3 * D ≤ 4 * r_val ^ 3 * (4 * g.β * r_val ^ 6 / r_val ^ 60) := by gcongr
      _ = 16 * g.β * r_val ^ 9 / r_val ^ 60 := by ring
  have implies_euclidean_plane : 4 * (sc.T ^ 9)⁻¹ * (D + g.β * r_val ^ 3) ≤ 8 * g.β * r_val ^ 6 / r_val ^ 270 := by
    have h_radical_pos : g.β * r_val ^ 3 ≤ g.β * r_val ^ 6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx_3 (by norm_num)) beta_ne_zero.le
    calc 4 * (sc.T ^ 9)⁻¹ * (D + g.β * r_val ^ 3) ≤ 4 * (sc.T ^ 9)⁻¹ * (2 * (g.β * r_val ^ 6)) := by
          gcongr
          linarith
      _ = 8 * g.β * r_val ^ 6 / r_val ^ 270 := by
          have h_sub_ne_zero : sc.T ^ 9 = r_val ^ 270 := by rw [hT]; ring
          rw [h_sub_ne_zero]; ring
  have h_sum_log_bound := sum_of_ratios_bound h_hundred_le beta_ne_zero.le
  refine ⟨prime_ideal_degree p * j₀, 1 + prime_ideal_degree p * j₁, Nat.mul_mod_right _ _, ?_, hu0, hu1, ?_⟩
  · rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hPp.one_lt
  · have height_zero_real := abs_le.mp (hR (prime_ideal_degree p * j₀))
    have r1 := abs_le.mp (hR (1 + prime_ideal_degree p * j₁))
    have p_adic_prime_nonzero := abs_le.mp (hL _ hu0)
    have l1 := abs_le.mp (hL _ hu1)
    have y0_in_domain_X := h_abs_le (prime_ideal_degree p * j₀)
    have one_le_y_x := h_abs_le (1 + prime_ideal_degree p * j₁)
    have theta_matrix_eq : (0 : ℝ) ≤ g.β⁻¹ := by positivity
    have hki : (0 : ℝ) ≤ (linear_recurrence_and_polynomial_bounds.k : ℝ)⁻¹ := by positivity
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_bundle_exists hki) theta_matrix_eq
    linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_dyadic_ratio_existence
