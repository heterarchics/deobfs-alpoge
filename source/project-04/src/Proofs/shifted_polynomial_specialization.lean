import Proofs.viscosity_solution_equiv
import Proofs.entire_function_polynomial
import Proofs.mv_poly_growth_and_diff
import Proofs.finite_difference_derivative

noncomputable section

open Metric Set Filter Topology

namespace bounded_height_framework.main_multivariable_approximation

open smooth_approximation_tools_2.liouville_polynomial_growth.liouville_multivariate smooth_approximation_tools_2.liouville_polynomial_growth.mv_polynomial_growth_differentiability
  smooth_approximation_tools_2.liouville_polynomial_growth.polynomial_derivative_finite_difference

variable {n : ℕ}

private def shifted_polynomial_coefficient_extraction (P : Polynomial (MvPolynomial (Fin n) ℂ)) (j : ℕ) : Polynomial (MvPolynomial (Fin n) ℂ) :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    if j < k then Polynomial.C (P.coeff k) * Polynomial.X ^ (k - 1 - j) else 0

private def evaluate_mvp_in_univariate (P : Polynomial (MvPolynomial (Fin n) ℂ)) (ξ : complex_vector_main_multivariable_approximation n) : Polynomial ℂ :=
  P.map (MvPolynomial.eval ξ)

private def root_sum_with_weights (Z : implicit_function_data_main_multivariable_approximation n) (b : Polynomial (MvPolynomial (Fin n) ℂ)) (h : complex_vector_main_multivariable_approximation n × ℂ → ℂ) (j : ℕ)
    (ξ : complex_vector_main_multivariable_approximation n) : ℂ :=
  ∑ r ∈ (evaluate_mvp_in_univariate Z.eqn ξ).roots.toFinset, h (ξ, r) * ring_hom_from_pq b (ξ, r) * ring_hom_from_pq (shifted_polynomial_coefficient_extraction Z.eqn j) (ξ, r)

private theorem shifted_eval_equals_coefficient_function (P : Polynomial (MvPolynomial (Fin n) ℂ)) (j : ℕ) (ξ : complex_vector_main_multivariable_approximation n) (r : ℂ) :
    ring_hom_from_pq (shifted_polynomial_coefficient_extraction P j) (ξ, r) = formal_derivative_coefficient_sum (evaluate_mvp_in_univariate P ξ) P.natDegree j r := by
  simp only [ring_hom_from_pq, shifted_polynomial_coefficient_extraction, formal_derivative_coefficient_sum, evaluate_mvp_in_univariate, Polynomial.eval₂_finsetSum, Polynomial.coeff_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

private theorem specialization_nat_degree_eq (Z : implicit_function_data_main_multivariable_approximation n) (ξ : complex_vector_main_multivariable_approximation n) :
    (evaluate_mvp_in_univariate Z.eqn ξ).natDegree = Z.eqn.natDegree :=
  Z.monic.natDegree_map _

private theorem specialization_nonzero (Z : implicit_function_data_main_multivariable_approximation n) (ξ : complex_vector_main_multivariable_approximation n) : evaluate_mvp_in_univariate Z.eqn ξ ≠ 0 :=
  (Z.monic.map _).ne_zero

private theorem root_pair_in_solution_set (Z : implicit_function_data_main_multivariable_approximation n) {ξ : complex_vector_main_multivariable_approximation n} {r : ℂ} (hξ : MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0)
    (hr : r ∈ (evaluate_mvp_in_univariate Z.eqn ξ).roots.toFinset) : (ξ, r) ∈ Z.cone_set := by
  refine ⟨?_, hξ⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (specialization_nonzero Z ξ), Polynomial.IsRoot.def] at hr
  simpa [ring_hom_from_pq, evaluate_mvp_in_univariate, Polynomial.eval_map] using hr

private theorem solution_set_component_is_root (Z : implicit_function_data_main_multivariable_approximation n) {p : complex_vector_main_multivariable_approximation n × ℂ} (hp : p ∈ Z.cone_set) :
    p.2 ∈ (evaluate_mvp_in_univariate Z.eqn p.1).roots.toFinset := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (specialization_nonzero Z p.1), Polynomial.IsRoot.def]
  simpa [ring_hom_from_pq, evaluate_mvp_in_univariate, Polynomial.eval_map] using hp.1

private theorem zero_of_eqn_sum_decomposition (Z : implicit_function_data_main_multivariable_approximation n) (a b : Polynomial (MvPolynomial (Fin n) ℂ))
    (hab : a * Z.eqn + b * Z.eqn.derivative = Polynomial.C Z.discriminant_bound_polynomial_coefficient_height_bounds) (h : complex_vector_main_multivariable_approximation n × ℂ → ℂ) (p : complex_vector_main_multivariable_approximation n × ℂ)
    (hp : p ∈ Z.cone_set) : ∑ j ∈ Finset.range Z.eqn.natDegree, root_sum_with_weights Z b h j p.1 * p.2 ^ j =
      MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds * h p := by
  have bounded_integral_power_and_root : (evaluate_mvp_in_univariate Z.eqn p.1).IsRoot p.2 := by
    have := solution_set_component_is_root Z hp
    rwa [Multiset.mem_toFinset, Polynomial.mem_roots (specialization_nonzero Z p.1)] at this
  have hb : ring_hom_from_pq b p * (evaluate_mvp_in_univariate Z.eqn p.1).derivative.eval p.2 = MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds := by
    have := congrArg (fun q => (q.map (MvPolynomial.eval p.1)).eval p.2) hab
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.map_C, Polynomial.eval_C, ← Polynomial.derivative_map] at this
    have h0 : (Z.eqn.map (MvPolynomial.eval p.1)).eval p.2 = 0 := bounded_integral_power_and_root
    rw [h0, mul_zero, zero_add] at this
    simpa [ring_hom_from_pq, evaluate_mvp_in_univariate, Polynomial.eval_map] using this
  have key := root_weighted_derivative_identity (specialization_nat_degree_eq Z p.1).le (specialization_nonzero Z p.1)
    (fun r => h (p.1, r) * ring_hom_from_pq b (p.1, r)) bounded_integral_power_and_root
  simp only [root_sum_with_weights, shifted_eval_equals_coefficient_function]
  rw [key, mul_assoc, Prod.mk.eta, hb, mul_comm]

private theorem cone_squared_norm_nonnegativity (ξ : complex_vector_main_multivariable_approximation n) : 0 ≤ squared_norm_sum_main_multivariable_approximation ξ :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem squared_norm_vector_upper_bound (ξ : complex_vector_main_multivariable_approximation n) : squared_norm_sum_main_multivariable_approximation ξ ≤ n * (1 + ‖ξ‖) ^ 2 := by
  have h1 : squared_norm_sum_main_multivariable_approximation ξ ≤ n * ‖ξ‖ ^ 2 := by
    unfold squared_norm_sum_main_multivariable_approximation
    calc ∑ i, ‖ξ i‖ ^ 2 ≤ ∑ _i : Fin n, ‖ξ‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm ξ i) 2
      _ = n * ‖ξ‖ ^ 2 := by simp
  have h2 : ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  calc squared_norm_sum_main_multivariable_approximation ξ ≤ n * ‖ξ‖ ^ 2 := h1
    _ ≤ n * (1 + ‖ξ‖) ^ 2 := by gcongr

private theorem root_norm_bound_and_analytic_extension (hS : root_continuation_monodromy) (Z : implicit_function_data_main_multivariable_approximation n) : ∃ a₀ : ℕ, ∀ p ∈ Z.cone_set,
    ‖p.2‖ ≤ (2 + squared_norm_sum_main_multivariable_approximation p.1) ^ a₀ ∧ ∃ t, Z.local_section (ball p.1 (Z.distance_p1X_2L a₀ p.1)) t ∧ t p.1 = p.2 := by
  obtain ⟨-, -, aeval_height_bound_height_valuation_bounds⟩ := hS n 0 0 Z Fin.elim0
  obtain ⟨a₀, ha₀⟩ := aeval_height_bound_height_valuation_bounds.exists
  refine ⟨a₀, fun p hp => ⟨(ha₀ p hp).2.1, ?_⟩⟩
  obtain ⟨t, ht, ht₀, -⟩ := (ha₀ p hp).2.2
  exact ⟨t, ht, ht₀⟩

private theorem polynomial_evaluation_growth_bound_main_multivariable_approximation (M : Polynomial (MvPolynomial (Fin n) ℂ)) (a₀ : ℕ) : ∃ (K : ℝ) (k : ℕ), 0 ≤ K ∧
    ∀ (ξ : complex_vector_main_multivariable_approximation n) (r : ℂ), ‖r‖ ≤ (2 + squared_norm_sum_main_multivariable_approximation ξ) ^ a₀ → ‖ring_hom_from_pq M (ξ, r)‖ ≤ K * (1 + ‖ξ‖) ^ k := by
  obtain ⟨C, k, hC⟩ := poly_of_mv_poly_growth M
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (by simpa using hC 0 0)
  refine ⟨C * (2 * (n + 2) ^ a₀) ^ k, k + 2 * a₀ * k, by positivity, fun ξ r hr => ?_⟩
  have hu : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have h2 : 2 + squared_norm_sum_main_multivariable_approximation ξ ≤ (n + 2) * (1 + ‖ξ‖) ^ 2 := by
    have := squared_norm_vector_upper_bound ξ
    nlinarith [one_le_pow₀ (n := 2) hu]
  have h3 : (2 + squared_norm_sum_main_multivariable_approximation ξ) ^ a₀ ≤ ((n + 2) * (1 + ‖ξ‖) ^ 2) ^ a₀ :=
    pow_le_pow_left₀ (by linarith [cone_squared_norm_nonnegativity ξ]) h2 a₀
  have h4 : 1 ≤ ((n + 2 : ℝ) * (1 + ‖ξ‖) ^ 2) ^ a₀ :=
    one_le_pow₀ (by nlinarith [one_le_pow₀ (n := 2) hu])
  have h5 : 1 + ‖r‖ ≤ 2 * (n + 2) ^ a₀ * (1 + ‖ξ‖) ^ (2 * a₀) := by
    rw [mul_pow, ← pow_mul] at h3 h4
    linarith
  calc ‖ring_hom_from_pq M (ξ, r)‖ ≤ C * (1 + ‖ξ‖) ^ k * (1 + ‖r‖) ^ k := hC ξ r
    _ ≤ C * (1 + ‖ξ‖) ^ k * (2 * (n + 2) ^ a₀ * (1 + ‖ξ‖) ^ (2 * a₀)) ^ k := by gcongr
    _ = C * (2 * (n + 2) ^ a₀) ^ k * (1 + ‖ξ‖) ^ (k + 2 * a₀ * k) := by
      rw [mul_pow, ← pow_mul, pow_add]; ring

private theorem coefficient_function_growth_bound (hS : root_continuation_monodromy) (Z : implicit_function_data_main_multivariable_approximation n) (b : Polynomial (MvPolynomial (Fin n) ℂ))
    (h : complex_vector_main_multivariable_approximation n × ℂ → ℂ) (hg : ∃ (B : ℝ) (a : ℕ), ∀ p ∈ Z.cone_set, ‖h p‖ ≤ B * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ a) (j : ℕ) :
    ∃ (K : ℝ) (k : ℕ), ∀ ξ, MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0 → ‖root_sum_with_weights Z b h j ξ‖ ≤ K * (1 + ‖ξ‖) ^ k := by
  obtain ⟨B, a, hB⟩ := hg
  obtain ⟨a₀, ha₀⟩ := root_norm_bound_and_analytic_extension hS Z
  obtain ⟨alg_closure, index_degree, h_growth_bound_8, log_approx_bound⟩ := polynomial_evaluation_growth_bound_main_multivariable_approximation b a₀
  obtain ⟨rho_lift_mul, real_inner_product_compatibility, h_growth_bound_5, h_rho_cond_2⟩ := polynomial_evaluation_growth_bound_main_multivariable_approximation (shifted_polynomial_coefficient_extraction Z.eqn j) a₀
  set L : ℝ := |B| * (n + 1) ^ a * alg_closure * rho_lift_mul
  refine ⟨Z.eqn.natDegree * L, 2 * a + index_degree + real_inner_product_compatibility, fun ξ hξ => ?_⟩
  have hu : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have log_height_bound : ∀ r ∈ (evaluate_mvp_in_univariate Z.eqn ξ).roots.toFinset,
      ‖h (ξ, r) * ring_hom_from_pq b (ξ, r) * ring_hom_from_pq (shifted_polynomial_coefficient_extraction Z.eqn j) (ξ, r)‖ ≤ L * (1 + ‖ξ‖) ^ (2 * a + index_degree + real_inner_product_compatibility) := by
    intro r hr
    have hp := root_pair_in_solution_set Z hξ hr
    have hr₀ : ‖r‖ ≤ (2 + squared_norm_sum_main_multivariable_approximation ξ) ^ a₀ := (ha₀ _ hp).1
    have hh : ‖h (ξ, r)‖ ≤ |B| * (n + 1) ^ a * (1 + ‖ξ‖) ^ (2 * a) := by
      have h1 : 1 + squared_norm_sum_main_multivariable_approximation ξ ≤ (n + 1) * (1 + ‖ξ‖) ^ 2 := by
        have := squared_norm_vector_upper_bound ξ
        nlinarith [one_le_pow₀ (n := 2) hu]
      calc ‖h (ξ, r)‖ ≤ B * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ a := hB _ hp
        _ ≤ |B| * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ a := by
          gcongr
          · exact pow_nonneg (by linarith [cone_squared_norm_nonnegativity ξ]) a
          · exact le_abs_self B
        _ ≤ |B| * ((n + 1) * (1 + ‖ξ‖) ^ 2) ^ a := by
          gcongr
          linarith [cone_squared_norm_nonnegativity ξ]
        _ = |B| * (n + 1) ^ a * (1 + ‖ξ‖) ^ (2 * a) := by rw [mul_pow, ← pow_mul]; ring
    rw [norm_mul, norm_mul]
    calc ‖h (ξ, r)‖ * ‖ring_hom_from_pq b (ξ, r)‖ * ‖ring_hom_from_pq (shifted_polynomial_coefficient_extraction Z.eqn j) (ξ, r)‖
        ≤ (|B| * (n + 1) ^ a * (1 + ‖ξ‖) ^ (2 * a)) * (alg_closure * (1 + ‖ξ‖) ^ index_degree) * (rho_lift_mul * (1 + ‖ξ‖) ^ real_inner_product_compatibility) := by
          gcongr
          · exact log_approx_bound ξ r hr₀
          · exact h_rho_cond_2 ξ r hr₀
      _ = L * (1 + ‖ξ‖) ^ (2 * a + index_degree + real_inner_product_compatibility) := by simp only [L, pow_add]; ring
  have hcard : ((evaluate_mvp_in_univariate Z.eqn ξ).roots.toFinset.card : ℝ) ≤ Z.eqn.natDegree := by
    have := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (evaluate_mvp_in_univariate Z.eqn ξ))
    rw [specialization_nat_degree_eq] at this
    exact_mod_cast this
  have hL : 0 ≤ L := by positivity
  calc ‖root_sum_with_weights Z b h j ξ‖ ≤ ∑ r ∈ (evaluate_mvp_in_univariate Z.eqn ξ).roots.toFinset,
        ‖h (ξ, r) * ring_hom_from_pq b (ξ, r) * ring_hom_from_pq (shifted_polynomial_coefficient_extraction Z.eqn j) (ξ, r)‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ (evaluate_mvp_in_univariate Z.eqn ξ).roots.toFinset, L * (1 + ‖ξ‖) ^ (2 * a + index_degree + real_inner_product_compatibility) := Finset.sum_le_sum log_height_bound
    _ = (evaluate_mvp_in_univariate Z.eqn ξ).roots.toFinset.card * (L * (1 + ‖ξ‖) ^ (2 * a + index_degree + real_inner_product_compatibility)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Z.eqn.natDegree * (L * (1 + ‖ξ‖) ^ (2 * a + index_degree + real_inner_product_compatibility)) := by gcongr
    _ = Z.eqn.natDegree * L * (1 + ‖ξ‖) ^ (2 * a + index_degree + real_inner_product_compatibility) := by ring

private theorem specialization_separable (Z : implicit_function_data_main_multivariable_approximation n) {ξ : complex_vector_main_multivariable_approximation n} (hξ : MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0) :
    (evaluate_mvp_in_univariate Z.eqn ξ).Separable := by
  obtain ⟨a, b, hab⟩ := Z.bezout_identity_for_norm_derivative
  have height_invariance_under_field_embedding := congrArg (Polynomial.map (MvPolynomial.eval ξ)) hab
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map] at height_invariance_under_field_embedding
  unfold Polynomial.Separable IsCoprime
  refine ⟨Polynomial.C (MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds)⁻¹ * a.map (MvPolynomial.eval ξ),
    Polynomial.C (MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds)⁻¹ * b.map (MvPolynomial.eval ξ), ?_⟩
  calc Polynomial.C (MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds)⁻¹ * a.map (MvPolynomial.eval ξ) * evaluate_mvp_in_univariate Z.eqn ξ +
        Polynomial.C (MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds)⁻¹ * b.map (MvPolynomial.eval ξ) *
          Polynomial.derivative (evaluate_mvp_in_univariate Z.eqn ξ)
      = Polynomial.C (MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds)⁻¹ * (a.map (MvPolynomial.eval ξ) * evaluate_mvp_in_univariate Z.eqn ξ +
          b.map (MvPolynomial.eval ξ) * Polynomial.derivative (evaluate_mvp_in_univariate Z.eqn ξ)) := by ring
    _ = Polynomial.C (MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds)⁻¹ * Polynomial.C (MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds) := by
      rw [evaluate_mvp_in_univariate, height_invariance_under_field_embedding]
    _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hξ, Polynomial.C_1]

private theorem coefficient_function_differentiable (hS : root_continuation_monodromy) (Z : implicit_function_data_main_multivariable_approximation n) (b : Polynomial (MvPolynomial (Fin n) ℂ))
    (h : complex_vector_main_multivariable_approximation n × ℂ → ℂ) (hh : Z.compatible_with_branches h) (j : ℕ) (poly_family : complex_vector_main_multivariable_approximation n) (hξ : MvPolynomial.eval poly_family Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0) :
    DifferentiableAt ℂ (root_sum_with_weights Z b h j) poly_family := by
  obtain ⟨a₀, ha₀⟩ := root_norm_bound_and_analytic_extension hS Z
  obtain ⟨R, hR⟩ : ∃ R, R = (evaluate_mvp_in_univariate Z.eqn poly_family).roots.toFinset := ⟨_, rfl⟩
  obtain ⟨ρ, h_rho_def_3⟩ : ∃ ρ, ρ = Z.distance_p1X_2L a₀ poly_family := ⟨_, rfl⟩
  have hρ : 0 < ρ := by
    have h1 : 0 < ‖MvPolynomial.eval poly_family Z.discriminant_bound_polynomial_coefficient_height_bounds‖ := norm_pos_iff.2 hξ
    have h2 : 0 < 2 + squared_norm_sum_main_multivariable_approximation poly_family := by linarith [cone_squared_norm_nonnegativity poly_family]
    rw [h_rho_def_3, implicit_function_data_main_multivariable_approximation.distance_p1X_2L]
    positivity
  have hcard : R.card = Z.eqn.natDegree := by
    rw [hR, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (specialization_separable Z hξ)),
      IsAlgClosed.card_roots_eq_natDegree, specialization_nat_degree_eq]
  have hex : ∀ r : R, ∃ t, Z.local_section (ball poly_family ρ) t ∧ t poly_family = r := fun r => by
    obtain ⟨t, h1, h2⟩ := (ha₀ (poly_family, r.1) (root_pair_in_solution_set Z hξ (hR ▸ r.2))).2
    exact ⟨t, h_rho_def_3 ▸ h1, h2⟩
  choose t ht ht₀ using hex
  have hcont : ∀ r, ContinuousAt (t r) poly_family := fun r =>
    ((ht r).2.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).continuousAt
  have kernel_nonzero : ∀ᶠ ξ in 𝓝 poly_family, ∀ r r' : R, r ≠ r' → t r ξ ≠ t r' ξ := by
    refine Filter.eventually_all.2 fun r => Filter.eventually_all.2 fun r' => ?_
    by_cases h_r_le_r_prime : r = r'
    · exact Filter.Eventually.of_forall fun _ h' => absurd h_r_le_r_prime h'
    · have : t r poly_family ≠ t r' poly_family := by
        rw [ht₀, ht₀]; exact fun e => h_r_le_r_prime (Subtype.ext e)
      exact ((hcont r).sub (hcont r')).eventually_ne (sub_ne_zero.2 this) |>.mono
        fun _ h' _ e => h' (sub_eq_zero.2 e)
  have hball : ∀ᶠ ξ in 𝓝 poly_family, ξ ∈ ball poly_family ρ := isOpen_ball.mem_nhds (mem_ball_self hρ)
  have heq : root_sum_with_weights Z b h j =ᶠ[𝓝 poly_family] fun ξ => ∑ r : R,
      h (ξ, t r ξ) * ring_hom_from_pq b (ξ, t r ξ) * ring_hom_from_pq (shifted_polynomial_coefficient_extraction Z.eqn j) (ξ, t r ξ) := by
    filter_upwards [kernel_nonzero, hball] with ξ h_contradiction tail_in_ball
    have hinj : Function.Injective fun r : R => t r ξ := fun r r' e => by
      by_contra h_r_le_r_prime; exact h_contradiction r r' h_r_le_r_prime e
    have hsub : Finset.univ.image (fun r : R => t r ξ) ⊆ (evaluate_mvp_in_univariate Z.eqn ξ).roots.toFinset := by
      intro s hs
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hs
      have hp : (ξ, t r ξ) ∈ Z.cone_set := (ht r).2.2 ξ tail_in_ball
      show t r ξ ∈ (evaluate_mvp_in_univariate Z.eqn ξ).roots.toFinset
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (specialization_nonzero Z ξ), Polynomial.IsRoot.def]
      simpa [ring_hom_from_pq, evaluate_mvp_in_univariate, Polynomial.eval_map] using hp.1
    have h_set_eq_singleton : Finset.univ.image (fun r : R => t r ξ) = (evaluate_mvp_in_univariate Z.eqn ξ).roots.toFinset := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe, hcard]
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (specialization_nat_degree_eq Z ξ).le)
    unfold root_sum_with_weights
    rw [← h_set_eq_singleton, Finset.sum_image fun r _ r' _ e => hinj e]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  refine DifferentiableAt.fun_sum fun r _ => ?_
  have htd : DifferentiableAt ℂ (t r) poly_family := (ht r).2.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  have h_div_case : DifferentiableAt ℂ (fun ξ => h (ξ, t r ξ)) poly_family :=
    (hh _ _ (ht r)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  exact (h_div_case.mul (poly_of_mv_poly_differentiable_at b htd)).mul (poly_of_mv_poly_differentiable_at _ htd)

private theorem discriminant_times_f_differentiable (f : complex_vector_main_multivariable_approximation n → ℂ) (D : MvPolynomial (Fin n) ℂ)
    (hd : ∀ ξ, MvPolynomial.eval ξ D ≠ 0 → DifferentiableAt ℂ f ξ) (K : ℝ) (k : ℕ)
    (hK : ∀ ξ, MvPolynomial.eval ξ D ≠ 0 → ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ k) :
    Differentiable ℂ fun ξ => MvPolynomial.eval ξ D ^ 2 * f ξ := by
  intro poly_family
  have hu := multivariate_polynomial_differentiable D
  by_cases h₀ : MvPolynomial.eval poly_family D = 0
  · have hball : ∀ᶠ ξ in 𝓝 poly_family, ‖MvPolynomial.eval ξ D * f ξ‖ ≤
        (|K| * (2 + ‖poly_family‖) ^ k) * ‖MvPolynomial.eval ξ D‖ := by
      filter_upwards [Metric.ball_mem_nhds poly_family one_pos] with ξ hξ
      by_cases h_aeval_eq_4 : MvPolynomial.eval ξ D = 0
      · simp [h_aeval_eq_4]
      · rw [norm_mul, mul_comm]
        gcongr
        have hle : ‖ξ‖ ≤ ‖poly_family‖ + 1 := by
          have := norm_le_norm_add_norm_sub' ξ poly_family
          rw [mem_ball, dist_eq_norm] at hξ
          linarith
        calc ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ k := hK ξ h_aeval_eq_4
          _ ≤ |K| * (1 + ‖ξ‖) ^ k := by gcongr; exact le_abs_self K
          _ ≤ |K| * (2 + ‖poly_family‖) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k) (abs_nonneg K)
    have h_gaussian_2 : (fun ξ => MvPolynomial.eval ξ D * f ξ) =O[𝓝 poly_family] fun ξ => MvPolynomial.eval ξ D :=
      Asymptotics.IsBigO.of_bound _ hball
    have ht : Tendsto (fun ξ => MvPolynomial.eval ξ D) (𝓝 poly_family) (𝓝 0) := by
      simpa [h₀] using (hu poly_family).continuousAt.tendsto
    have ho₁ : (fun ξ => MvPolynomial.eval ξ D) =o[𝓝 poly_family] fun _ => (1 : ℝ) :=
      (Asymptotics.isLittleO_one_iff ℝ).2 ht
    have deriv_pair : (fun ξ => MvPolynomial.eval ξ D) =O[𝓝 poly_family] fun ξ => ‖ξ - poly_family‖ := by
      simpa [h₀] using (hu poly_family).hasFDerivAt.isBigO_sub.norm_right
    have log_bound : (fun ξ => MvPolynomial.eval ξ D ^ 2 * f ξ) =o[𝓝 poly_family] fun ξ => ‖ξ - poly_family‖ * 1 :=
      (deriv_pair.mul_isLittleO (h_gaussian_2.trans_isLittleO ho₁)).congr_left fun ξ => by ring
    have hfd : HasFDerivAt (fun ξ => MvPolynomial.eval ξ D ^ 2 * f ξ) (0 : complex_vector_main_multivariable_approximation n →L[ℂ] ℂ) poly_family := by
      rw [hasFDerivAt_iff_isLittleO]
      simp only [h₀, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
        zero_apply]
      have h₂ : (fun ξ : complex_vector_main_multivariable_approximation n => ‖ξ - poly_family‖ * 1) =O[𝓝 poly_family] fun ξ => ξ - poly_family := by
        simpa using (Asymptotics.isBigO_refl (fun ξ : complex_vector_main_multivariable_approximation n => ξ - poly_family) (𝓝 poly_family)).norm_left
      simpa using log_bound.trans_isBigO h₂
    exact hfd.differentiableAt
  · exact ((hu poly_family).pow 2).mul (hd poly_family h₀)

private theorem discriminant_times_f_growth_bound (f : complex_vector_main_multivariable_approximation n → ℂ) (D : MvPolynomial (Fin n) ℂ) (K : ℝ) (k : ℕ)
    (hK : ∀ ξ, MvPolynomial.eval ξ D ≠ 0 → ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ k) :
    ∃ (K' : ℝ) (k' : ℕ), ∀ ξ, ‖MvPolynomial.eval ξ D ^ 2 * f ξ‖ ≤ K' * (1 + ‖ξ‖) ^ k' := by
  obtain ⟨C, m, hC⟩ := mv_poly_eval_growth_bound_discriminant_height_main D
  refine ⟨C ^ 2 * |K|, 2 * m + k, fun ξ => ?_⟩
  have h1 : 0 ≤ 1 + ‖ξ‖ := by positivity
  by_cases hξ : MvPolynomial.eval ξ D = 0
  · simp only [hξ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, norm_zero]
    positivity
  · rw [norm_mul, norm_pow]
    have hf : ‖f ξ‖ ≤ |K| * (1 + ‖ξ‖) ^ k := (hK ξ hξ).trans (by gcongr; exact le_abs_self K)
    have hD : ‖MvPolynomial.eval ξ D‖ ^ 2 ≤ (C * (1 + ‖ξ‖) ^ m) ^ 2 := by
      gcongr
      exact hC ξ
    calc ‖MvPolynomial.eval ξ D‖ ^ 2 * ‖f ξ‖ ≤ (C * (1 + ‖ξ‖) ^ m) ^ 2 * (|K| * (1 + ‖ξ‖) ^ k) := by
          gcongr
      _ = C ^ 2 * |K| * (1 + ‖ξ‖) ^ (2 * m + k) := by ring

theorem main_result_main_multivariable_approximation : liouville_polynomial_growth := by
  intro _ hS n Z
  obtain ⟨a, b, hab⟩ := Z.bezout_identity_for_norm_derivative
  refine ⟨3, fun h hh hg => ?_⟩
  have key : ∀ j, ∃ M : MvPolynomial (Fin n) ℂ, ∀ ξ,
      MvPolynomial.eval ξ M = MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds ^ 2 * root_sum_with_weights Z b h j ξ := by
    intro j
    obtain ⟨K, k, hK⟩ := coefficient_function_growth_bound hS Z b h hg j
    obtain ⟨K', k', hK'⟩ := discriminant_times_f_growth_bound _ Z.discriminant_bound_polynomial_coefficient_height_bounds K k hK
    exact growing_poly_implies_mvpolynomial _
      (discriminant_times_f_differentiable _ Z.discriminant_bound_polynomial_coefficient_height_bounds (coefficient_function_differentiable hS Z b h hh j) K k hK) K' k' hK'
  choose M hM using key
  refine ⟨∑ j ∈ Finset.range Z.eqn.natDegree, Polynomial.C (M j) * Polynomial.X ^ j, ?_, ?_⟩
  · have hd := Z.degree_pos
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := Z.eqn.natDegree - 1) ?_) (by omega)
    intro j hj
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by simp at hj; omega)
  · intro p hp
    have := zero_of_eqn_sum_decomposition Z a b hab h p hp
    simp only [ring_hom_from_pq, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, hM]
    calc ∑ j ∈ Finset.range Z.eqn.natDegree, MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ 2 * root_sum_with_weights Z b h j p.1 * p.2 ^ j
        = MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ 2 *
            ∑ j ∈ Finset.range Z.eqn.natDegree, root_sum_with_weights Z b h j p.1 * p.2 ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [this]; ring

end bounded_height_framework.main_multivariable_approximation
