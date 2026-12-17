import Proofs.viscosity_solution_equiv
import Proofs.implicit_function_theorem
import Proofs.polynomial_growth_lipschitz
import Proofs.asymptotic_power_bounds

noncomputable section

open Metric Set Filter Topology

namespace bounded_height_framework.main_multivariable_approximation
open polynomial_growth_lipschitz

variable {n : ℕ}

private theorem cone_squared_norm_nonnegativity (ξ : complex_vector_main_multivariable_approximation n) : 0 ≤ squared_norm_sum_main_multivariable_approximation ξ := Finset.sum_nonneg fun _ _ => by positivity

private theorem norm_le_two_plus_height (ξ : complex_vector_main_multivariable_approximation n) : 1 + ‖ξ‖ ≤ 2 + squared_norm_sum_main_multivariable_approximation ξ := by
  have h0 := cone_squared_norm_nonnegativity ξ
  have h : ‖ξ‖ ≤ 1 + squared_norm_sum_main_multivariable_approximation ξ := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
    have h1 : ‖ξ i‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation ξ :=
      Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
    nlinarith [norm_nonneg (ξ i)]
  linarith

private theorem two_le_two_plus_height (ξ : complex_vector_main_multivariable_approximation n) : 2 ≤ 2 + squared_norm_sum_main_multivariable_approximation ξ := by
  linarith [cone_squared_norm_nonnegativity ξ]

private theorem power_monotone_bound {C C' x u : ℝ} {D D' : ℕ} (hC : 0 ≤ C) (intro_hypothesis_7 : C ≤ C') (hx : 1 ≤ x)
    (hxu : x ≤ u) (hD : D ≤ D') : C * x ^ D ≤ C' * u ^ D' :=
  mul_le_mul intro_hypothesis_7 ((pow_le_pow_left₀ (by linarith) hxu D).trans (pow_le_pow_right₀ (by linarith) hD))
    (by positivity) (hC.trans intro_hypothesis_7)

private theorem aeval_c_eq (c : MvPolynomial (Fin n) ℂ) (q : complex_vector_main_multivariable_approximation n × ℂ) :
    ring_hom_from_pq (Polynomial.C c) q = MvPolynomial.eval q.1 c := Polynomial.eval₂_C _ _

private theorem product_norm_max_formula (x y : complex_vector_main_multivariable_approximation n) (s t : ℂ) : ‖(x, s) - (y, t)‖ = max ‖x - y‖ ‖s - t‖ := by
  rw [Prod.mk_sub_mk, Prod.norm_def]

private theorem polynomial_evaluation_local_lipschitz_bound {ι : Type} [Fintype ι] (Q : ι → Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (bounded_degree_nonvanishing : ℝ) (hensel_lift_main : ℕ), 1 ≤ bounded_degree_nonvanishing ∧ ∀ i (p₀ q q' : complex_vector_main_multivariable_approximation n × ℂ), ‖q - p₀‖ ≤ 1 → ‖q' - p₀‖ ≤ 1 →
      ‖ring_hom_from_pq (Q i) p₀‖ ≤ bounded_degree_nonvanishing * (1 + ‖p₀‖) ^ hensel_lift_main ∧
      ‖ring_hom_from_pq (Q i) q - ring_hom_from_pq (Q i) q'‖ ≤ bounded_degree_nonvanishing * (1 + ‖p₀‖) ^ hensel_lift_main * ‖q - q'‖ := by
  choose C D hC homogeneous_poly_eval_bound_galois_valuation_analytic_structure using fun i => poly_eval2_is_lipschitz (Q i)
  choose C' D' hC' hloc using fun i => (poly_eval2_is_lipschitz (Q i)).growth_bound_local_lipschitz
  have hsum : 0 ≤ ∑ i, (C i + C' i) := Finset.sum_nonneg fun i _ => add_nonneg (hC i) (hC' i)
  refine ⟨∑ i, (C i + C' i) + 1, ∑ i, (D i + D' i), by linarith, fun i p₀ q q' hq hq' => ⟨?_, ?_⟩⟩
  · have h_coeff_bound_5 : C i ≤ ∑ j, (C j + C' j) + 1 := by
      have := Finset.single_le_sum (f := fun j => C j + C' j) (fun j _ => add_nonneg (hC j) (hC' j))
        (Finset.mem_univ i)
      linarith [hC' i]
    have d_is_integral : D i ≤ ∑ j, (D j + D' j) := by
      have := Finset.single_le_sum (f := fun j => D j + D' j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    exact ((homogeneous_poly_eval_bound_galois_valuation_analytic_structure i p₀ p₀).1).trans
      (power_monotone_bound (hC i) h_coeff_bound_5 (by linarith [norm_nonneg p₀]) le_rfl d_is_integral)
  · have h_coeff_bound_5 : C' i ≤ ∑ j, (C j + C' j) + 1 := by
      have := Finset.single_le_sum (f := fun j => C j + C' j) (fun j _ => add_nonneg (hC j) (hC' j))
        (Finset.mem_univ i)
      linarith [hC i]
    have d_is_integral : D' i ≤ ∑ j, (D j + D' j) := by
      have := Finset.single_le_sum (f := fun j => D j + D' j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    exact (hloc i p₀ q q' hq hq').trans (mul_le_mul_of_nonneg_right
      (power_monotone_bound (hC' i) h_coeff_bound_5 (by linarith [norm_nonneg p₀]) le_rfl d_is_integral) (norm_nonneg _))

private theorem existence_polynomial_bound_on_set (Z : implicit_function_data_main_multivariable_approximation n) : ∃ (C : ℝ) (D : ℕ), ∀ p ∈ Z.cone_set,
    ‖MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ≤ C * (2 + squared_norm_sum_main_multivariable_approximation p.1) ^ D ∧ ‖p.2‖ ≤ C * (2 + squared_norm_sum_main_multivariable_approximation p.1) ^ D := by
  obtain ⟨C₁, D₁, hC₁, h₁⟩ := mv_polynomial_eval_is_lipschitz Z.discriminant_bound_polynomial_coefficient_height_bounds
  obtain ⟨C₂, D₂, hC₂, h₂⟩ := monic_poly_root_growth_bound_polynomial_growth_lipschitz Z.eqn Z.monic
  refine ⟨C₁ + C₂, D₁ + D₂, fun p hp => ⟨?_, ?_⟩⟩
  · exact (h₁ p.1 p.1).1.trans (power_monotone_bound hC₁ (by linarith) (by linarith [norm_nonneg p.1])
      (norm_le_two_plus_height p.1) (by omega))
  · exact (h₂ p.1 p.2 hp.1).trans (power_monotone_bound hC₂ (by linarith) (by linarith [norm_nonneg p.1])
      (norm_le_two_plus_height p.1) (by omega))

private theorem division_difference_bound (σ σ' D₀ D₁ : ℂ) (h₀ : D₀ ≠ 0) (h₁ : D₁ ≠ 0) :
    ‖σ' / D₁ - σ / D₀‖ ≤ ‖σ' - σ‖ / ‖D₁‖ + ‖σ‖ * ‖D₀ - D₁‖ / (‖D₀‖ * ‖D₁‖) := by
  have : σ' / D₁ - σ / D₀ = (σ' - σ) / D₁ + σ * (D₀ - D₁) / (D₀ * D₁) := by field_simp; ring
  rw [this]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_div, norm_div, norm_mul, norm_mul]

private theorem algebraic_inequality_bound_main_multivariable_approximation {M r τ ε δ δ' a b c : ℝ} (e : ℕ) (hM : 1 ≤ M) (hr : 0 ≤ r) (hε : 0 < ε)
    (epsilon_minus_one_mem : ε ≤ 1) (hδ : δ = ε * M) (h_delta_prime_bound : δ / 2 ≤ δ') (hτ : τ * ε ≤ 2 * M * r)
    (v_le_bound_expr : 2 ^ (e + 4) * M ^ 2 * r ≤ ε ^ (2 * e + 2))
    (ha0 : 0 ≤ a) (ha : a ≤ M * (r + τ)) (hb : b ≤ M) (hc0 : 0 ≤ c) (hc : c ≤ M * r) :
    a / δ' ^ e + b * c / (δ ^ e * δ' ^ e) ≤ 1 / 2 := by
  set P := M ^ 2 * r * 2 ^ e with hP
  have hP0 : 0 ≤ P := by positivity
  have h_integral_bound_3 : 16 * P ≤ ε ^ (2 * e + 2) := by
    have : (2 : ℝ) ^ (e + 4) * M ^ 2 * r = 16 * P := by rw [hP, pow_add]; norm_num; ring
    linarith
  have hq : 0 < ε / 2 := by positivity
  have epsilon_le_eps_mul : ε ≤ ε * M := by nlinarith
  have h_eps_le : ε / 2 ≤ δ' := by rw [hδ] at h_delta_prime_bound; linarith
  have h_eps_le_delta : ε ≤ δ := by rw [hδ]; exact epsilon_le_eps_mul
  have hE : 0 < ε ^ (2 * e + 2) := by positivity
  have one_le_dim : ε ^ (2 * e + 2) ≤ ε ^ (e + 1) := pow_le_pow_of_le_one hε.le epsilon_minus_one_mem (by omega)
  have hpow2 : ε ^ (2 * e + 2) ≤ ε ^ (2 * e) := pow_le_pow_of_le_one hε.le epsilon_minus_one_mem (by omega)
  have mul_bound_2 : a * ε ≤ 3 * M ^ 2 * r := by
    have h1 : a * ε ≤ M * r * ε + M * (τ * ε) := by nlinarith
    have h2 : M * r * ε ≤ M * r := mul_le_of_le_one_right (by positivity) epsilon_minus_one_mem
    have h3 : M * (τ * ε) ≤ M * (2 * M * r) := mul_le_mul_of_nonneg_left hτ (by linarith)
    have h4 : M * r ≤ M ^ 2 * r := by nlinarith
    nlinarith
  have t1 : a / δ' ^ e ≤ 3 * P / ε ^ (2 * e + 2) := by
    have h1 : a / δ' ^ e ≤ a / (ε / 2) ^ e :=
      div_le_div_of_nonneg_left ha0 (by positivity) (pow_le_pow_left₀ hq.le h_eps_le e)
    have h2 : a / (ε / 2) ^ e = a * ε * 2 ^ e / ε ^ (e + 1) := by
      rw [div_pow, pow_succ]; field_simp
    rw [h2] at h1
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) hE]
    calc a * ε * 2 ^ e * ε ^ (2 * e + 2) ≤ 3 * M ^ 2 * r * 2 ^ e * ε ^ (e + 1) := by
          have := mul_le_mul_of_nonneg_right mul_bound_2 (by positivity : (0 : ℝ) ≤ 2 ^ e)
          exact mul_le_mul this one_le_dim hE.le (by positivity)
      _ = 3 * P * ε ^ (e + 1) := by rw [hP]; ring
  have t2 : b * c / (δ ^ e * δ' ^ e) ≤ P / ε ^ (2 * e + 2) := by
    have hden : ε ^ (2 * e) / 2 ^ e ≤ δ ^ e * δ' ^ e := by
      have : ε ^ (2 * e) / 2 ^ e = ε ^ e * (ε / 2) ^ e := by rw [div_pow, two_mul, pow_add]; ring
      rw [this]
      exact mul_le_mul (pow_le_pow_left₀ hε.le h_eps_le_delta e) (pow_le_pow_left₀ hq.le h_eps_le e) (by positivity)
        (pow_nonneg (hε.le.trans h_eps_le_delta) e)
    have hbc : b * c ≤ M ^ 2 * r := by
      have : b * c ≤ M * c := mul_le_mul_of_nonneg_right hb hc0
      nlinarith
    have h1 : b * c / (δ ^ e * δ' ^ e) ≤ M ^ 2 * r / (ε ^ (2 * e) / 2 ^ e) :=
      div_le_div₀ (by positivity) hbc (by positivity) hden
    have h2 : M ^ 2 * r / (ε ^ (2 * e) / 2 ^ e) = P / ε ^ (2 * e) := by
      rw [hP]; field_simp
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_left hP0 hE hpow2)
  have : 3 * P / ε ^ (2 * e + 2) + P / ε ^ (2 * e + 2) ≤ 1 / 2 := by
    rw [← add_div, div_le_iff₀ hE]; linarith
  linarith

private theorem zero_set_nonempty (Z : implicit_function_data_main_multivariable_approximation n) : Z.cone_set.Nonempty := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : complex_vector_main_multivariable_approximation n, MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0 := by
    by_contra h
    push Not at h
    exact Z.period_pair_discriminant_nonzero (MvPolynomial.funext fun ξ => by simpa using h ξ)
  have hmonic : (Z.eqn.map (MvPolynomial.eval ξ)).Monic := Z.monic.map _
  have total_coeff_degree : (Z.eqn.map (MvPolynomial.eval ξ)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, Z.monic.natDegree_map]
    exact_mod_cast Z.degree_pos.ne'
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root _ total_coeff_degree
  refine ⟨(ξ, s), ?_, hξ⟩
  simpa [ring_hom_from_pq, Polynomial.eval_map] using hs


private theorem local_root_existence_and_uniqueness_main_multivariable_approximation (Z : implicit_function_data_main_multivariable_approximation n) (N e : ℕ) (S : Fin N → Polynomial (MvPolynomial (Fin n) ℂ))
    {poly_family : complex_vector_main_multivariable_approximation n} {s₀ : ℂ} (hp : (poly_family, s₀) ∈ Z.cone_set) {r M ε : ℝ} (hr : 0 < r) (hM1 : 1 ≤ M)
    (hε0 : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1) (h_delta_bound_5 : ‖MvPolynomial.eval poly_family Z.discriminant_bound_polynomial_coefficient_height_bounds‖ = ε * M)
    (h_eps_le_norm : ε ≤ ‖ring_hom_from_pq Z.eqn.derivative (poly_family, s₀)‖)
    (v_le_bound_expr : 2 ^ (e + 4) * M ^ 2 * r ≤ ε ^ (2 * e + 2))
    (scaled_basis_function : ∀ q q' : complex_vector_main_multivariable_approximation n × ℂ, ‖q - (poly_family, s₀)‖ ≤ 1 → ‖q' - (poly_family, s₀)‖ ≤ 1 →
      ‖ring_hom_from_pq Z.eqn q - ring_hom_from_pq Z.eqn q'‖ ≤ M * ‖q - q'‖)
    (h_nearby_bound : ∀ q q' : complex_vector_main_multivariable_approximation n × ℂ, ‖q - (poly_family, s₀)‖ ≤ 1 → ‖q' - (poly_family, s₀)‖ ≤ 1 →
      ‖ring_hom_from_pq Z.eqn.derivative q - ring_hom_from_pq Z.eqn.derivative q'‖ ≤ M * ‖q - q'‖)
    (h_norm_bound_20 : ∀ q q' : complex_vector_main_multivariable_approximation n × ℂ, ‖q - (poly_family, s₀)‖ ≤ 1 → ‖q' - (poly_family, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.discriminant_bound_polynomial_coefficient_height_bounds - MvPolynomial.eval q'.1 Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ≤ M * ‖q - q'‖)
    (h_lipschitz : ∀ q q' : complex_vector_main_multivariable_approximation n × ℂ, ‖q - (poly_family, s₀)‖ ≤ 1 → ‖q' - (poly_family, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e - MvPolynomial.eval q'.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e‖ ≤ M * ‖q - q'‖)
    (weight_function_for_triple : ∀ i, ∀ q q' : complex_vector_main_multivariable_approximation n × ℂ, ‖q - (poly_family, s₀)‖ ≤ 1 → ‖q' - (poly_family, s₀)‖ ≤ 1 →
      ‖ring_hom_from_pq (S i) q - ring_hom_from_pq (S i) q'‖ ≤ M * ‖q - q'‖)
    (shift_preserves_span_pair : ∀ i, ‖ring_hom_from_pq (S i) (poly_family, s₀)‖ ≤ M) :
    ∃ t : complex_vector_main_multivariable_approximation n → ℂ, ∃ ρ > 0, (Z.local_section (ball poly_family r) t ∧ t poly_family = s₀ ∧
        ∀ ξ ∈ ball poly_family r, ‖MvPolynomial.eval poly_family Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ≤ 2 * ‖MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ∧
          ‖Z.ratio_def S e (ξ, t ξ) - Z.ratio_def S e (poly_family, s₀)‖ ≤ 1 / 2) ∧
        ∀ ξ ∈ ball poly_family r, ∀ s : ℂ, ‖s - s₀‖ ≤ ρ → ring_hom_from_pq Z.eqn (ξ, s) = 0 → s = t ξ := by
  have hp1 : ring_hom_from_pq Z.eqn (poly_family, s₀) = 0 := hp.1
  have omega1_relation : 0 < M := by linarith
  have homogeneous_component_id : ‖(poly_family, s₀) - (poly_family, s₀)‖ ≤ 1 := by simp
  set δ := ‖MvPolynomial.eval poly_family Z.discriminant_bound_polynomial_coefficient_height_bounds‖ with h_delta_def
  have h_delta_nonneg : 0 < δ := norm_pos_iff.mpr hp.2
  set lam := ring_hom_from_pq Z.eqn.derivative (poly_family, s₀) with h_lam_def
  have h_lam_nonneg : lam ≠ 0 := by
    intro h; rw [h, norm_zero] at h_eps_le_norm; linarith
  have pow_k_eq_16 : 16 * (M ^ 2 * r) ≤ ε ^ 2 := by
    have h2_applied : (16 : ℝ) ≤ 2 ^ (e + 4) := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (e + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : ε ^ (2 * e + 2) ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le epsilon_minus_one_mem (by omega)
    nlinarith [mul_le_mul_of_nonneg_right h2_applied (mul_pos (pow_pos omega1_relation 2) hr).le]
  have h_eps_sq_eq_one : ε ^ 2 ≤ ε := by nlinarith
  have h_mr_le_16m2r : 4 * (M * r) ≤ 16 * (M ^ 2 * r) := by
    have h1 : M * r * 1 ≤ M * r * M := mul_le_mul_of_nonneg_left hM1 (mul_pos omega1_relation hr).le
    have h2 : 0 ≤ M ^ 2 * r := (mul_pos (pow_pos omega1_relation 2) hr).le
    nlinarith
  have h_bound_2mr : 2 * M * r ≤ ε := by nlinarith
  set ρ := ε / (4 * M) with rho_def
  have h_delta_bound_4 : 0 < ρ := div_pos hε0 (by linarith)
  have h_exp_ineq : r ≤ ρ := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have rho_cont_diff : ρ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h_bound_60 : M * ρ ≤ ‖lam‖ / 2 := by
    have : M * ρ = ε / 4 := by rw [rho_def]; field_simp
    linarith
  have homogeneous_poly_deriv_at_zero : ∀ x ∈ ball poly_family r, ∀ s ∈ closedBall s₀ ρ,
      ‖ring_hom_from_pq Z.eqn.derivative (x, s) - lam‖ ≤ ‖lam‖ / 2 := by
    intro x hx s hs
    rw [mem_ball_iff_norm] at hx; rw [mem_closedBall_iff_norm] at hs
    have hd : ‖(x, s) - (poly_family, s₀)‖ ≤ ρ := by rw [product_norm_max_formula]; exact max_le (by linarith) hs
    calc _ ≤ M * ‖(x, s) - (poly_family, s₀)‖ := h_nearby_bound _ _ (hd.trans rho_cont_diff) homogeneous_component_id
      _ ≤ M * ρ := mul_le_mul_of_nonneg_left hd omega1_relation.le
      _ ≤ _ := h_bound_60
  have h_lift_preserves_pair : ∀ x y : complex_vector_main_multivariable_approximation n, ∀ s : ℂ, ‖(x, s) - (y, s)‖ = ‖x - y‖ := by
    intro x y s; rw [product_norm_max_formula, sub_self, norm_zero]; exact max_eq_left (norm_nonneg _)
  have h_nonzero_6 : ∀ x ∈ ball poly_family r, ‖ring_hom_from_pq Z.eqn (x, s₀)‖ ≤ M * r := by
    intro x hx
    rw [mem_ball_iff_norm] at hx
    have := scaled_basis_function (x, s₀) (poly_family, s₀) (by rw [h_lift_preserves_pair]; linarith) homogeneous_component_id
    rw [hp1, sub_zero, h_lift_preserves_pair] at this
    exact this.trans (mul_le_mul_of_nonneg_left hx.le omega1_relation.le)
  have hstart : ∀ x ∈ ball poly_family r, 2 * ‖ring_hom_from_pq Z.eqn (x, s₀)‖ < ‖lam‖ * ρ := by
    intro x hx
    have h1 := mul_le_mul_of_nonneg_right (h_nonzero_6 x hx) (by linarith : (0 : ℝ) ≤ 8 * M)
    rw [rho_def, mul_div_assoc', lt_div_iff₀ (by linarith)]
    have h3 : 8 * M * (M * r) ≤ ε ^ 2 / 2 := by
      have : 8 * M * (M * r) = (16 * (M ^ 2 * r)) / 2 := by ring
      rw [this]; linarith
    have h4 : ε ^ 2 ≤ ‖lam‖ * ε := by rw [sq]; exact mul_le_mul_of_nonneg_right h_eps_le_norm hε0.le
    have h5 : 0 < ε ^ 2 := pow_pos hε0 2
    have reduction_coordinate_height_dichotomy : 2 * ‖ring_hom_from_pq Z.eqn (x, s₀)‖ * (4 * M) = ‖ring_hom_from_pq Z.eqn (x, s₀)‖ * (8 * M) := by ring
    have h7 : M * r * (8 * M) = 8 * M * (M * r) := by ring
    linarith
  have hlip : ∀ x ∈ ball poly_family r, ∀ y ∈ ball poly_family r, ∀ s ∈ closedBall s₀ ρ,
      ‖ring_hom_from_pq Z.eqn (x, s) - ring_hom_from_pq Z.eqn (y, s)‖ ≤ M * ‖x - y‖ := by
    intro x hx y hy s hs
    rw [mem_ball_iff_norm] at hx hy; rw [mem_closedBall_iff_norm] at hs
    have h1 : ‖(x, s) - (poly_family, s₀)‖ ≤ 1 := by rw [product_norm_max_formula]; exact max_le (by linarith) (by linarith)
    have h2 : ‖(y, s) - (poly_family, s₀)‖ ≤ 1 := by rw [product_norm_max_formula]; exact max_le (by linarith) (by linarith)
    have := scaled_basis_function _ _ h1 h2
    rwa [h_lift_preserves_pair] at this
  obtain ⟨t, htd, ht⟩ := implicit_function_theorem_2.implicit_function_theorem (F := fun q : complex_vector_main_multivariable_approximation n × ℂ => ring_hom_from_pq Z.eqn q)
    (F' := fun q => ring_hom_from_pq Z.eqn.derivative q) (poly_eval2_differentiable_polynomial_growth_lipschitz Z.eqn)
    (fun x s => poly_eval2_has_deriv Z.eqn x s) h_lam_nonneg homogeneous_poly_deriv_at_zero hstart hlip
  have height_of_finite_family_nonneg : t poly_family = s₀ := ((ht poly_family (mem_ball_self hr)).2.2 s₀ (mem_closedBall_self h_delta_bound_4.le) hp1).symm
  have cone_delta_ne_zero : ∀ ξ ∈ ball poly_family r, δ ≤ 2 * ‖MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds‖ := by
    intro ξ hξ
    rw [mem_ball_iff_norm] at hξ
    have h : ‖MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds - MvPolynomial.eval poly_family Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ≤ M * ‖(ξ, s₀) - (poly_family, s₀)‖ :=
      h_norm_bound_20 (ξ, s₀) (poly_family, s₀) (by rw [h_lift_preserves_pair]; linarith) homogeneous_component_id
    rw [h_lift_preserves_pair] at h
    have h2 := norm_sub_norm_le (MvPolynomial.eval poly_family Z.discriminant_bound_polynomial_coefficient_height_bounds) (MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds)
    rw [norm_sub_rev] at h2
    have h3 : M * ‖ξ - poly_family‖ ≤ M * r := mul_le_mul_of_nonneg_left hξ.le omega1_relation.le
    have h4 : M * r ≤ δ / 2 := by
      have : ε ≤ ε * M := le_mul_of_one_le_right hε0.le hM1
      rw [h_delta_bound_5]; linarith
    linarith
  have threshold_bound_2 : Z.local_section (ball poly_family r) t := by
    refine ⟨isOpen_ball, htd, fun ξ hξ => ⟨(ht ξ hξ).1, ?_⟩⟩
    have := cone_delta_ne_zero ξ hξ
    intro h0; rw [h0, norm_zero, mul_zero] at this; linarith
  refine ⟨t, ρ, h_delta_bound_4, ⟨threshold_bound_2, height_of_finite_family_nonneg, fun ξ hξ => ⟨cone_delta_ne_zero ξ hξ, ?_⟩⟩,
    fun ξ hξ s hs hs0 => (ht ξ hξ).2.2 s (mem_closedBall_iff_norm.2 hs) hs0⟩
  have neg_varpi_le_xi := mem_ball_iff_norm.1 hξ
  have product_valuation_bound_relation_valuation_construction := (ht ξ hξ).2.1
  have hτ : ‖t ξ - s₀‖ * ε ≤ 2 * M * r := by
    have h1 := h_nonzero_6 ξ hξ
    have : ‖t ξ - s₀‖ * ε ≤ ‖t ξ - s₀‖ * ‖lam‖ := mul_le_mul_of_nonneg_left h_eps_le_norm (norm_nonneg _)
    linarith
  have hτ1 : ‖t ξ - s₀‖ ≤ 1 := by
    have : ‖t ξ - s₀‖ * ε ≤ 1 * ε := by linarith
    exact le_of_mul_le_mul_right this hε0
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  simp only [Pi.sub_apply, implicit_function_data_main_multivariable_approximation.ratio_def]
  have h_eventually_2 : MvPolynomial.eval poly_family Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e ≠ 0 := pow_ne_zero _ hp.2
  have obtain_extra : MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e ≠ 0 := pow_ne_zero _ (threshold_bound_2.2.2 ξ hξ).2
  refine (division_difference_bound _ _ _ _ h_eventually_2 obtain_extra).trans ?_
  rw [norm_pow, norm_pow]
  have hd : ‖(ξ, t ξ) - (poly_family, s₀)‖ ≤ r + ‖t ξ - s₀‖ := by
    rw [product_norm_max_formula]; exact max_le (by linarith [norm_nonneg (t ξ - s₀)]) (by linarith)
  have box_extension_bound : ‖(ξ, t ξ) - (poly_family, s₀)‖ ≤ 1 := by
    rw [product_norm_max_formula]; exact max_le (by linarith) hτ1
  have ha := (weight_function_for_triple i (ξ, t ξ) (poly_family, s₀) box_extension_bound homogeneous_component_id).trans (mul_le_mul_of_nonneg_left hd omega1_relation.le)
  have hc : ‖MvPolynomial.eval poly_family Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e - MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e‖ ≤ M * r := by
    have h : ‖MvPolynomial.eval poly_family Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e - MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e‖ ≤
        M * ‖(poly_family, s₀) - (ξ, s₀)‖ := h_lipschitz (poly_family, s₀) (ξ, s₀) homogeneous_component_id (by rw [h_lift_preserves_pair]; linarith)
    rw [h_lift_preserves_pair, norm_sub_rev poly_family ξ] at h
    exact h.trans (mul_le_mul_of_nonneg_left neg_varpi_le_xi.le omega1_relation.le)
  exact algebraic_inequality_bound_main_multivariable_approximation e hM1 hr.le hε0 epsilon_minus_one_mem h_delta_bound_5 (by linarith [cone_delta_ne_zero ξ hξ]) hτ v_le_bound_expr (norm_nonneg _) ha (shift_preserves_span_pair i)
    (norm_nonneg _) hc


private theorem uniform_local_root_existence (Z : implicit_function_data_main_multivariable_approximation n) (N e : ℕ) (S : Fin N → Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (C : ℝ) (D K : ℕ), 0 < C ∧ 1 ≤ K ∧ ∀ p ∈ Z.cone_set, ∀ r : ℝ, 0 < r →
      r ≤ ‖MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ^ K / (C * (2 + squared_norm_sum_main_multivariable_approximation p.1) ^ D) →
      ∃ t : complex_vector_main_multivariable_approximation n → ℂ, ∃ ρ > 0, (Z.local_section (ball p.1 r) t ∧ t p.1 = p.2 ∧
        ∀ ξ ∈ ball p.1 r, ‖MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ≤ 2 * ‖MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ∧
          ‖Z.ratio_def S e (ξ, t ξ) - Z.ratio_def S e p‖ ≤ 1 / 2) ∧
        ∀ ξ ∈ ball p.1 r, ∀ s : ℂ, ‖s - p.2‖ ≤ ρ → ring_hom_from_pq Z.eqn (ξ, s) = 0 → s = t ξ := by
  obtain ⟨A, B, hAB⟩ := Z.bezout_identity_for_norm_derivative
  obtain ⟨bounded_degree_nonvanishing, hensel_lift_main, index_membership, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := polynomial_evaluation_local_lipschitz_bound
    (Sum.elim S ![Z.eqn, Z.eqn.derivative, Polynomial.C Z.discriminant_bound_polynomial_coefficient_height_bounds, Polynomial.C (Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e), B])
  obtain ⟨analytic_stratification_jets, derivation_on_ideal_derivation_extension_algebraic, cramer_rule_det, bounded_integral_power_and_root⟩ := monic_poly_root_growth_bound_polynomial_growth_lipschitz Z.eqn Z.monic
  have h_c_nonneg : 0 < bounded_degree_nonvanishing := by linarith
  refine ⟨2 ^ (e + 4) * (bounded_degree_nonvanishing * (2 + analytic_stratification_jets) ^ hensel_lift_main) ^ (2 * e + 4), (derivation_on_ideal_derivation_extension_algebraic + 1) * hensel_lift_main * (2 * e + 4), 2 * e + 2,
    mul_pos (by positivity) (pow_pos (mul_pos h_c_nonneg (pow_pos (by linarith) _)) _), by omega, ?_⟩
  rintro ⟨poly_family, s₀⟩ hp r hr r_le_bound
  dsimp only at r_le_bound ⊢
  have hp1 : ring_hom_from_pq Z.eqn (poly_family, s₀) = 0 := hp.1
  have hu : 2 ≤ 2 + squared_norm_sum_main_multivariable_approximation poly_family := two_le_two_plus_height poly_family
  set u := 2 + squared_norm_sum_main_multivariable_approximation poly_family with h_u_exists_2
  set W := 1 + ‖(poly_family, s₀)‖ with h_weight_def
  have implies_sum_bounds : 1 ≤ W := by linarith [norm_nonneg (poly_family, s₀)]
  have h_unique : W ≤ (2 + analytic_stratification_jets) * u ^ (derivation_on_ideal_derivation_extension_algebraic + 1) := by
    have h1 : ‖(poly_family, s₀)‖ ≤ ‖poly_family‖ + ‖s₀‖ := by
      rw [Prod.norm_def]; exact max_le (by linarith [norm_nonneg s₀]) (by linarith [norm_nonneg poly_family])
    have h2 : 1 + ‖poly_family‖ ≤ u := norm_le_two_plus_height poly_family
    have h3 : ‖s₀‖ ≤ analytic_stratification_jets * u ^ derivation_on_ideal_derivation_extension_algebraic :=
      (bounded_integral_power_and_root poly_family s₀ hp1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 derivation_on_ideal_derivation_extension_algebraic) cramer_rule_det)
    have h4 : u ≤ u ^ (derivation_on_ideal_derivation_extension_algebraic + 1) := by
      calc u = u ^ 1 := (pow_one u).symm
        _ ≤ u ^ (derivation_on_ideal_derivation_extension_algebraic + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have h5 : analytic_stratification_jets * u ^ derivation_on_ideal_derivation_extension_algebraic ≤ analytic_stratification_jets * u ^ (derivation_on_ideal_derivation_extension_algebraic + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) cramer_rule_det
    have reduction_coordinate_height_dichotomy : 0 ≤ u ^ (derivation_on_ideal_derivation_extension_algebraic + 1) := by positivity
    nlinarith
  set M := bounded_degree_nonvanishing * W ^ hensel_lift_main with h_def_6
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le index_membership (one_le_pow₀ implies_sum_bounds)
  have omega1_relation : 0 < M := by linarith
  have h_mul_vec_zero : 2 ^ (e + 4) * M ^ (2 * e + 4) ≤
      2 ^ (e + 4) * (bounded_degree_nonvanishing * (2 + analytic_stratification_jets) ^ hensel_lift_main) ^ (2 * e + 4) * u ^ ((derivation_on_ideal_derivation_extension_algebraic + 1) * hensel_lift_main * (2 * e + 4)) := by
    have : M ≤ bounded_degree_nonvanishing * (2 + analytic_stratification_jets) ^ hensel_lift_main * u ^ ((derivation_on_ideal_derivation_extension_algebraic + 1) * hensel_lift_main) := by
      rw [h_def_6, mul_assoc, pow_mul, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h_unique hensel_lift_main) h_c_nonneg.le
    rw [mul_assoc, pow_mul _ ((derivation_on_ideal_derivation_extension_algebraic + 1) * hensel_lift_main), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ omega1_relation.le this _) (by positivity)
  set δ := ‖MvPolynomial.eval poly_family Z.discriminant_bound_polynomial_coefficient_height_bounds‖ with h_delta_def
  have h_delta_nonneg : 0 < δ := norm_pos_iff.mpr hp.2
  have homogeneous_component_id : ‖(poly_family, s₀) - (poly_family, s₀)‖ ≤ 1 := by simp
  have scaled_basis_function : ∀ q q' : complex_vector_main_multivariable_approximation n × ℂ, ‖q - (poly_family, s₀)‖ ≤ 1 → ‖q' - (poly_family, s₀)‖ ≤ 1 →
      ‖ring_hom_from_pq Z.eqn q - ring_hom_from_pq Z.eqn q'‖ ≤ M * ‖q - q'‖ :=
    fun q q' hq hq' => (homogeneous_poly_eval_bound_galois_valuation_analytic_structure (Sum.inr 0) (poly_family, s₀) q q' hq hq').2
  have h_nearby_bound : ∀ q q' : complex_vector_main_multivariable_approximation n × ℂ, ‖q - (poly_family, s₀)‖ ≤ 1 → ‖q' - (poly_family, s₀)‖ ≤ 1 →
      ‖ring_hom_from_pq Z.eqn.derivative q - ring_hom_from_pq Z.eqn.derivative q'‖ ≤ M * ‖q - q'‖ :=
    fun q q' hq hq' => (homogeneous_poly_eval_bound_galois_valuation_analytic_structure (Sum.inr 1) (poly_family, s₀) q q' hq hq').2
  have h_norm_bound_20 : ∀ q q' : complex_vector_main_multivariable_approximation n × ℂ, ‖q - (poly_family, s₀)‖ ≤ 1 → ‖q' - (poly_family, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.discriminant_bound_polynomial_coefficient_height_bounds - MvPolynomial.eval q'.1 Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ≤ M * ‖q - q'‖ := by
    intro q q' hq hq'
    have h : ‖ring_hom_from_pq (Polynomial.C Z.discriminant_bound_polynomial_coefficient_height_bounds) q - ring_hom_from_pq (Polynomial.C Z.discriminant_bound_polynomial_coefficient_height_bounds) q'‖ ≤ M * ‖q - q'‖ :=
      (homogeneous_poly_eval_bound_galois_valuation_analytic_structure (Sum.inr 2) (poly_family, s₀) q q' hq hq').2
    rwa [aeval_c_eq, aeval_c_eq] at h
  have h_lipschitz : ∀ q q' : complex_vector_main_multivariable_approximation n × ℂ, ‖q - (poly_family, s₀)‖ ≤ 1 → ‖q' - (poly_family, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e - MvPolynomial.eval q'.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e‖ ≤ M * ‖q - q'‖ := by
    intro q q' hq hq'
    have h : ‖ring_hom_from_pq (Polynomial.C (Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e)) q - ring_hom_from_pq (Polynomial.C (Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e)) q'‖ ≤
        M * ‖q - q'‖ := (homogeneous_poly_eval_bound_galois_valuation_analytic_structure (Sum.inr 3) (poly_family, s₀) q q' hq hq').2
    rwa [aeval_c_eq, aeval_c_eq, map_pow, map_pow] at h
  have weight_function_for_triple : ∀ i, ∀ q q' : complex_vector_main_multivariable_approximation n × ℂ, ‖q - (poly_family, s₀)‖ ≤ 1 → ‖q' - (poly_family, s₀)‖ ≤ 1 →
      ‖ring_hom_from_pq (S i) q - ring_hom_from_pq (S i) q'‖ ≤ M * ‖q - q'‖ :=
    fun i q q' hq hq' => (homogeneous_poly_eval_bound_galois_valuation_analytic_structure (Sum.inl i) (poly_family, s₀) q q' hq hq').2
  have block_count_with_ceil : ‖ring_hom_from_pq B (poly_family, s₀)‖ ≤ M := (homogeneous_poly_eval_bound_galois_valuation_analytic_structure (Sum.inr 4) (poly_family, s₀) _ _ homogeneous_component_id homogeneous_component_id).1
  have shift_preserves_span_pair : ∀ i, ‖ring_hom_from_pq (S i) (poly_family, s₀)‖ ≤ M := fun i => (homogeneous_poly_eval_bound_galois_valuation_analytic_structure (Sum.inl i) (poly_family, s₀) _ _ homogeneous_component_id homogeneous_component_id).1
  have delta_le_m : δ ≤ M := by
    have h : ‖ring_hom_from_pq (Polynomial.C Z.discriminant_bound_polynomial_coefficient_height_bounds) (poly_family, s₀)‖ ≤ M := (homogeneous_poly_eval_bound_galois_valuation_analytic_structure (Sum.inr 2) (poly_family, s₀) _ _ homogeneous_component_id homogeneous_component_id).1
    rwa [aeval_c_eq] at h
  set lam := ring_hom_from_pq Z.eqn.derivative (poly_family, s₀) with h_lam_def
  have h_bezout : MvPolynomial.eval poly_family Z.discriminant_bound_polynomial_coefficient_height_bounds = ring_hom_from_pq B (poly_family, s₀) * lam := by
    have h := congrArg (fun Q => ring_hom_from_pq Q (poly_family, s₀)) hAB
    simp only [ring_hom_from_pq, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h hp1
    rw [hp1, mul_zero, zero_add] at h
    exact h.symm
  have is_homogeneous_4 : δ ≤ M * ‖lam‖ := by
    rw [h_delta_def, h_bezout, norm_mul]; exact mul_le_mul_of_nonneg_right block_count_with_ceil (norm_nonneg _)
  have h_lam_nonneg : lam ≠ 0 := by
    intro h; rw [h, norm_zero, mul_zero] at is_homogeneous_4; linarith
  set ε := δ / M with h_epsilon_def
  have hε0 : 0 < ε := div_pos h_delta_nonneg omega1_relation
  have epsilon_minus_one_mem : ε ≤ 1 := (div_le_one omega1_relation).2 delta_le_m
  have h_eps_le_norm : ε ≤ ‖lam‖ := (div_le_iff₀ omega1_relation).2 (by linarith [is_homogeneous_4])
  have h_delta_bound_5 : δ = ε * M := by rw [h_epsilon_def]; field_simp
  have v_le_bound_expr : 2 ^ (e + 4) * M ^ 2 * r ≤ ε ^ (2 * e + 2) := by
    have h_unit_cofactor : 0 < 2 ^ (e + 4) * (bounded_degree_nonvanishing * (2 + analytic_stratification_jets) ^ hensel_lift_main) ^ (2 * e + 4) * u ^ ((derivation_on_ideal_derivation_extension_algebraic + 1) * hensel_lift_main * (2 * e + 4)) :=
      mul_pos (mul_pos (by positivity) (pow_pos (mul_pos h_c_nonneg (pow_pos (by linarith) _)) _))
        (pow_pos (by linarith) _)
    have h1 : r * (2 ^ (e + 4) * M ^ (2 * e + 4)) ≤ δ ^ (2 * e + 2) :=
      (mul_le_mul_of_nonneg_left h_mul_vec_zero hr.le).trans ((le_div_iff₀ h_unit_cofactor).1 r_le_bound)
    rw [h_delta_bound_5, mul_pow ε M (2 * e + 2)] at h1
    have hMp : 0 < M ^ (2 * e + 2) := pow_pos omega1_relation _
    have : 2 ^ (e + 4) * M ^ 2 * r * M ^ (2 * e + 2) ≤ ε ^ (2 * e + 2) * M ^ (2 * e + 2) := by
      calc _ = r * (2 ^ (e + 4) * M ^ (2 * e + 4)) := by ring
        _ ≤ _ := h1
    exact le_of_mul_le_mul_right this hMp
  exact local_root_existence_and_uniqueness_main_multivariable_approximation Z N e S hp hr hM1 hε0 epsilon_minus_one_mem h_delta_bound_5 h_eps_le_norm v_le_bound_expr scaled_basis_function h_nearby_bound h_norm_bound_20 h_lipschitz weight_function_for_triple shift_preserves_span_pair

theorem main_result_37 : root_continuation_monodromy := by
  intro n N e Z S
  obtain ⟨C, D, K, hC, hK, hloc⟩ := uniform_local_root_existence Z N e S
  obtain ⟨C₀, D₀, size_bound_2⟩ := existence_polynomial_bound_on_set Z
  refine ⟨zero_set_nonempty Z, ?_, ?_⟩
  · intro p hp U t ht hpU htp
    have hδ : 0 < ‖MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds‖ := norm_pos_iff.mpr hp.2
    have hu := two_le_two_plus_height p.1
    have hr : 0 < ‖MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ^ K / (C * (2 + squared_norm_sum_main_multivariable_approximation p.1) ^ D) := by
      have : 0 < 2 + squared_norm_sum_main_multivariable_approximation p.1 := by linarith
      positivity
    obtain ⟨t', ρ, hρ, -, huniq⟩ := hloc p hp _ hr le_rfl
    have hcont : ContinuousAt t p.1 := (ht.2.1.differentiableAt (ht.1.mem_nhds hpU)).continuousAt
    have h1 : ∀ᶠ q : complex_vector_main_multivariable_approximation n × ℂ in 𝓝 p, q.1 ∈ ball p.1 (‖MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ^ K /
          (C * (2 + squared_norm_sum_main_multivariable_approximation p.1) ^ D)) ∧ ‖q.2 - p.2‖ ≤ ρ ∧ q.1 ∈ U ∧
        ‖t q.1 - p.2‖ ≤ ρ := by
      have hA : ∀ᶠ q : complex_vector_main_multivariable_approximation n × ℂ in 𝓝 p, q.1 ∈ ball p.1 (‖MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ^ K /
          (C * (2 + squared_norm_sum_main_multivariable_approximation p.1) ^ D)) :=
        continuous_fst.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
      have hB : ∀ᶠ q : complex_vector_main_multivariable_approximation n × ℂ in 𝓝 p, q.2 ∈ closedBall p.2 ρ :=
        continuous_snd.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ hρ)
      have hC' : ∀ᶠ q : complex_vector_main_multivariable_approximation n × ℂ in 𝓝 p, q.1 ∈ U :=
        continuous_fst.continuousAt.preimage_mem_nhds (ht.1.mem_nhds hpU)
      have hD : ∀ᶠ q : complex_vector_main_multivariable_approximation n × ℂ in 𝓝 p, t q.1 ∈ closedBall p.2 ρ := by
        have : ContinuousAt (fun q : complex_vector_main_multivariable_approximation n × ℂ => t q.1) p := hcont.comp continuous_fst.continuousAt
        exact this.preimage_mem_nhds (by rw [htp]; exact closedBall_mem_nhds _ hρ)
      filter_upwards [hA, hB, hC', hD] with q hA hB hC' hD
      exact ⟨hA, mem_closedBall_iff_norm.mp hB, hC', mem_closedBall_iff_norm.mp hD⟩
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with q ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one, hq3, hq4⟩ hq
    rw [huniq q.1 integral_valued_implies_bounded_denominator q.2 norm_inv_two_rat_le_one hq.1, huniq q.1 integral_valued_implies_bounded_denominator (t q.1) hq4 (ht.2.2 q.1 hq3).1]
  · filter_upwards [power_bound_inequalities_3.asymptotic_valuation_inequalities C₀ C D₀ D K hK hC] with a ha p hp
    have hδ : 0 < ‖MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds‖ := norm_pos_iff.mpr hp.2
    have hu := two_le_two_plus_height p.1
    obtain ⟨h1, h2, h3⟩ := ha _ _ hu hδ (size_bound_2 p hp).1
    refine ⟨h2, (size_bound_2 p hp).2.trans h1, ?_⟩
    have sieve_nonzero_cond : 0 < Z.distance_p1X_2L a p.1 := by
      have : 0 < 2 + squared_norm_sum_main_multivariable_approximation p.1 := by linarith
      unfold implicit_function_data_main_multivariable_approximation.distance_p1X_2L; positivity
    obtain ⟨t, ρ, hρ, log_height_div, -⟩ := hloc p hp (Z.distance_p1X_2L a p.1) sieve_nonzero_cond h3
    exact ⟨t, log_height_div⟩

end bounded_height_framework.main_multivariable_approximation
