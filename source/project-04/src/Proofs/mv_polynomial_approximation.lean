import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace bounded_height_framework.main_multivariable_approximation

variable {n : ℕ}

private lemma cone_squared_norm_nonnegativity {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma component_norm_le_bound (ξ : complex_vector_main_multivariable_approximation n) (j : Fin n) : ‖ξ j‖ ≤ 1 + squared_norm_sum_main_multivariable_approximation ξ := by
  have h : ‖ξ j‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation ξ :=
    Finset.single_le_sum (f := fun i => ‖ξ i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith [sq_nonneg (‖ξ j‖ - 1)]

private lemma mv_poly_eval_growth_bound_discriminant_height_main (P : MvPolynomial (Fin n) ℂ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ξ : complex_vector_main_multivariable_approximation n, ‖MvPolynomial.eval ξ P‖ ≤ c * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ P.totalDegree := by
  refine ⟨∑ d ∈ P.support, ‖P.coeff d‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ => ?_⟩
  have h1 : 1 ≤ 1 + squared_norm_sum_main_multivariable_approximation ξ := le_add_of_nonneg_right (cone_squared_norm_nonnegativity ξ)
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  gcongr
  calc ∏ i ∈ d.support, ‖ξ i ^ d i‖ ≤ ∏ i ∈ d.support, (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ d i :=
        by
          gcongr with i
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (component_norm_le_bound ξ i) _
    _ = (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ (∑ i ∈ d.support, d i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ P.totalDegree := pow_le_pow_right₀ h1 (MvPolynomial.le_totalDegree hd)

private lemma scalar_mul_linearity_main_multivariable_approximation (c : ℂ) (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : complex_vector_main_multivariable_approximation n × ℂ) :
    ring_hom_from_pq (c • S) p = c * ring_hom_from_pq S p := by
  have : c • S = Polynomial.C (MvPolynomial.C c) * S := by
    ext1 d
    rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul, MvPolynomial.smul_eq_C_mul]
  rw [this, ring_hom_from_pq, ring_hom_from_pq, Polynomial.eval₂_mul, Polynomial.eval₂_C, MvPolynomial.eval_C]

private lemma finite_sum_linearity_main_multivariable_approximation {k : ℕ} (c : Fin k → ℂ) (S : Fin k → Polynomial (MvPolynomial (Fin n) ℂ))
    (p : complex_vector_main_multivariable_approximation n × ℂ) : ring_hom_from_pq (∑ i, c i • S i) p = ∑ i, c i * ring_hom_from_pq (S i) p := by
  rw [ring_hom_from_pq, Polynomial.eval₂_finsetSum]
  exact Finset.sum_congr rfl fun i _ => scalar_mul_linearity_main_multivariable_approximation (c i) (S i) p

private lemma eval_coeff_norm_lower_bound (Z : implicit_function_data_main_multivariable_approximation n) {N e : ℕ}
    {X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ)} (hX : X 0 = Polynomial.C (Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e))
    {p : complex_vector_main_multivariable_approximation n × ℂ} (hp : p ∈ Z.cone_set) : 1 ≤ squared_norm_sum_main_multivariable_approximation (Z.ratio_def X e p) := by
  have h0 : Z.ratio_def X e p 0 = 1 := by
    rw [implicit_function_data_main_multivariable_approximation.ratio_def, hX, ring_hom_from_pq, Polynomial.eval₂_C, map_pow]
    exact div_self (pow_ne_zero _ hp.2)
  have := Finset.single_le_sum (f := fun i => ‖Z.ratio_def X e p i‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ 0)
  simpa [squared_norm_sum_main_multivariable_approximation, h0] using this

theorem implication_chain_n_main_multivariable_approximation : prop_implication_chain_n := by
  intro intro_var_2 h_approx_update h_main_10 n N e b Z X w a A hn ha h_log_height_nonneg_3 hw h_bound_52 C
  obtain ⟨a₀, ha₀⟩ := intro_var_2 n Z w hn hw
  obtain ⟨τ, hτ, aeval_height_bound_height_valuation_bounds⟩ := ha₀ C
  obtain ⟨e₀, he₀⟩ := h_main_10 n Z
  obtain ⟨E, E', hE⟩ := h_approx_update n N e a₀ Z X h_log_height_nonneg_3
  obtain ⟨c, -, hc⟩ := mv_poly_eval_growth_bound_discriminant_height_main (Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e₀)
  set D := (Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e₀).totalDegree
  refine ⟨τ, hτ, E' + 2 * D, ?_⟩
  filter_upwards [aeval_height_bound_height_valuation_bounds] with m hm
  obtain ⟨k, h, hk, hh, hind⟩ := hm
  set j := ⌈(m : ℝ) * (a + τ)⌉₊
  have key : ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) ℂ), S.natDegree < Z.eqn.natDegree ∧
      (∀ p ∈ Z.cone_set, ring_hom_from_pq S p =
        MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e₀ * (MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ E * h i p)) ∧
      ∃ B : ℝ, ∀ p ∈ Z.cone_set, ‖ring_hom_from_pq S p‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (Z.ratio_def X e p) ^ (b * m) ≤
        B * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ (j + (E' + 2 * D)) := by
    intro i
    obtain ⟨non_splitting_chain, hsq⟩ := hh i
    obtain ⟨B, hB⟩ := hE (h i) (fun p => m * w p + τ * m * Real.log (1 + squared_norm_sum_main_multivariable_approximation p.1)) (b * m) j
      (m * A) non_splitting_chain hsq (fun p hp => by
        have hL : 0 ≤ Real.log (1 + squared_norm_sum_main_multivariable_approximation p.1) := Real.log_nonneg (by linarith [cone_squared_norm_nonnegativity p.1])
        have h1 := mul_le_mul_of_nonneg_left (h_bound_52 p hp) (Nat.cast_nonneg (α := ℝ) m)
        have h2 := mul_le_mul_of_nonneg_right (Nat.le_ceil ((m : ℝ) * (a + τ))) hL
        push_cast
        nlinarith [h1, h2])
    have hDE : Z.compatible_with_branches fun p => MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ E * h i p := by
      intro U t ht
      exact (((AnalyticOnNhd.eval_mvPolynomial Z.discriminant_bound_polynomial_coefficient_height_bounds).differentiableOn.mono (subset_univ U)).pow
        E).mul (non_splitting_chain U t ht)
    obtain ⟨S, h_remainder_25, hS⟩ := he₀ _ hDE ⟨max B 0 + 1, j + E', fun p hp => by
      have hR : 1 ≤ squared_norm_sum_main_multivariable_approximation (Z.ratio_def X e p) ^ (b * m) := one_le_pow₀ (eval_coeff_norm_lower_bound Z h_log_height_nonneg_3 hp)
      have hP : 1 ≤ (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ (j + E') :=
        one_le_pow₀ (le_add_of_nonneg_right (cone_squared_norm_nonnegativity p.1))
      have d_pow_d_pos := hB p hp
      set x := ‖MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ E * h i p‖
      have hx : x ^ 2 ≤ max B 0 * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ (j + E') := by
        calc x ^ 2 ≤ x ^ 2 * squared_norm_sum_main_multivariable_approximation (Z.ratio_def X e p) ^ (b * m) := le_mul_of_one_le_right (sq_nonneg _) hR
          _ ≤ B * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ (j + E') := d_pow_d_pos
          _ ≤ max B 0 * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ (j + E') :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      nlinarith [sq_nonneg (x - 1)]⟩
    refine ⟨S, h_remainder_25, hS, c ^ 2 * max B 0, fun p hp => ?_⟩
    have d_pow_d_pos := hB p hp
    have hcp := hc p.1
    rw [map_pow] at hcp
    have hR : 0 ≤ squared_norm_sum_main_multivariable_approximation (Z.ratio_def X e p) ^ (b * m) := pow_nonneg (cone_squared_norm_nonnegativity _) _
    have hQ : 0 ≤ (1 + squared_norm_sum_main_multivariable_approximation p.1) := by linarith [cone_squared_norm_nonnegativity p.1]
    rw [hS p hp, norm_mul, mul_pow, mul_assoc]
    calc ‖MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e₀‖ ^ 2 *
          (‖MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ E * h i p‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (Z.ratio_def X e p) ^ (b * m))
        ≤ (c * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ D) ^ 2 * (max B 0 * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ (j + E')) := by
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hcp 2)
            (d_pow_d_pos.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
            (by positivity) (by positivity)
      _ = c ^ 2 * max B 0 * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ (j + (E' + 2 * D)) := by ring
  choose S h_remainder_25 h_s_bound h_decay_ineq using key
  refine ⟨k, S, hk, ?_, fun i => ⟨h_remainder_25 i, h_decay_ineq i⟩⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ p ∈ Z.cone_set, ∑ i, g i * h i p = 0 := by
    intro p hp
    have h0 := congrArg (fun T => ring_hom_from_pq T p) hg
    simp only [finite_sum_linearity_main_multivariable_approximation] at h0
    have hz : ring_hom_from_pq (0 : Polynomial (MvPolynomial (Fin n) ℂ)) p = 0 := by
      simp [ring_hom_from_pq]
    rw [hz] at h0
    have hΔ : MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e₀ * MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ E ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hp.2) (pow_ne_zero _ hp.2)
    have : MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e₀ * MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ E *
        ∑ i, g i * h i p = 0 := by
      rw [Finset.mul_sum, ← h0]
      exact Finset.sum_congr rfl fun i _ => by rw [h_s_bound i p hp]; ring
    exact (mul_eq_zero.mp this).resolve_left hΔ
  intro i
  exact congrFun (hind g house_zero_eq_zero_house_function_and_theta_polynomials) i

end bounded_height_framework.main_multivariable_approximation
