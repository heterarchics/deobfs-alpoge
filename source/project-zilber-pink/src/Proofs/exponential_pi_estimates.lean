import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open bounded_height_framework.E (integer_valued_function realizes_L bounded_prime_predicate transformed_process)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple good_element_structure_valuation_integral_closure_convergence)

namespace main_approximation_existence_statement

variable {A : masking_structure} {n : ℕ}

theorem monotone_in_p_exponential_pi_parameter_bounds {S : algebraic_cocycle_data A n} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → integer_valued_function}
    {p p' : ℝ} (h : S.compatible_family_truncated_gauge_approximation Z p) (hp : p ≤ p') : S.compatible_family_truncated_gauge_approximation Z p' := fun P hP =>
  (h P hP).imp fun _ hE => ⟨hE.1, hE.2.trans hp⟩

theorem nonneg_exponential_pi_parameter_bounds {r : ℕ} {x : ℝ} (hx : 0 ≤ x) (I : Finset (Fin r)) : 0 ≤ weight_complement x I := by
  have hI : (I.card : ℝ) ≤ r := by exact_mod_cast I.card_le_univ.trans (by simp)
  unfold weight_complement
  exact mul_nonneg (by positivity) (sub_nonneg.2 hI)

theorem empty_set_exponential_pi_parameter_bounds {r : ℕ} (x : ℝ) : weight_complement x (∅ : Finset (Fin r)) = 2 * x * r := by
  simp [weight_complement]

theorem card_product_sigma_KC (K : growth_data_sorting_network_permutation_bounds A n) (σ : Type) [Fintype σ] :
    Fintype.card (σ × K.C) = Fintype.card σ * 2 ^ K.r := by
  simp [Fintype.card_prod, Fintype.card_finset]

theorem exp_bound_upper {K : growth_data_sorting_network_permutation_bounds A n} (h : K.parameter_constraints_scaled_element_existence) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r) :
    2 * c * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) ≤ K.π / 4 := by
  have he := (Real.exp_pos (n * K.S.linear_poly_t - K.growth_rate_param)).le
  have hQ : 8 * (K.Q : ℝ) ^ 60 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.hundred_q_pow_i_le_q_pow_j (i := 60) (j := 80) (by norm_num), h.q_pow_pos 60]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc 2 * c * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) * 4 = 8 * c * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) := by ring
    _ ≤ 8 * ((K.Q : ℝ) ^ 60 * 2 ^ K.r) * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) := by gcongr
    _ = 8 * (K.Q : ℝ) ^ 60 * (2 ^ K.r * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) := by ring
    _ ≤ K.π := h.normalized_squared_norm.2

theorem exp_bound_negative_exponent {K : growth_data_sorting_network_permutation_bounds A n} (h : K.parameter_constraints_scaled_element_existence) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r) :
    2 * c * Real.exp (-K.growth_rate_param) ≤ K.π / (K.Q : ℝ) ^ 20 := by
  have hl : (0 : ℝ) ≤ n * K.S.linear_poly_t := mul_nonneg (Nat.cast_nonneg n) h.span_inclusion.2.1
  have he : Real.exp (-K.growth_rate_param) ≤ Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) := Real.exp_le_exp.2 (by linarith)
  have he0 := (Real.exp_pos (-K.growth_rate_param)).le
  have hQ : 2 * (K.Q : ℝ) ^ 35 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.hundred_q_pow_i_le_q_pow_j (i := 35) (j := 80) (by norm_num), h.q_pow_pos 35]
  rw [le_div_iff₀ (h.q_pow_pos 20)]
  calc 2 * c * Real.exp (-K.growth_rate_param) * (K.Q : ℝ) ^ 20
        ≤ 2 * ((K.Q : ℝ) ^ 15 * 2 ^ K.r) * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) * (K.Q : ℝ) ^ 20 := by
          have := h.q_pow_pos 20
          gcongr
    _ = 2 * (K.Q : ℝ) ^ 35 * (2 ^ K.r * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) := by ring
    _ ≤ K.π := h.normalized_squared_norm.2

theorem pi_over_Q20_le_pi_over_4 {K : growth_data_sorting_network_permutation_bounds A n} (h : K.parameter_constraints_scaled_element_existence) : K.π / (K.Q : ℝ) ^ 20 ≤ K.π / 4 :=
  div_le_div_of_nonneg_left h.normalized_squared_norm.1.le (by norm_num)
    (by linarith [h.hundred_q_pow_i_le_q_pow_j (i := 0) (j := 20) (by norm_num)])

end main_approximation_existence_statement

open main_approximation_existence_statement in
theorem prop_h_holds_main_estimates_and_descent : prop_h_sieve_bilinear_intersection_axioms := by
  intro hB A n K hK
  have weighted_monomial_function : ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → integer_valued_function) (z : 𝒜 → ℝ) (i : ℕ),
      realizes_L Z z 0 → (∀ α, K.growth_rate_param ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i →
        K.S.compatible_family_truncated_gauge_approximation Z (i * K.π) ∧ K.S.compatible_family_truncated_gauge_approximation Z (K.π / 4) := by
    intro 𝒜 _ _ Z z i one_point_weighted_sum_probabilistic_independence_bounds hz hc hi
    have hc' : (Fintype.card 𝒜 : ℝ) ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r := by exact_mod_cast hc
    have h4 := monotone_in_p_exponential_pi_parameter_bounds ((hB Z z K.growth_rate_param one_point_weighted_sum_probabilistic_independence_bounds).1 K.S hz) (exp_bound_upper hK hc')
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    refine ⟨monotone_in_p_exponential_pi_parameter_bounds h4 ?_, h4⟩
    nlinarith [hK.normalized_squared_norm.1]
  refine ⟨weighted_monomial_function, ?_⟩
  intro σ _ _ Z z one_point_weighted_sum_probabilistic_independence_bounds hσ
  have hx := hK.span_inclusion.2.2.2.2.2
  have hcard : ((Fintype.card (σ × K.C) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r := by
    rw [card_product_sigma_KC]
    push_cast
    gcongr
    exact_mod_cast hσ
  refine ⟨fun hz i hi => (weighted_monomial_function Z (K.shifted_value z) i one_point_weighted_sum_probabilistic_independence_bounds (fun l => ?_) ?_ hi).1, ?_, ?_⟩
  · exact (hz l.1).trans (le_add_of_nonneg_right (nonneg_exponential_pi_parameter_bounds hx l.2))
  · rw [card_product_sigma_KC]
    exact Nat.mul_le_mul_right _
      (hσ.trans (Nat.pow_le_pow_right (by linarith [hK.q_lower_bound]) (by norm_num)))
  · intro α γ u hαγ hu
    have not_indep_x : ∀ l : σ × K.C,
        DependsOn (fun v : σ × K.C → ℤ => if l.1 = α then u * v (γ, l.2) else 0)
          {l : σ × K.C | l.1 = α}ᶜ := by
      intro l v w hvw
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        rw [hvw (γ, l.2) (by simpa using fun h => hαγ h.symm)]
      · simp [hl]
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ (v : σ × K.C → ℤ), ∀ l ∉ {l : σ × K.C | l.1 = α},
        (if l.1 = α then u * v (γ, l.2) else 0) = 0 := fun _ _ hl => ite_eq_right hl
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.shifted_value z β)) → ∀ l : σ × K.C,
        |((if l.1 = α then u * v (γ, l.2) else 0 : ℤ) : ℝ)| ≤ Real.exp (K.shifted_value z l - K.growth_rate_param) := by
      intro v boolean_component_weight l
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        have hb := boolean_component_weight (γ, l.2)
        calc |((u * v (γ, l.2) : ℤ) : ℝ)| = |(u : ℝ)| * |(v (γ, l.2) : ℝ)| := by
              push_cast; exact abs_mul _ _
          _ ≤ |(u : ℝ)| * Real.exp (K.shifted_value z (γ, l.2)) := by gcongr
          _ = |(u : ℝ)| * Real.exp (z γ + K.growth_rate_param) * Real.exp (weight_complement K.x l.2 - K.growth_rate_param) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [growth_data_sorting_network_permutation_bounds.shifted_value]; ring
          _ ≤ Real.exp (z α) * Real.exp (weight_complement K.x l.2 - K.growth_rate_param) := by gcongr
          _ = Real.exp (K.shifted_value z l - K.growth_rate_param) := by
              rw [← Real.exp_add]; congr 1; simp only [growth_data_sorting_network_permutation_bounds.shifted_value, hl]; ring
      · simpa [hl] using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.shifted_value z) K.growth_rate_param one_point_weighted_sum_probabilistic_independence_bounds).2 {l | l.1 = α}
      (fun v l => if l.1 = α then u * v (γ, l.2) else 0) not_indep_x house_zero_eq_zero_house_function_and_theta_polynomials homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    refine ⟨g, ?_⟩
    have he : (fun v => v + fun l : σ × K.C => if l.1 = α then u * v (γ, l.2) else 0) =
        reindex_valuation (elementary_row_update α γ u) := by
      funext v ⟨a, I⟩
      by_cases hl : a = α
      · subst hl
        simp [reindex_valuation, elementary_row_update]
      · simp [reindex_valuation, elementary_row_update, hl]
    rw [he] at hg
    exact hg.trans (exp_bound_negative_exponent hK hcard)
  · intro B _ top bot c hs hc
    have hsum : ∀ (v : σ × K.C → ℤ) (l : σ × K.C) (β₀ : B), top β₀ = l.1 →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = c β₀ l.2 * v (bot β₀, ∅) := by
      intro v l β₀ h₀
      rw [Finset.sum_eq_single β₀ (fun β _ hβ => ite_eq_right fun h => hβ (hs.1 (h.trans h₀.symm)))
        (by simp)]
      exact ite_eq_left h₀
    have hnone : ∀ (v : σ × K.C → ℤ) (l : σ × K.C), (¬∃ β, top β = l.1) →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = 0 := fun v l h =>
      Finset.sum_eq_zero fun β _ => ite_eq_right fun hβ => h ⟨β, hβ⟩
    have not_indep_x : ∀ l : σ × K.C, DependsOn (fun v : σ × K.C → ℤ =>
        ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0)
          {l : σ × K.C | ∃ β, top β = l.1}ᶜ := by
      intro l v w hvw
      refine Finset.sum_congr rfl fun β _ => ?_
      split_ifs
      · rw [hvw (bot β, ∅) (by simpa using fun β' => hs.2 β' β)]
      · rfl
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.shifted_value z β)) → ∀ l : σ × K.C,
        |((∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0 : ℤ) : ℝ)| ≤
          Real.exp (K.shifted_value z l - K.growth_rate_param) := by
      intro v boolean_component_weight l
      by_cases hl : ∃ β, top β = l.1
      · obtain ⟨β₀, h₀⟩ := hl
        rw [hsum v l β₀ h₀]
        have hb := boolean_component_weight (bot β₀, ∅)
        have hcb := hc β₀ l.2
        have hoff : weight_complement K.x (∅ : K.C) ≤ 2 * K.x * K.r + weight_complement K.x l.2 := by
          rw [empty_set_exponential_pi_parameter_bounds]; linarith [nonneg_exponential_pi_parameter_bounds hx l.2]
        calc |((c β₀ l.2 * v (bot β₀, ∅) : ℤ) : ℝ)|
              = |(c β₀ l.2 : ℝ)| * |(v (bot β₀, ∅) : ℝ)| := by push_cast; exact abs_mul _ _
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (K.shifted_value z (bot β₀, ∅)) := by gcongr
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.growth_rate_param +
                (weight_complement K.x l.2 - K.growth_rate_param)) := by
              gcongr; simp only [growth_data_sorting_network_permutation_bounds.shifted_value]; linarith
          _ = |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.growth_rate_param) *
                Real.exp (weight_complement K.x l.2 - K.growth_rate_param) := by rw [Real.exp_add]; ring
          _ ≤ Real.exp (z (top β₀)) * Real.exp (weight_complement K.x l.2 - K.growth_rate_param) := by gcongr
          _ = Real.exp (K.shifted_value z l - K.growth_rate_param) := by
              rw [← Real.exp_add]; congr 1; simp only [growth_data_sorting_network_permutation_bounds.shifted_value, h₀]; ring
      · rw [hnone v l hl]; simpa using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.shifted_value z) K.growth_rate_param one_point_weighted_sum_probabilistic_independence_bounds).2 {l | ∃ β, top β = l.1}
      (fun v l => ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) not_indep_x
      (fun v l hl => hnone v l hl) homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    exact ⟨g, hg.trans ((exp_bound_negative_exponent hK hcard).trans (pi_over_Q20_le_pi_over_4 hK))⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
