import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system

namespace factorization_exists

theorem val_scalar_mul_valuation_exp_bounds_3 {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n) (k : ℤ) (f : K.C → ℤ) :
    K.val (fun I => k * f I) = (k : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * K.val f := by
  simp only [growth_data_sorting_network_permutation_bounds.val, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem exp_bound_from_log_inequality {A : masking_structure} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_constraints_scaled_element_existence) {Q' : ℕ} (hQ : K.Q ^ 13 ≤ Q')
    {q x : ℝ} (hq : 0 < q) (e : ℕ) (h : (Q' : ℝ) * (x - e * Real.log q) ≤ K.J) :
    Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
  have hQR : (K.Q : ℝ) ^ 13 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have h_q_prime_pos_2 : (0 : ℝ) < (Q' : ℝ) := (hK.q_pow_pos 13).trans_le hQR
  have h13 : 0 ≤ K.J / (K.Q : ℝ) ^ 13 := (div_pos hK.j_positive (hK.q_pow_pos 13)).le
  have h1 : x - e * Real.log q ≤ K.J / (K.Q : ℝ) ^ 13 :=
    ((le_div_iff₀' h_q_prime_pos_2).2 h).trans (div_le_div_of_nonneg_left hK.j_positive.le (hK.q_pow_pos 13) hQR)
  have h2 : 100 * (K.J / (K.Q : ℝ) ^ 13) ≤ K.J / (K.Q : ℝ) ^ 12 :=
    hK.scaled_power_inequality_parameter_bounds_inequalities hK.j_positive.le (by norm_num)
  calc Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ Real.exp (e * Real.log q + K.J / (K.Q : ℝ) ^ 12) :=
        Real.exp_le_exp.2 (by linarith)
    _ = q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hq]

end factorization_exists

theorem main_result_46 : condition_d_as_auxiliary_vanishing := by
  classical
  intro A T K a Q' M lookup_via_enumeration y e hK hQ rules_z hι hV
  have hN := hK.num
  have zero_character_bounded_denominator : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have nonvanishing_log_representation : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast a.q.2.one_lt)
  obtain ⟨m, c', hm0, hm, hc'⟩ :=
    hK.small_set_annihilator_2 (Fin lookup_via_enumeration.length × T.ι) (fun p => y (lookup_via_enumeration.get p.1) p.2) (by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul rules_z hι)
  let d : T.V → T.ι → K.C → ℤ := fun v l =>
    if h : v ∈ lookup_via_enumeration then c' ((List.mem_iff_get.1 h).choose, l) else 0
  have hd : ∀ v ∈ lookup_via_enumeration, ∀ l, m * y v l = K.val (d v l) ∧ (y v l = 0 → d v l = 0) ∧
      ∀ I, |(d v l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 13 + log_house (y v l)) := by
    intro v boolean_component_weight l
    have hs := (List.mem_iff_get.1 boolean_component_weight).choose_spec
    have := hc' ((List.mem_iff_get.1 boolean_component_weight).choose, l)
    simp only [hs] at this
    simp only [d, boolean_component_weight, ↓reduceDIte]
    exact this
  have hb : ∀ v l I,
      |(d v l I : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v l I
    have hx := factorization_exists.exp_bound_from_log_inequality hN hQ zero_character_bounded_denominator (e v l) (hV.adm v l).2
    by_cases boolean_component_weight : v ∈ lookup_via_enumeration
    · exact ((hd v boolean_component_weight l).2.2 I).trans hx
    · simp only [d, boolean_component_weight, ↓reduceDIte, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
  have he : ∀ v l, e v l ≤ a.algebraic_structure_data_centralizer_adjoin_approximation l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.max_bound_bounded_arithmetic_instances_3_2 l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) hN.j_positive.le
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.algebraic_structure_data_centralizer_adjoin_approximation l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 nonvanishing_log_representation
  refine ⟨m, fun v l I => ((a.q : ℕ) : ℤ) ^ (a.algebraic_structure_data_centralizer_adjoin_approximation l - e v l) * d v l I,
    ⟨⟨hm0, hm⟩, he, fun v l I => ?_, fun v l hy => ?_, fun v boolean_component_weight => ?_, fun v boolean_component_weight l => ?_⟩⟩
  ·
    show |(((((a.q : ℕ) : ℤ) ^ (a.algebraic_structure_data_centralizer_adjoin_approximation l - e v l) * d v l I : ℤ)) : ℝ)| ≤
      ((1 : ℕ) : ℝ) * (((a.q : ℕ) : ℝ) ^ a.algebraic_structure_data_centralizer_adjoin_approximation l * Real.exp (K.J / (K.Q : ℝ) ^ 12))
    push_cast
    rw [one_mul, abs_mul, abs_of_nonneg (pow_nonneg zero_character_bounded_denominator.le _)]
    calc ((a.q : ℕ) : ℝ) ^ (a.algebraic_structure_data_centralizer_adjoin_approximation l - e v l) * |(d v l I : ℝ)|
        ≤ ((a.q : ℕ) : ℝ) ^ (a.algebraic_structure_data_centralizer_adjoin_approximation l - e v l) *
            (((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12)) :=
          mul_le_mul_of_nonneg_left (hb v l I) (pow_nonneg zero_character_bounded_denominator.le _)
      _ = ((a.q : ℕ) : ℝ) ^ a.algebraic_structure_data_centralizer_adjoin_approximation l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
          rw [← mul_assoc, pow_sub_mul_pow _ (he v l)]
  ·
    have h0 : d v l = 0 := by
      by_cases boolean_component_weight : v ∈ lookup_via_enumeration
      · exact (hd v boolean_component_weight l).2.1 hy
      · funext I
        simp only [d, boolean_component_weight, ↓reduceDIte, Pi.zero_apply]
    funext I
    simp [h0]
  ·
    have hs : e v = 0 := hV.small v boolean_component_weight
    refine ⟨d v, fun l I => ?_, ?_⟩
    · simpa [hs] using hb v l I
    · funext l I
      simp [hs, mul_comm]
  ·
    have h1 := (hd v boolean_component_weight l).1
    rw [factorization_exists.val_scalar_mul_valuation_exp_bounds_3, ← h1]
    push_cast
    ring

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
