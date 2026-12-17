import Proofs.fiberwise_integral_finiteness

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.noetherian_fiberwise_analysis

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace main_result_cond_implication_k

theorem borel_step (l : entropy_admissibility) (sc : slice_dimension_additivity) (pc : base_case_dimension) {X : Type} [TopologicalSpace X]
    (C : structure_with_polynomial_data X 1) (B : X → ℝ) (m : ℕ) (hC : C.valid_branch_chart) (hB : C.vertical_independent B) (hm : 1 ≤ m) :
    dim (C.adjoin_element_reduction_mod_p (B + ((m + 1 : ℕ) : ℝ) • C.α)) = dim (C.adjoin_element_reduction_mod_p (B + (m : ℝ) • C.α)) + C.max_fiber_cardinality := by
  have h1 := sc 0 X C B m hC hB hm
  have h2 := (l.slice 0 X C hC).1
  obtain ⟨a, imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := (h1.and h2).exists
  obtain ⟨hs, hd, -⟩ := (l.slice 0 X C hC).2 a main_implication_one_holds_number_theoretic_transfer
  rw [imaginary_part_inequality, pc X _ _ hs, hd]

theorem sum_index_identity {k : ℕ} (β : Fin k → Option ℂ) (e : Fin k → ℕ) (a : Fin k → ℤ) :
    ∑ i, (2 * (a i - adjusted_growth_exponent (β i) (e i)) + e i - 1) =
      2 * ∑ i, a i - ∑ i, adjusted_growth_exponent (β i) (e i) + 2 * ∑ i with β i = none, (e i : ℤ) := by
  have key : ∀ i, 2 * (a i - adjusted_growth_exponent (β i) (e i)) + e i - 1 =
      2 * a i - adjusted_growth_exponent (β i) (e i) + 2 * if β i = none then (e i : ℤ) else 0 := by
    intro i
    cases β i <;> simp [adjusted_growth_exponent] <;> ring
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_filter]

end main_result_cond_implication_k

theorem main_result_cond_implication_k : cond_implication_k := by
  intro l sc pc om lc X _ C k β e σ r B m hC hE hB hm
  obtain ⟨-, -, -, -, -, h_weak_diff, -, -, h_cong_lift⟩ := l.weakly_differentiable_of_norm_bounded 1 X C hC
  obtain ⟨-, -, add_order_eq_n, -, total_coeff_degree, hsum, -⟩ := l.one_dim_chart_analytic X C k β e σ r hC hE
  have hInt : C.is_difference_of_basis_elements B := ⟨B, 0, hB, h_weak_diff, by simp⟩
  choose a ha using fun i => add_order_eq_n B i hInt
  have hcont : ContinuousOn B C.Ω := (h_cong_lift B (Submodule.subset_span hB)).1
  have pairing_eq_n : C.quotient_index B = -∑ i, (a i : ℝ) :=
    (l.degree X C hC).1 _ _ (total_coeff_degree B (fun i => (a i : ℝ)) hcont ha)
  have hnone : ∑ i with β i = none, e i = C.max_fiber_cardinality := hsum none (by simp)
  have h_integral_pair_eq := (om X C k β e σ r B hC hE hcont).2 a
  have h_vanishing_graded := lc X C k β e σ r (fun i => a i - adjusted_growth_exponent (β i) (e i)) hC hE
  have aeval_height_bound_height_valuation_bounds : ∀ᶠ M : ℕ in atTop, 2 * (dim (C.adjoin_element_reduction_mod_p (B + (M : ℝ) • C.α)) : ℤ) =
      2 * M * C.max_fiber_cardinality - 2 * ∑ i, a i + ∑ i, adjusted_growth_exponent (β i) (e i) := by
    filter_upwards [h_vanishing_graded] with M hM
    rw [h_integral_pair_eq M ha, hM, main_result_cond_implication_k.sum_index_identity]
    have : (∑ i with β i = none, (e i : ℤ)) = C.max_fiber_cardinality := by exact_mod_cast hnone
    rw [this]
    ring
  set g : ℕ → ℤ := fun j => 2 * (dim (C.adjoin_element_reduction_mod_p (B + (j : ℝ) • C.α)) : ℤ) - 2 * j * C.max_fiber_cardinality with hg
  have reduce_polynomial_identity_to_S : ∀ j, g (m + j) = g m := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih, ← add_assoc]
      simp only [hg]
      rw [main_result_cond_implication_k.borel_step l sc pc C B (m + j) hC hB (by omega)]
      push_cast
      ring
  obtain ⟨M, hM, m_le_threshold⟩ := (aeval_height_bound_height_valuation_bounds.and (eventually_ge_atTop m)).exists
  have h_vec_mul_zero_2 : g M = g m := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le m_le_threshold
    exact reduce_polynomial_identity_to_S j
  have morphism_evaluation_at_points : 2 * (dim (C.adjoin_element_reduction_mod_p (B + (m : ℝ) • C.α)) : ℤ) =
      2 * m * C.max_fiber_cardinality - 2 * ∑ i, a i + ∑ i, adjusted_growth_exponent (β i) (e i) := by
    simp only [hg] at h_vec_mul_zero_2
    linarith
  have hR := congrArg (fun z : ℤ => (z : ℝ)) morphism_evaluation_at_points
  push_cast at hR
  rw [pairing_eq_n]
  linarith

end bounded_height_framework.height_bound_conjectures_2.noetherian_fiberwise_analysis
