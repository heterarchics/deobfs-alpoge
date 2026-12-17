import Proofs.tower_growth_lattice_bound

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Module bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller bounded_height_framework_2.field_jacobian_criterion_main
open diophantine_approximation_height_bounds (ht)

namespace height_power_bounds

private theorem ht_nonneg_height_degree_bounds_3 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem vector_height_nonneg {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ conductor_sum c := by
  unfold conductor_sum
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ht_nonneg_height_degree_bounds_3 (c j)]

private theorem power_bound_inequality_height_power_bounds_2 (g d : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    h + ((g : ℝ) + 1) ^ d * (g * h) ≤ (((g + 1) ^ (d + 1) : ℕ) : ℝ) * h := by
  have h1 : (1 : ℝ) ≤ ((g : ℝ) + 1) ^ d := one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  push_cast
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right h1 hh]

private theorem tower_level_double_exponential_bound (h_pos_zero_two : tower_self_le_proposition) (d L : ℕ) : 2 ^ 2 ^ L ≤ tower_level_definition d L :=
  (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))).trans
    (h_pos_zero_two d _)

end height_power_bounds

open height_power_bounds in
theorem chain_implies_inductive_step_holds : height_power_bounds := by
  intro _ hnext h_equiv h_pos_zero_two h_log_house_bound_10 hmono k F _ _ _ _ _ d n L s x₀ 𝓛 c hd h0 h1 hs hsize h_jacobian_nonvanishing hL h_extra_49 h_height_error_eq
  have hrel : height_bound_exists_diophantine_approximation_framework_2 (tower_level_definition d L) (tower_level_definition d L * conductor_sum c) (charpoly_coeff_vector k d x₀ ∘ 𝓛.e) :=
    h_equiv k F d n L x₀ 𝓛 c hd h0 h1 hsize h_jacobian_nonvanishing (by omega) hL h_extra_49 h_height_error_eq
  obtain ⟨witness_and_props, c', hsz', hst', hs', h_approx_bound_13⟩ :=
    hnext k d _ 𝓛 c _ _ (hmono _ _ 𝓛 _ _ (tower_level_double_exponential_bound h_pos_zero_two d L) hsize) h_jacobian_nonvanishing hrel
  refine ⟨witness_and_props, c', by omega, hmono _ _ witness_and_props _ _ (h_log_house_bound_10 d L) hsz', hst', ?_⟩
  exact h_approx_bound_13.trans (power_bound_inequality_height_power_bounds_2 _ d (vector_height_nonneg c))

end bounded_height_framework_2.witt_vector_valuation_filtration
