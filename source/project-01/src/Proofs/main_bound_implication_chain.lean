import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework_2.E.homogeneous_eval_membership_relation bounded_height_framework_2.E.compatible_shift_sequences
open bounded_height_framework_2.G (partition_block dimension_parameters)

theorem exists_approximate_solution (trivial_opaque_structure_instance : bundled_ten_property_structure) (hR : implies_filtration_step_properties) (hG : implies_weight_bound_properties_sieve_bilinear_intersection_axioms) (h_weights_transform : all_carry_structures_hold) (bounded_submodule_family : existence_of_approximation_with_transfer)
    (hD : approximation_distance_and_norm_bounds) {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds d n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : main_data_bundle K dep τ) (hK : K.Std) (hS : monomial_kind K dep τ)
    (s t : partition_block dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∃ y : A.M.F, A.finite_step_range_condition y ∧ K.cubic_dominated y ∧ K.circuit_decomposition_def a.F (G.wt dep s t) y (K.scaled_lambda 60) 100 1 ∧
      d.D y ≤ K.weighted_sum_sieve_parameters_and_approximation a.canonical_lift_to_function (G.wt dep s t) + K.scaled_lambda 60 * K.lam * K.J ∧ hermitian_norm y.shift_by_neg_mean ≤ K.Q * K.lam ∧
      dual_weighted_def d a.q a.Λ y ≤ 2 * K.scaled_lambda 9 * K.lam * K.J := by
  have hN := hK.num
  have hr_applied := hR K dep τ hN hS
  have hw := (hG K dep τ hN hS).weight_bound_4 1 s t hst
  have hsum : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 :=
    calc ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := hw.2
      _ ≤ 100 * (K.Q : ℝ) ^ 1 := by rw [pow_one]; linarith [hN.q_positive]
      _ ≤ (K.Q : ℝ) ^ 28 := hN.hundred_q_pow_i_le_q_pow_j (by norm_num)
  obtain ⟨y, y_exists, hrp, weighted_sum_bound⟩ := hK.conjugation_and_level_bound a.F a.canonical_lift_to_function (G.wt dep s t)
    (fun α => ⟨(a.size α).1, trivial_opaque_structure_instance.var.2.1 a.F a.canonical_lift_to_function 0 a.indexed_family_indep α⟩) hr_applied.card.2.2 hsum
  have weighted_monomial_function : smooth_nonvanishing_theta_structure K.S a.F (10 * K.π) 0 :=
    (bounded_submodule_family K hN a.F a.F a.canonical_lift_to_function 1 a.indexed_family_indep (fun α => (a.size α).2) hr_applied.card.2.2).2.1
  have h_red := (hD K hN a.F (G.wt dep s t) (G.wt dep s t) y y (K.scaled_lambda 60) (K.scaled_lambda 60) 100 100 1 1 weighted_monomial_function hrp hrp
    (by norm_num) (by norm_num) (le_trans (by norm_num) (hN.hundred_q_pow_i_le_q_pow_j_nat (i := 0) (j := 59) (by norm_num)))).2.2.1
  have hgd := hw.1
  simp only [Nat.cast_one, one_smul, one_mul] at hgd
  have h_lie_algebra_data : K.circuit_decomposition_def a.F (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.scaled_lambda 50) 10 (K.Q ^ 10) := by
    simp only [Nat.cast_one, one_smul, one_mul]
    exact (h_weights_transform K hN (dimension_parameters dep)).mono a.F _ y _ _ _ _ _ _ hrp (hN.w_antitone (by norm_num)) (by norm_num)
      (hN.q_pow_ge_one_nat 10)
  have cl_plus_aj_bound := a.modified_energy_functional 1 s t y one_pos hst h_lie_algebra_data
  simp only [Nat.cast_one, one_mul] at cl_plus_aj_bound
  have h_div_le_self : K.scaled_lambda 60 ≤ K.lam := (hN.w_antitone (Nat.zero_le 60)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda
  have is_homogeneous_5 : K.lam ≤ 1 / 10 * K.Q * K.lam := by nlinarith [hN.q_at_least_100, hN.lam_pos_parameter_bounds_inequalities]
  have h_scaled_lambda_bound : K.scaled_lambda 60 * K.lam * K.J ≤ K.scaled_lambda 9 * K.lam * K.J :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hN.w_antitone (by norm_num)) hN.lam_pos_parameter_bounds_inequalities.le) hN.j_positive.le
  refine ⟨y, hrp.1.1, y_exists, hrp, weighted_sum_bound, ?_, ?_⟩
  · have := (abs_le.1 h_red).2
    linarith
  · unfold dual_weighted_def
    linarith

theorem main_result_proposition : implication_chain_c_sieve_bilinear_intersection_axioms := by
  intro trivial_opaque_structure_instance hR hG h_weights_transform bounded_submodule_family hD h_dep_3 hT A d n ι _ _ K dep τ a hK hS
  have hN := hK.num
  have hx : ∀ s t : partition_block dep → ℝ≥0, ∃ y : A.M.F, A.finite_step_range_condition y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) →
      K.cubic_dominated y ∧ K.circuit_decomposition_def a.F (G.wt dep s t) y (K.scaled_lambda 60) 100 1 ∧
      d.D y ≤ K.weighted_sum_sieve_parameters_and_approximation a.canonical_lift_to_function (G.wt dep s t) + K.scaled_lambda 60 * K.lam * K.J ∧ hermitian_norm y.shift_by_neg_mean ≤ K.Q * K.lam ∧
      dual_weighted_def d a.q a.Λ y ≤ 2 * K.scaled_lambda 9 * K.lam * K.J) := by
    intro s t
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨y, hf, h⟩ := exists_approximate_solution trivial_opaque_structure_instance hR hG h_weights_transform bounded_submodule_family hD a hK hS s t hst
      exact ⟨y, hf, fun _ => h⟩
    · exact ⟨0, (h_dep_3 K hN).zero.1, fun h => absurd h hst⟩
  choose x hxf hxr using hx
  have hl : ∀ (s t : partition_block dep → ℝ≥0) (b : ℝ), ∃ l : ℤ, b * K.sig ≤ l ∧ (l : ℝ) ≤ b * K.sig + 2 * K.scaled_lambda 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.scaled_lambda 4 * K.J) ≤ local_height d a.q a.Λ ((x s t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hrp, -, hn, hd⟩ := hxr s t hst
      obtain ⟨l, h1, h2, h3⟩ := hT a hN hS (G.wt dep s t) (x s t) (b * K.sig) hrp hn hd
      exact ⟨l, h1, h2, fun _ => h3⟩
    · refine ⟨⌈b * K.sig⌉, Int.le_ceil _, ?_, fun h => absurd h hst⟩
      have h1 := Int.ceil_lt_add_one (b * K.sig)
      have h2 := hN.w_ge_one_bounded (i := 4) (by norm_num)
      linarith
  choose tag_of h_choose_witness_2 h_tag tag_witness using hl
  exact ⟨⟨x, tag_of, hxf, hxr, fun s t b => ⟨h_choose_witness_2 s t b, h_tag s t b⟩, tag_witness⟩⟩

end bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
