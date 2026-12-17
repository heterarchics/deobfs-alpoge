module
public import Proofs.cone_max_gaussian_bounds
public import Proofs.cone_relation_decomposition
public import Proofs.cone_measure_decomposition
public import Proofs.cone_measure_decomposition_2
public import Proofs.cone_partition_approx
public import Proofs.cone_entropy_bound
public import Proofs.cone_variance_bounds
public import Proofs.cone_evaluation_bounds
public import Proofs.cone_membership_relations
public import Proofs.constant_function_average
public import Proofs.cone_integral_decompose
public import Proofs.cone_partition_bounds_2
public import Proofs.perturbation_distance_bound
public import Proofs.p_adic_grid_approximation
public import Proofs.truncated_energy_inequality

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
open additive_combinatorics_sieve.Cone.cone_integral_insert_and_membership additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds additive_combinatorics_sieve.approximation_error_and_energy_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : saturation_set → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : saturation_set → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : saturation_set → ZMod (p ^ n)}

def cone_construction_cone_evaluation_decomposition_3 (S : zeta_measure_structure D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (y₀ : W.M.F) (E₁ E₂ : saturation_set → ZMod (p ^ n)) : linear_recurrence_and_polynomial_bounds p W.M :=
  cone_element_from_finset N fun w => cone_construction_cone_evaluation_decomposition_2 S n (a w) (c w) E₁ E₂ w ⊞₂ y₀

def cone_error_sum (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, integral_single p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_defect_term N (a - c) m))

theorem cone_main_inequality_cone_evaluation_decomposition_3 (hW : prime_interval_and_condition_prop) (ha : ∀ w, decreasing_truncated_sequence_prop n (a w)) (hc : ∀ w, decreasing_truncated_sequence_prop n (c w))
    (hac : ∀ w m, ∀ μ ∈ support_interval p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ) (intro_hypothesis_10 : cone_integral_difference p n N a c = 0)
    (hk : 3 ≤ N.card) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (one_point_weighted_sum_probabilistic_independence_bounds : Indep (pair_height_add E₁ E₂) Z) (hy₀ : is_nonpositive_on_special_set y₀ ∧ stabilizer_of_coloring Z y₀) (boolean_component_weight : v ∉ N) (hF : cone_relation E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : saturation_set → Δ'} (hZ' : Indep L Z') :
    t * lift_sum_formula p n (cone_lower_bound_cone_evaluation_decomposition_2 N a c) +
        ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_defect_term N (a - c) m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => min t μ.toNNReal) +
        N.card * t * fin_sum_inclusion (gamma_condition W (pair_height_add L Z')) y₀ - 3 * t * cone_error_sum p n N a c / (N.card - 2) ≤
      martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p v) (t • gamma_condition W (pair_height_add L Z')) (cone_construction_cone_evaluation_decomposition_3 S n N a c y₀ E₁ E₂) := by
  classical
  obtain ⟨peirce_condition, h_eta_3⟩ := main_energy_inequality_approximation_error_and_energy_bounds S (y₀ := y₀) hW ha hc hac hk hE boolean_component_weight hF t hZ'
  obtain ⟨T, hT⟩ : ∃ T, T = t * lift_sum_formula p n (cone_lower_bound_cone_evaluation_decomposition_2 N a c) +
        ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_defect_term N (a - c) m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => min t μ.toNNReal) +
        N.card * t * fin_sum_inclusion (gamma_condition W (pair_height_add L Z')) y₀ - 3 * t * cone_error_sum p n N a c / (N.card - 2) := ⟨_, rfl⟩
  rw [← hT]
  have H := cone_map_composition_cone_evaluation_decomposition N fun w => cone_construction_cone_evaluation_decomposition_2 S n (a w) (c w) E₁ E₂ w ⊞₂ y₀
  have hh : cone_construction_cone_evaluation_decomposition_3 S n N a c y₀ E₁ E₂ = cone_element_from_finset N fun w => cone_construction_cone_evaluation_decomposition_2 S n (a w) (c w) E₁ E₂ w ⊞₂ y₀ := rfl
  rw [hh]
  set h := cone_element_from_finset N fun w => cone_construction_cone_evaluation_decomposition_2 S n (a w) (c w) E₁ E₂ w ⊞₂ y₀ with h_sum_eq_6
  set x := t • gamma_condition W (pair_height_add L Z') with h_x_def
  have hs : proportional_entries_from (K := positive_valuation_set p) p v ∉ N.map (proportional_entries_from (K := positive_valuation_set p) p) := (Finset.mem_map' _).not.mpr boolean_component_weight
  have hfh : h.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p ((0 : ZMod p) : OnePoint (ZMod p))) =
      cone_construction_cone_evaluation_decomposition_2 S n (cone_upper_bound N a c) (cone_lower_bound_cone_evaluation_decomposition_2 N a c) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) ⊞₂
        fibonacci_map_zmod_p p N (fun _ => y₀) ((0 : ZMod p) : OnePoint (ZMod p)) := by
    rw [h_sum_eq_6, cone_max_via_embedding]
    have hw := cone_convolution_distance_bound S hW ha hc hac hk hE one_point_weighted_sum_probabilistic_independence_bounds (y := fun _ => y₀) (fun _ _ => hy₀.2)
      ((0 : ZMod p) : OnePoint (ZMod p))
    rw [intro_hypothesis_10] at hw
    exact dist_eq_zero.1 (le_antisymm (by nlinarith [dist_nonneg (x := fibonacci_map_zmod_p p N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a v) (c v) E₁ E₂ v ⊞₂ y₀) ((0 : ZMod p) : OnePoint (ZMod p))) (y := cone_construction_cone_evaluation_decomposition_2 S n (cone_upper_bound N a c) (cone_lower_bound_cone_evaluation_decomposition_2 N a c) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) ⊞₂ fibonacci_map_zmod_p p N (fun _ => y₀) ((0 : ZMod p) : OnePoint (ZMod p)))]) dist_nonneg)
  obtain ⟨R, r_nonneg⟩ : ∃ R, R = √(2 * n * (inverse_measure_on_Ico p).real Set.univ) := ⟨_, rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ cc : ℝ, cc = N.card * R + R * (2 * N.card) := ⟨_, rfl⟩
  have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → T - (peirce_condition * δ + (p_adic_norm_formula h + cc * δ) * (cc * δ) +
      p_adic_norm_formula x * (√(cc * δ * (2 * p_adic_norm_formula h + cc * δ)) + cc * δ)) ≤ martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p v) x h := by
    intro δ hδ hδ1
    obtain ⟨ι, hι, U, a', c', h_chi_mul_2, pairwise_disjoint_x, hUc, hlo, hst, hint, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation, -, hconst, -⟩ :=
      cone_partition_approximation hW ha hc hac hδ (Fin.elim0 : Fin 0 → ℝ → ℝ) (fun k => k.elim0)
    have ha' : ∀ w, decreasing_truncated_sequence_prop n (a' w) := fun w => (hst w).1
    have hc' : ∀ w, decreasing_truncated_sequence_prop n (c' w) := fun w => (hst w).2
    obtain ⟨γ, φ, hγ, hφ, sieve_nonzero_cond, hfin, last_component_5, h_red⟩ := cone_main_existence_bound_cone_evaluation_decomposition_2 S hW ha' hc' hint hk hE h_chi_mul_2 pairwise_disjoint_x hUc
      (fun v _ m i => hconst v m i) one_point_weighted_sum_probabilistic_independence_bounds (y := fun _ => y₀) (fun _ _ => hy₀.2)
    have hUI : ∀ i, U i ⊆ support_interval p := fun i => hUc ▸ Set.subset_iUnion U i
    obtain ⟨hsfin, -, -, h_degree_3⟩ := cone_main_existence_and_bound S hW hk hE h_chi_mul_2 pairwise_disjoint_x hUI γ hγ hφ
    have valuation_bound_estimate_discriminant_solution_decomposition := h_eta_3 δ hδ hδ1 ι U a' c' γ φ h_chi_mul_2 pairwise_disjoint_x hUc hlo hst hint nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation hγ hφ sieve_nonzero_cond
    have H' := cone_map_composition_cone_evaluation_decomposition N fun w => cone_construction_cone_evaluation_decomposition_2 S n (a' w) (c' w) E₁ E₂ w ⊞₂ y₀
    beta_reduce at H H' h_red
    set h' := cone_element_from_finset N fun w => cone_construction_cone_evaluation_decomposition_2 S n (a' w) (c' w) E₁ E₂ w ⊞₂ y₀ with h_map_def
    set η := cone_measure_def S n N U γ φ E₁ E₂ ⊞₂ cone_element_from_finset N fun _ => y₀ with eta_def_2
    have hA : p_adic_norm_formula η ^ 2 + (∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) *
            martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p v) x (cone_normalized_average S n N (U q.2) q.1 E₁ E₂) +
          fin_sum_inclusion x (cone_construction_cone_evaluation_decomposition_2 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) + fin_sum_inclusion x ((N.card : ℝ≥0) • y₀)) ≤
        martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration (N.map (proportional_entries_from (K := positive_valuation_set p) p)) (fun v =>
          cone_construction_cone_evaluation_decomposition_2 S n (a' (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) (c' (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) E₁ E₂
            (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v) ⊞₂ y₀) η + martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p v) x η := by
      have h1 := h_red ((0 : ZMod p) : OnePoint (ZMod p))
      have h2 := h_degree_3 (insert (proportional_entries_from (K := positive_valuation_set p) p v) (N.map (proportional_entries_from (K := positive_valuation_set p) p))) (Function.update (fun v =>
        cone_construction_cone_evaluation_decomposition_2 S n (a' (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) (c' (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) E₁ E₂
          (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v) ⊞₂ y₀) (proportional_entries_from (K := positive_valuation_set p) p v) x)
      have h3 := martingale_type_via_monotone_linear_growth.superadditive (insert (proportional_entries_from (K := positive_valuation_set p) p v) (N.map (proportional_entries_from (K := positive_valuation_set p) p))) (Function.update (fun v =>
        cone_construction_cone_evaluation_decomposition_2 S n (a' (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) (c' (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) E₁ E₂
          (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v) ⊞₂ y₀) (proportional_entries_from (K := positive_valuation_set p) p v) x) hsfin (cone_map_composition_cone_evaluation_decomposition N fun _ => y₀).fin
      simp only [insert_split hs, mul_add, Finset.sum_add_distrib] at h2 h3
      rw [constant_function_average_equals_scaled_element, martingale_type_via_monotone_linear_growth.eval_eq_integral_on_sub] at h3
      rw [martingale_type_via_monotone_linear_growth.eval_eq_integral_on_sub] at h2
      rw [constant_function_average_equals_scaled_element] at h1
      rw [← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 η (proportional_entries_from (K := positive_valuation_set p) p ((0 : ZMod p) : OnePoint (ZMod p))), eta_def_2,
        last_component_5 ((0 : ZMod p) : OnePoint (ZMod p))]
      rw [constant_function_average_equals_scaled_element]
      linarith
    have hD : p_adic_norm_formula η ^ 2 ≤ martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration (N.map (proportional_entries_from (K := positive_valuation_set p) p)) (fun v =>
        cone_construction_cone_evaluation_decomposition_2 S n (a' (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) (c' (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) E₁ E₂
          (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v) ⊞₂ y₀) η := by
      have h1 := h_red ((0 : ZMod p) : OnePoint (ZMod p))
      have h2 := h_degree_3 (N.map (proportional_entries_from (K := positive_valuation_set p) p)) (fun v =>
        cone_construction_cone_evaluation_decomposition_2 S n (a' (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) (c' (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) E₁ E₂
          (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v) ⊞₂ y₀)
      have h3 := martingale_type_via_monotone_linear_growth.superadditive (N.map (proportional_entries_from (K := positive_valuation_set p) p)) (fun v =>
        cone_construction_cone_evaluation_decomposition_2 S n (a' (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) (c' (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) E₁ E₂
          (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v) ⊞₂ y₀) hsfin (cone_map_composition_cone_evaluation_decomposition N fun _ => y₀).fin
      rw [← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 η (proportional_entries_from (K := positive_valuation_set p) p ((0 : ZMod p) : OnePoint (ZMod p))), eta_def_2,
        last_component_5 ((0 : ZMod p) : OnePoint (ZMod p))]
      linarith
    have hσ : ∑ v ∈ N.map (proportional_entries_from (K := positive_valuation_set p) p),
        dist (cone_construction_cone_evaluation_decomposition_2 S n (a (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) (c (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) E₁ E₂
          (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v) ⊞₂ y₀)
          (cone_construction_cone_evaluation_decomposition_2 S n (a' (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) (c' (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) E₁ E₂
          (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v) ⊞₂ y₀) ≤ N.card * (R * δ) := by
      rw [Finset.sum_map]
      simp only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point]
      have := perturbation_distance_sum_bound S (N := N) ha hc ha' hc' hE hδ.le nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation y₀
      rw [r_nonneg]
      exact this
    have hρ : dist (h.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (η.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p ((0 : ZMod p) : OnePoint (ZMod p)))) ≤ R * (2 * N.card * δ) := by
      rw [hfh, eta_def_2, last_component_5 ((0 : ZMod p) : OnePoint (ZMod p))]
      refine (normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_
      rw [dist_self, add_zero, r_nonneg]
      exact construction_distance_under_perturbation S hW ha hc hac ha' hc' hint hE hδ.le nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation _
    have hcon := pointwise_bound_transfer (h := h) H' hfin (proportional_entries_from (K := positive_valuation_set p) p v) x hA
    have hdi := dist_bound_via_finset_sum H H' hfin hD
    have h_shifted_eval := H.limit_is_lipschitz H'
    beta_reduce at hdi h_shifted_eval
    have he : cc * δ = N.card * (R * δ) + R * (2 * N.card * δ) := by rw [hcc]; ring
    have h_integrally_closed : 0 ≤ R := r_nonneg ▸ Real.sqrt_nonneg _
    have h_sigma_exists_2 : 0 ≤ (N.card : ℝ) * (R * δ) := by positivity
    have h_delta_bound_3 : 0 ≤ R * (2 * N.card * δ) := by positivity
    have h_const_rank : 0 ≤ cc * δ := by rw [he]; positivity
    have n_mul_bound : p_adic_norm_formula η ≤ p_adic_norm_formula h + R * (2 * N.card * δ) ∧ p_adic_norm_formula h ≤ p_adic_norm_formula η + R * (2 * N.card * δ) := by
      rw [← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 η (proportional_entries_from (K := positive_valuation_set p) p ((0 : ZMod p) : OnePoint (ZMod p))),
        ← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 h (proportional_entries_from (K := positive_valuation_set p) p ((0 : ZMod p) : OnePoint (ZMod p)))]
      have t1 := dist_triangle (η.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (h.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p ((0 : ZMod p) : OnePoint (ZMod p)))) 0
      have t2 := dist_triangle (h.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (η.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p ((0 : ZMod p) : OnePoint (ZMod p)))) 0
      have sum_bounded_by_next_growth := dist_comm (h.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (η.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p ((0 : ZMod p) : OnePoint (ZMod p))))
      unfold normed_smul_metric_space.p_adic_norm_formula
      constructor <;> linarith
    have norm_triangle_bound : p_adic_norm_formula h' ≤ p_adic_norm_formula h + N.card * (R * δ) := by
      have t := dist_triangle h' h 0
      have sum_bounded_by_next_growth := dist_comm h h'
      unfold normed_smul_metric_space.p_adic_norm_formula
      linarith
    have d1 : p_adic_norm_formula h' - p_adic_norm_formula η ≤ cc * δ := by rw [he]; linarith [n_mul_bound.2]
    have cancellation_mod_three : p_adic_norm_formula h' ^ 2 - p_adic_norm_formula η ^ 2 ≤ cc * δ * (2 * p_adic_norm_formula h + cc * δ) := by
      have d2 : 0 ≤ p_adic_norm_formula h' + p_adic_norm_formula η := add_nonneg (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)
      have d3 : p_adic_norm_formula h' + p_adic_norm_formula η ≤ 2 * p_adic_norm_formula h + cc * δ := by rw [he]; linarith [n_mul_bound.1]
      nlinarith [mul_le_mul_of_nonneg_right d1 d2, mul_le_mul_of_nonneg_left d3 h_const_rank]
    have existence_bound_nat_param := Real.sqrt_le_sqrt cancellation_mod_three
    have iterated_ack_right_bound : dist η h ≤ √(cc * δ * (2 * p_adic_norm_formula h + cc * δ)) + cc * δ := by
      have : (N.card : ℝ) * (R * δ) ≤ cc * δ := by rw [he]; linarith
      linarith
    have e6_weight_finset := mul_le_mul_of_nonneg_left iterated_ack_right_bound (norm_nonneg_normed_cone_structure_3 x)
    have e7_weight_finset : p_adic_norm_formula η * (p_adic_norm_formula h' - p_adic_norm_formula η) ≤ (p_adic_norm_formula h + cc * δ) * (cc * δ) :=
      (mul_le_mul_of_nonneg_left d1 (norm_nonneg_normed_cone_structure_3 η)).trans
        (mul_le_mul_of_nonneg_right (by rw [he]; linarith [n_mul_bound.1]) h_const_rank)
    have hgs : sum_range_truncated_energy p n N a c = cone_error_sum p n N a c := rfl
    rw [hgs] at valuation_bound_estimate_discriminant_solution_decomposition
    linarith only [hcon, valuation_bound_estimate_discriminant_solution_decomposition, e6_weight_finset, e7_weight_finset, hT]
  have hc : Continuous fun δ : ℝ => T - (peirce_condition * δ + (p_adic_norm_formula h + cc * δ) * (cc * δ) +
      p_adic_norm_formula x * (√(cc * δ * (2 * p_adic_norm_formula h + cc * δ)) + cc * δ)) := by fun_prop
  have hf : Filter.Tendsto (fun δ : ℝ => T - (peirce_condition * δ + (p_adic_norm_formula h + cc * δ) * (cc * δ) +
      p_adic_norm_formula x * (√(cc * δ * (2 * p_adic_norm_formula h + cc * δ)) + cc * δ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds T) := by
    have := hc.tendsto 0
    simp only [mul_zero, zero_mul, add_zero, Real.sqrt_zero, sub_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine le_of_tendsto hf ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
  exact key δ hδ.1 hδ.2.le

end additive_combinatorics_sieve.Cone
