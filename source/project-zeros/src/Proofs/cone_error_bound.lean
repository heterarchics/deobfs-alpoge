module
public import Proofs.cone_sum_bounds
public import Proofs.cone_relation_decomposition
public import Proofs.cone_measure_decomposition
public import Proofs.cone_measure_decomposition_2
public import Proofs.measurable_cone_partition
public import Proofs.cone_entropy_interpolation
public import Proofs.cone_variance_bound
public import Proofs.cone_evaluation_bounds_2
public import Proofs.cone_membership_construction
public import Proofs.constant_function_avg
public import Proofs.cone_integral_decompose
public import Proofs.cone_partition_distance
public import Proofs.approximation_perturbation_bound
public import Proofs.p_adic_grid_measure
public import Proofs.truncated_energy_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
open additive_combinatorics_sieve.Cone.cone_integral_insert_and_membership additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds additive_combinatorics_sieve.approximation_error_and_energy_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : product_finite_type → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : product_finite_type → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : product_finite_type → ZMod (p ^ n)}

def cone_construction_cone_evaluation_decomposition_3 (S : zeta_measure_structure D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (y₀ : W.M.F) (E₁ E₂ : product_finite_type → ZMod (p ^ n)) : linear_recurrence_and_polynomial_bounds p W.M :=
  cone_element_from_finset N fun w => cone_construction_cone_evaluation_decomposition_2 S n (a w) (c w) E₁ E₂ w ⊞₂ y₀

def cone_error_sum (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, integral_single p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_defect_term N (a - c) m))

theorem cone_main_inequality_cone_evaluation_decomposition_3 (hW : prime_interval_and_condition_prop) (ha : ∀ w, decreasing_truncated_sequence_prop n (a w)) (hc : ∀ w, decreasing_truncated_sequence_prop n (c w))
    (hac : ∀ w m, ∀ μ ∈ open_interval_one_to_p p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ) (intro_hypothesis_7 : cone_integral_difference p n N a c = 0)
    (hk : 3 ≤ N.card) (hE : uniform_random_variable (shifted_pair E₁ E₂)) (one_point_weighted_sum_probabilistic_independence_bounds : Indep (shifted_pair E₁ E₂) Z) (hy₀ : is_nonpositive_on_special_set y₀ ∧ stabilizer_of_coloring Z y₀) (boolean_component_weight : v ∉ N) (hF : cone_relation E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : product_finite_type → Δ'} (hZ' : Indep L Z') :
    t * top_val p n (cone_lower_bound_cone_evaluation_decomposition_2 N a c) +
        ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_defect_term N (a - c) m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => min t μ.toNNReal) +
        N.card * t * inner_product_form (kernel_quotient_path_construction W (shifted_pair L Z')) y₀ - 3 * t * cone_error_sum p n N a c / (N.card - 2) ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (t • kernel_quotient_path_construction W (shifted_pair L Z')) (cone_construction_cone_evaluation_decomposition_3 S n N a c y₀ E₁ E₂) := by
  classical
  obtain ⟨alg_closure_zmod_p_unitary_approximation_setup, h_eta_2⟩ := main_energy_inequality_approximation_error_and_energy_bounds S (y₀ := y₀) hW ha hc hac hk hE boolean_component_weight hF t hZ'
  obtain ⟨T, hT⟩ : ∃ T, T = t * top_val p n (cone_lower_bound_cone_evaluation_decomposition_2 N a c) +
        ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_defect_term N (a - c) m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => min t μ.toNNReal) +
        N.card * t * inner_product_form (kernel_quotient_path_construction W (shifted_pair L Z')) y₀ - 3 * t * cone_error_sum p n N a c / (N.card - 2) := ⟨_, rfl⟩
  rw [← hT]
  have H := cone_map_composition_cone_evaluation_decomposition N fun w => cone_construction_cone_evaluation_decomposition_2 S n (a w) (c w) E₁ E₂ w ⊞₂ y₀
  have hh : cone_construction_cone_evaluation_decomposition_3 S n N a c y₀ E₁ E₂ = cone_element_from_finset N fun w => cone_construction_cone_evaluation_decomposition_2 S n (a w) (c w) E₁ E₂ w ⊞₂ y₀ := rfl
  rw [hh]
  set h := cone_element_from_finset N fun w => cone_construction_cone_evaluation_decomposition_2 S n (a w) (c w) E₁ E₂ w ⊞₂ y₀ with h_sum_eq_7
  set x := t • kernel_quotient_path_construction W (shifted_pair L Z') with h_x_def
  have hs : onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v ∉ N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) := (Finset.mem_map' _).not.mpr boolean_component_weight
  have hfh : h.support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p ((0 : ZMod p) : OnePoint (ZMod p))) =
      cone_construction_cone_evaluation_decomposition_2 S n (cone_upper_bound N a c) (cone_lower_bound_cone_evaluation_decomposition_2 N a c) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) ⊞₂
        fibonacci_map_zmod_p p N (fun _ => y₀) ((0 : ZMod p) : OnePoint (ZMod p)) := by
    rw [h_sum_eq_7, cone_max_via_embedding]
    have hw := cone_convolution_distance_bound S hW ha hc hac hk hE one_point_weighted_sum_probabilistic_independence_bounds (y := fun _ => y₀) (fun _ _ => hy₀.2)
      ((0 : ZMod p) : OnePoint (ZMod p))
    rw [intro_hypothesis_7] at hw
    exact dist_eq_zero.1 (le_antisymm (by nlinarith [dist_nonneg (x := fibonacci_map_zmod_p p N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a v) (c v) E₁ E₂ v ⊞₂ y₀) ((0 : ZMod p) : OnePoint (ZMod p))) (y := cone_construction_cone_evaluation_decomposition_2 S n (cone_upper_bound N a c) (cone_lower_bound_cone_evaluation_decomposition_2 N a c) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) ⊞₂ fibonacci_map_zmod_p p N (fun _ => y₀) ((0 : ZMod p) : OnePoint (ZMod p)))]) dist_nonneg)
  obtain ⟨R, r_nonneg⟩ : ∃ R, R = √(2 * n * (inverse_measure_on_Ico p).real Set.univ) := ⟨_, rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ cc : ℝ, cc = N.card * R + R * (2 * N.card) := ⟨_, rfl⟩
  have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → T - (alg_closure_zmod_p_unitary_approximation_setup * δ + (norm_from_origin h + cc * δ) * (cc * δ) +
      norm_from_origin x * (√(cc * δ * (2 * norm_from_origin h + cc * δ)) + cc * δ)) ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) x h := by
    intro δ hδ hδ1
    obtain ⟨ι, hι, U, a', c', h_chi_mul, pairwise_disjoint_x, hUc, hlo, hst, hint, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, -, hconst, -⟩ :=
      cone_partition_approximation hW ha hc hac hδ (Fin.elim0 : Fin 0 → ℝ → ℝ) (fun k => k.elim0)
    have ha' : ∀ w, decreasing_truncated_sequence_prop n (a' w) := fun w => (hst w).1
    have hc' : ∀ w, decreasing_truncated_sequence_prop n (c' w) := fun w => (hst w).2
    obtain ⟨γ, φ, hγ, hφ, sieve_nonzero_cond, hfin, last_component_7, h_red⟩ := cone_main_existence_bound_cone_evaluation_decomposition_2 S hW ha' hc' hint hk hE h_chi_mul pairwise_disjoint_x hUc
      (fun v _ m i => hconst v m i) one_point_weighted_sum_probabilistic_independence_bounds (y := fun _ => y₀) (fun _ _ => hy₀.2)
    have hUI : ∀ i, U i ⊆ open_interval_one_to_p p := fun i => hUc ▸ Set.subset_iUnion U i
    obtain ⟨hsfin, -, -, h_degree_2⟩ := cone_main_existence_and_bound S hW hk hE h_chi_mul pairwise_disjoint_x hUI γ hγ hφ
    have valuation_bound_estimate_discriminant_solution_decomposition := h_eta_2 δ hδ hδ1 ι U a' c' γ φ h_chi_mul pairwise_disjoint_x hUc hlo hst hint nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hγ hφ sieve_nonzero_cond
    have H' := cone_map_composition_cone_evaluation_decomposition N fun w => cone_construction_cone_evaluation_decomposition_2 S n (a' w) (c' w) E₁ E₂ w ⊞₂ y₀
    beta_reduce at H H' h_red
    set h' := cone_element_from_finset N fun w => cone_construction_cone_evaluation_decomposition_2 S n (a' w) (c' w) E₁ E₂ w ⊞₂ y₀ with h_map_def
    set η := cone_measure_def S n N U γ φ E₁ E₂ ⊞₂ cone_element_from_finset N fun _ => y₀ with eta_def_3
    have hA : norm_from_origin η ^ 2 + (∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) *
            martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) x (cone_normalized_average S n N (U q.2) q.1 E₁ E₂) +
          inner_product_form x (cone_construction_cone_evaluation_decomposition_2 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) + inner_product_form x ((N.card : ℝ≥0) • y₀)) ≤
        martingale_type_via_monotone_linear_growth.divisibility_relation (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v =>
          cone_construction_cone_evaluation_decomposition_2 S n (a' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (c' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) E₁ E₂
            (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) ⊞₂ y₀) η + martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) x η := by
      have h1 := h_red ((0 : ZMod p) : OnePoint (ZMod p))
      have h2 := h_degree_2 (insert (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p))) (Function.update (fun v =>
        cone_construction_cone_evaluation_decomposition_2 S n (a' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (c' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) E₁ E₂
          (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) ⊞₂ y₀) (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) x)
      have h3 := martingale_type_via_monotone_linear_growth.superadditive (insert (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p))) (Function.update (fun v =>
        cone_construction_cone_evaluation_decomposition_2 S n (a' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (c' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) E₁ E₂
          (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) ⊞₂ y₀) (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) x) hsfin (cone_map_composition_cone_evaluation_decomposition N fun _ => y₀).fin
      simp only [insert_split hs, mul_add, Finset.sum_add_distrib] at h2 h3
      rw [constant_function_average_equals_scaled_element, martingale_type_via_monotone_linear_growth.eval_eq_integral_on_sub] at h3
      rw [martingale_type_via_monotone_linear_growth.eval_eq_integral_on_sub] at h2
      rw [constant_function_average_equals_scaled_element] at h1
      rw [← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 η (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p ((0 : ZMod p) : OnePoint (ZMod p))), eta_def_3,
        last_component_7 ((0 : ZMod p) : OnePoint (ZMod p))]
      rw [constant_function_average_equals_scaled_element]
      linarith
    have hD : norm_from_origin η ^ 2 ≤ martingale_type_via_monotone_linear_growth.divisibility_relation (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v =>
        cone_construction_cone_evaluation_decomposition_2 S n (a' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (c' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) E₁ E₂
          (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) ⊞₂ y₀) η := by
      have h1 := h_red ((0 : ZMod p) : OnePoint (ZMod p))
      have h2 := h_degree_2 (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v =>
        cone_construction_cone_evaluation_decomposition_2 S n (a' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (c' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) E₁ E₂
          (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) ⊞₂ y₀)
      have h3 := martingale_type_via_monotone_linear_growth.superadditive (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v =>
        cone_construction_cone_evaluation_decomposition_2 S n (a' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (c' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) E₁ E₂
          (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) ⊞₂ y₀) hsfin (cone_map_composition_cone_evaluation_decomposition N fun _ => y₀).fin
      rw [← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 η (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p ((0 : ZMod p) : OnePoint (ZMod p))), eta_def_3,
        last_component_7 ((0 : ZMod p) : OnePoint (ZMod p))]
      linarith
    have hσ : ∑ v ∈ N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p),
        dist (cone_construction_cone_evaluation_decomposition_2 S n (a (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (c (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) E₁ E₂
          (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) ⊞₂ y₀)
          (cone_construction_cone_evaluation_decomposition_2 S n (a' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (c' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) E₁ E₂
          (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) ⊞₂ y₀) ≤ N.card * (R * δ) := by
      rw [Finset.sum_map]
      simp only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point]
      have := perturbation_distance_sum_bound S (N := N) ha hc ha' hc' hE hδ.le nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat y₀
      rw [r_nonneg]
      exact this
    have hρ : dist (h.support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (η.support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p ((0 : ZMod p) : OnePoint (ZMod p)))) ≤ R * (2 * N.card * δ) := by
      rw [hfh, eta_def_3, last_component_7 ((0 : ZMod p) : OnePoint (ZMod p))]
      refine (normed_smul_metric_space.op_lipschitz _ _ _ _).trans ?_
      rw [dist_self, add_zero, r_nonneg]
      exact construction_distance_under_perturbation S hW ha hc hac ha' hc' hint hE hδ.le nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _
    have hcon := pointwise_bound_transfer (h := h) H' hfin (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) x hA
    have hdi := dist_bound_via_finset_sum H H' hfin hD
    have h_shifted_eval := H.limit_is_lipschitz H'
    beta_reduce at hdi h_shifted_eval
    have he : cc * δ = N.card * (R * δ) + R * (2 * N.card * δ) := by rw [hcc]; ring
    have h_integrally_closed : 0 ≤ R := r_nonneg ▸ Real.sqrt_nonneg _
    have h_sigma_exists : 0 ≤ (N.card : ℝ) * (R * δ) := by positivity
    have h_delta_bound_3 : 0 ≤ R * (2 * N.card * δ) := by positivity
    have h_const_rank : 0 ≤ cc * δ := by rw [he]; positivity
    have n_mul_bound : norm_from_origin η ≤ norm_from_origin h + R * (2 * N.card * δ) ∧ norm_from_origin h ≤ norm_from_origin η + R * (2 * N.card * δ) := by
      rw [← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 η (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p ((0 : ZMod p) : OnePoint (ZMod p))),
        ← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 h (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p ((0 : ZMod p) : OnePoint (ZMod p)))]
      have t1 := dist_triangle (η.support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (h.support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p ((0 : ZMod p) : OnePoint (ZMod p)))) 0
      have t2 := dist_triangle (h.support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (η.support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p ((0 : ZMod p) : OnePoint (ZMod p)))) 0
      have bound_on_bind_one_pow_lie_lattice_entry_bounds := dist_comm (h.support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p ((0 : ZMod p) : OnePoint (ZMod p))))
        (η.support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p ((0 : ZMod p) : OnePoint (ZMod p))))
      unfold normed_smul_metric_space.norm_from_origin
      constructor <;> linarith
    have norm_triangle_bound : norm_from_origin h' ≤ norm_from_origin h + N.card * (R * δ) := by
      have t := dist_triangle h' h 0
      have bound_on_bind_one_pow_lie_lattice_entry_bounds := dist_comm h h'
      unfold normed_smul_metric_space.norm_from_origin
      linarith
    have d1 : norm_from_origin h' - norm_from_origin η ≤ cc * δ := by rw [he]; linarith [n_mul_bound.2]
    have main_theorem_chain_2_main_implication_chains : norm_from_origin h' ^ 2 - norm_from_origin η ^ 2 ≤ cc * δ * (2 * norm_from_origin h + cc * δ) := by
      have d2 : 0 ≤ norm_from_origin h' + norm_from_origin η := add_nonneg (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)
      have d3 : norm_from_origin h' + norm_from_origin η ≤ 2 * norm_from_origin h + cc * δ := by rw [he]; linarith [n_mul_bound.1]
      nlinarith [mul_le_mul_of_nonneg_right d1 d2, mul_le_mul_of_nonneg_left d3 h_const_rank]
    have main_theorem_chain_3_main_implication_chains := Real.sqrt_le_sqrt main_theorem_chain_2_main_implication_chains
    have hypotheses_implication_chain : dist η h ≤ √(cc * δ * (2 * norm_from_origin h + cc * δ)) + cc * δ := by
      have : (N.card : ℝ) * (R * δ) ≤ cc * δ := by rw [he]; linarith
      linarith
    have e6_weight_finset := mul_le_mul_of_nonneg_left hypotheses_implication_chain (norm_nonneg_normed_cone_structure_3 x)
    have e7_weight_finset : norm_from_origin η * (norm_from_origin h' - norm_from_origin η) ≤ (norm_from_origin h + cc * δ) * (cc * δ) :=
      (mul_le_mul_of_nonneg_left d1 (norm_nonneg_normed_cone_structure_3 η)).trans
        (mul_le_mul_of_nonneg_right (by rw [he]; linarith [n_mul_bound.1]) h_const_rank)
    have hgs : sum_range_truncated_energy p n N a c = cone_error_sum p n N a c := rfl
    rw [hgs] at valuation_bound_estimate_discriminant_solution_decomposition
    linarith only [hcon, valuation_bound_estimate_discriminant_solution_decomposition, e6_weight_finset, e7_weight_finset, hT]
  have hc : Continuous fun δ : ℝ => T - (alg_closure_zmod_p_unitary_approximation_setup * δ + (norm_from_origin h + cc * δ) * (cc * δ) +
      norm_from_origin x * (√(cc * δ * (2 * norm_from_origin h + cc * δ)) + cc * δ)) := by fun_prop
  have hf : Filter.Tendsto (fun δ : ℝ => T - (alg_closure_zmod_p_unitary_approximation_setup * δ + (norm_from_origin h + cc * δ) * (cc * δ) +
      norm_from_origin x * (√(cc * δ * (2 * norm_from_origin h + cc * δ)) + cc * δ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds T) := by
    have := hc.tendsto 0
    simp only [mul_zero, zero_mul, add_zero, Real.sqrt_zero, sub_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine le_of_tendsto hf ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
  exact key δ hδ.1 hδ.2.le

end additive_combinatorics_sieve.Cone
