module

public import Proofs.submodule_step_filtration
public import Proofs.weight_shift_construction

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.integral_scaling_and_lax_approximation
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z : OnePoint K → weight_support_and_adic_conditions M) (s : OnePoint K)

omit [Infinite K] in
theorem step_function_order_preservation {M' : finite_strict_complete_distance.{0} K} (π : sub_module_morphism_matrix_step_filtration_foundations M M') {x : M.F} {y : M'.F}
    (h : ∀ a, π.app Unit (x.step a) ≤ y.step a) (R : ℕ) (a : ℝ) :
    π.app Unit ((step_function_truncate R x).step a) ≤ (step_function_truncate R y).step a := by
  simp only [step_function_truncate, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs
  exacts [le_top, h _, (π.hom_map_bot_hom_submodule_lattice_action_2 Unit).le]

theorem step_monotone_under_map {M' : finite_strict_complete_distance.{0} K} (π : sub_module_morphism_matrix_step_filtration_foundations M M') (Λ : chain_threshold_structure K) (z' : OnePoint K → weight_support_and_adic_conditions M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (f : ℕ) (a : ℝ) :
    π.app Unit ((frobenius_twist_evaluation Λ N z s f).step a) ≤ (frobenius_twist_evaluation Λ N z' s f).step a := by
  classical
  have hQ : Λ.Q f ≠ 0 := (Λ.q_positive f).ne'
  rw [frobenius_twist_evaluation, frobenius_twist_evaluation, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (inv_ne_zero hQ), step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (inv_ne_zero hQ)]
  refine π.app_le_step_of_nonzero_pair (construct_twisted_object Λ N z f) (construct_twisted_object Λ N z' f) rfl (fun v b => ?_) (pair_s_one_ne_zero _) _
  refine step_function_order_preservation π (fun c => ?_) _ b
  rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hQ, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hQ]
  obtain ⟨w, hw, e⟩ := Finset.mem_image.1 (Finset.equivFin _ |>.symm v).2
  refine hz _ ?_ _
  rwa [← e, chain_threshold_structure.up_down_id_one_point]

theorem lax {M' : finite_strict_complete_distance.{0} K} (π : sub_module_morphism_matrix_step_filtration_foundations M M') (z' : OnePoint K → weight_support_and_adic_conditions M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (a : ℝ) :
    π.app Unit ((limit_of_frobenius_twists p N z s).step a) ≤ (limit_of_frobenius_twists p N z' s).step a :=
  step_function_structure_entropy_decomposition_determinant.monotone_map_preserves_step_limit (π.app Unit).mono (fun _ _ h => π.realized_L_lipschitz h) (tendsto_partial_sum p N z s) (tendsto_partial_sum p N z' s)
    (step_monotone_under_map N z s π _ z' hz) a

theorem lax_weight_bound (V : weight_support_and_adic_conditions M) : ∑ v ∈ N, inner_product_form V (z v) ≤ inner_product_form V (limit_of_frobenius_twists p N z s) := by
  simpa only [dist_symm_normed_cone_structure V] using sum_eval_le_agg_eval p N z s V

theorem lax_commutes_with_projection (A : matrix_over_unit M) (hA : inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule A) (limit_of_frobenius_twists p N z s) ≤ ∑ v ∈ N, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule A) (z v)) :
    limit_of_frobenius_twists p N (fun v => step_projection A ⊥ bot_le (z v)) s = step_projection A ⊥ bot_le (limit_of_frobenius_twists p N z s) := by
  obtain ⟨π, hπ⟩ := exists_natural_transformation_A_bot A
  refine step_function_structure_entropy_decomposition_determinant.step_determines_element_orthogonal_pair_lattice_steps_2 (fun a => ?_) ?_
  · have := lax p N (fun v => step_projection A ⊥ bot_le (z v)) s π z (fun v _ b => by rw [step_commutes, hπ]; exact inf_le_left) a
    obtain ⟨T, hT⟩ := step_map_surjective_matrix_step_filtration_foundations A ⊥ bot_le Unit ((limit_of_frobenius_twists p N (fun v => step_projection A ⊥ bot_le (z v)) s).step a)
    rw [← hT, hπ, pi_unit_const] at this
    rw [← hT, ← meet_absorbs]
    exact (project_x A ⊥ bot_le Unit).mono this
  · simpa only [agg_component_eq_sum, step_projection_value_eq_diff, step_function_structure_entropy_decomposition_determinant.step_fun_bot_equals_zero, inner_zero_right_normed_cone_structure_2, sub_zero] using hA

theorem lax_morphism_inequality {M' : finite_strict_complete_distance.{0} K} {J : Type} (A : J → matrix_over_unit M) (ρ : ∀ j, sub_module_morphism_matrix_step_filtration_foundations (product_matroid (A j) ⊥ bot_le) M')
    (full_step_window_sub : matrix_over_unit M → matrix_over_unit M') (hgr : ∀ S H, full_step_window_sub S ≤ H ↔ ∀ j, (ρ j).app Unit (project_x (A j) ⊥ bot_le Unit S) ≤ H)
    (hA : ∀ j, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (A j)) (limit_of_frobenius_twists p N z s) ≤ ∑ v ∈ N, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (A j)) (z v))
    (z' : OnePoint K → weight_support_and_adic_conditions M') (hz : ∀ v a, (z' v).step a = full_step_window_sub ((z v).step a)) (a : ℝ) :
    full_step_window_sub ((limit_of_frobenius_twists p N z s).step a) ≤ (limit_of_frobenius_twists p N z' s).step a := by
  refine (hgr _ _).2 fun j => ?_
  rw [← step_commutes, ← lax_commutes_with_projection p N z s (A j) (hA j)]
  exact lax p N _ s (ρ j) z' (fun v _ b => (hgr _ _).1 (hz v b).ge j) a

theorem lax_bounded_by_scaled_radius {R : ℝ} (hz : ∀ v ∈ N, (z v).bounded_support_step R) : (limit_of_frobenius_twists p N z s).bounded_support_step (N.card * R) := by
  have const : ∀ c : ℝ, limit_of_frobenius_twists p N (fun _ => (step_function_structure_entropy_decomposition_determinant.const c : weight_support_and_adic_conditions M)) s = step_function_structure_entropy_decomposition_determinant.const (N.card * c) := fun c => by
    have := agg_linear_map p N (fun _ => (0 : weight_support_and_adic_conditions M)) s fun _ => c
    simpa only [agg_zero_eq_zero, step_function_structure_entropy_decomposition_determinant.zero_add_const_eq_const, Finset.sum_const, nsmul_eq_mul] using this
  refine step_function_structure_entropy_decomposition_determinant.bounded_steps_iff_const_bound.2 ⟨fun a => ?_, fun a => ?_⟩
  · rw [← mul_neg, ← const]
    exact agg_step_monotone p N _ _ s (fun v boolean_component_weight => (step_function_structure_entropy_decomposition_determinant.bounded_steps_iff_const_bound.1 (hz v boolean_component_weight)).1) a
  · rw [← const]
    exact agg_step_monotone p N _ _ s (fun v boolean_component_weight => (step_function_structure_entropy_decomposition_determinant.bounded_steps_iff_const_bound.1 (hz v boolean_component_weight)).2) a

theorem lax_distance_squared_bound {R : ℝ} (hR : 0 ≤ R) (hz : ∀ v ∈ N, (z v).bounded_support_step R) (O : matrix_over_unit M) :
    dist (step_projection ⊤ O le_top (limit_of_frobenius_twists p N z s)) (limit_of_frobenius_twists p N (fun v => step_projection ⊤ O le_top (z v)) s) ^ 2 ≤
      2 * (N.card * R) * (2 * ∑ v ∈ N, poly_resultant (z v)) * √(finite_strict_complete_distance.log_cubed_bound O) := by
  obtain ⟨π, hπ⟩ := exists_natural_transformation_top_B O
  have le := lax p N z s π (fun v => step_projection ⊤ O le_top (z v)) fun v _ a => by rw [hπ, step_commutes]
  rw [hπ] at le
  refine (step_function_structure_entropy_decomposition_determinant.dist_sq_bound_bounded_steps (preserved_under_step _ _ _ (lax_bounded_by_scaled_radius p N z s hz))
    (lax_bounded_by_scaled_radius p N _ s fun v boolean_component_weight => preserved_under_step _ _ _ (hz v boolean_component_weight)) le).trans ?_
  rw [mul_assoc (2 * _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h_norm_eq : poly_resultant (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule O) = √(finite_strict_complete_distance.log_cubed_bound O) := by
    rw [← finite_strict_complete_distance.val_unfold, ← step_function_structure_entropy_decomposition_determinant.norm_sq_of_L_eq_val, Real.sqrt_sq (norm_nonneg_normed_cone_structure_2 _)]
  have h₁ : inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule O) (limit_of_frobenius_twists p N z s) ≤ √(finite_strict_complete_distance.log_cubed_bound O) * ∑ v ∈ N, poly_resultant (z v) :=
    (le_abs_self _).trans ((inner_le_norm_mul_norm_normed_cone_structure_2 _ _).trans
      (h_norm_eq ▸ mul_le_mul_of_nonneg_left (norm_agg_le_sum_norm p N z s) (norm_nonneg_normed_cone_structure_2 _)))
  have h₂ : -∑ v ∈ N, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule O) (z v) ≤ √(finite_strict_complete_distance.log_cubed_bound O) * ∑ v ∈ N, poly_resultant (z v) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => (neg_le_abs _).trans (h_norm_eq ▸ inner_le_norm_mul_norm_normed_cone_structure_2 _ _)
  simp only [agg_component_eq_sum, step_projection_value_eq_diff, step_function_structure_entropy_decomposition_determinant.step_fun_top_equals_const_one, step_function_structure_entropy_decomposition_determinant.pairing_const_left, one_mul, Finset.sum_sub_distrib]
  linarith

omit [Infinite K] in
theorem approximate_scaled_projection {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∑ v ∈ N, dist (z v) ((z v).is_unit_dilation A) < ε := by
  have := tendsto_finsetSum N fun v _ => step_function_structure_entropy_decomposition_determinant.truncation_converges_orthogonal_pair_lattice_steps (z v)
  rw [Finset.sum_const_zero] at this
  obtain ⟨n, hn⟩ := (this.eventually_lt_const hε).exists
  exact ⟨n, hn⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.integral_scaling_and_lax_approximation
