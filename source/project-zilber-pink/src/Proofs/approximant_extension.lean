module

public import Proofs.one_point_gauss_lift
import Proofs.one_point_mobius_action
import Proofs.orthogonal_map_distance
import Proofs.step_function_lattice_metric

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p]
  [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
open full_equivalence_data one_point_action_gl_transform
variable [IsAlgClosed K] (hM : M.lift_sum_formula = 1) (X : full_equivalence_data a)
include hM
theorem exists_approximant_with_properties {ε : ℝ} (hε : 0 < ε) : ∃ j₀ j_lower_bound, ∀ j ≥ j₀, ∀ ϱ ≥ j_lower_bound, ∀ θ ∈ Set.Ico (0 : ℝ) 1,
    ∃ Φ : approximation_structure_probabilistic_independence_bounds X ε, Φ.H = X.evaluate_component_probabilistic_independence_bounds j θ ϱ ∧ (∀ Z, Φ.transcendence_setup_transcendence_approximation_main 0 Z) ∧ (∀ Y, Φ.tree_node_tree_pullback_submodule ε Y) ∧ Φ.filter_structure_shift_lift_convexity 0 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have e₁ := continuous_vanishing_at_zero (E := fun η => 2 * η * p_adic_norm_formula X.compose_with_map) (by fun_prop) (by simp) hε
  have e₂ := continuous_vanishing_at_zero (E := fun η => 4 * (p + 1) * η * p_adic_norm_formula X.compose_with_map) (by fun_prop)
    (by simp) hε
  have e₃ := continuous_vanishing_at_zero (E := fun η => (p + 1) * (2 * η * p_adic_norm_formula X.compose_with_map) +
    p * (2 * η * p_adic_norm_formula (X.f 0) + η ^ 2) + 2 * ((2 * p + 1) * η) * ((p + 1) * p_adic_norm_formula X.compose_with_map +
      p * p_adic_norm_formula (X.f 0)) + ((2 * p + 1) * η) ^ 2) (by fun_prop) (by simp) hε
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (e₁.and (e₂.and e₃))
  obtain ⟨j₀, sieve_bound_2⟩ := eventually_atTop.1 ((tendsto_order.1
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_pow_atTop_atTop_of_one_lt hp))).2
      (δ / 2) (half_pos hδ))
  obtain ⟨j_lower_bound, h_eventually_bound_2⟩ := eventually_atTop.1
    ((tendsto_order.1 (step_function_structure_entropy_decomposition_determinant.shift_approximates_x (X.f 0))).2 (δ / 2) (half_pos hδ))
  refine ⟨j₀, j_lower_bound, fun j hj ϱ h_kernel_cond θ hθ => ?_⟩
  have hF := approximation_data_exists_one_point_action_gl_transform hM X j hθ ϱ
  obtain ⟨b₁, b₂, b₃⟩ := hsub ⟨add_pos_of_nonneg_of_pos dist_nonneg
    (div_pos two_pos (pow_pos (one_pos.trans hp) j)), by linarith [sieve_bound_2 j hj, h_eventually_bound_2 ϱ h_kernel_cond]⟩
  refine ⟨{
    H := of_mem_x X j (choose_valuation_data p X.weight_inverse_exists j θ ϱ)
    module_map_eq g v boolean_component_weight := hF.action_commutes_with_construction_approximation_error_bounds_2 g boolean_component_weight
    h_map_smul r v hr := invariant_under_scalar_mult X j _ hr v
    tail A := (dist_preserved_under_construction X j _ A).trans_le (le_add_of_nonneg_right hε.le)
    norm := by simp [norm_eq_X_norm, hε.le]
    mean := by simp [is_zero_one_point_action_gl_transform, hε.le]
    phi_from_scaled i hi := (hF.phi_from_scaled i hi).trans b₁
    h_bound_13 := hF.abs_sum_minus_norm_sq_bound.trans b₁
    lift_additivity_formula := hF.lift_additivity_formula.trans (by linarith) }, rfl, fun Z one_point_weighted_sum_probabilistic_independence_bounds => ?_, fun Y hY => ?_,
    fun N φ hφ n n' hn hk => ?_⟩
  · simpa using hF.to_nat_primrec one_point_weighted_sum_probabilistic_independence_bounds
  · linarith [hF.projection_2 hY, le_mul_of_one_le_right hε.le
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg_normed_cone_structure_3 _)) : 1 ≤ (1 + p_adic_norm_formula (Y.f 0 ⊞₂ X.h 0)) ^ 2)]
  · simpa using sum_bound_under_homomorphism X j θ ϱ φ (hφ Unit) hn hk

theorem shifted_eval_equals_transformed (j θ ϱ) : X.evaluate_component_probabilistic_independence_bounds j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V' =
    (lift_to_probabilistic_independence_bounds X.half_sum_def).proj_map_x j (0 : K) (choose_valuation_data p X.weight_inverse_exists j θ ϱ) := by
  have key := shift_invariance_of_constructed_object (c := choose_valuation_data p X.weight_inverse_exists j θ ϱ) j (0 : K) X.V_V_prime_orthogonal
    (fun s => (X.reflexive_bounded_linear_combination_extremality.equivalent_pair_V_orthogonality s).1) (relation_preserved_under_construction_probabilistic_independence_bounds X.weight_inverse_exists j θ ϱ (v_is_v X))
    (relation_preserved_under_construction_probabilistic_independence_bounds X.weight_inverse_exists j θ ϱ (pairwise_condition_holds_zero_v_prime X)) (1 / 2 : ℝ≥0)
  have sum_type_family : (fun s => X.half_sum_def s ⊞₂ (1 / 2 : ℝ≥0) • X.V) = fun s => X.F (param_to_point (e p 0) s) := by
    funext s; rw [euler_factorial_zero_eval]; exact (X.half_convolution_decomposition s).1
  rwa [sum_type_family, mul_one_div] at key

theorem action_preserves_transformed_eval (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.h 1) (X.f 1)) (j θ ϱ) :
    a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) (X.dual_rep.evaluate_component_probabilistic_independence_bounds j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.dual_rep.V') =
      (lift_to_probabilistic_independence_bounds X.half_sum_def).proj_map_x j (0 : K) (choose_valuation_data p h j θ ϱ) := by
  obtain ⟨γ, hinf, hγ⟩ := scaling_matrix_fixes_infinity (neg_ne_zero.2 (one_ne_zero : (1 : ZMod p) ≠ 0))
  have hz : a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) (X.dual_rep.f 0) = X.h 1 := by rw [f_eq_h_of_f, swap_action_on_h]; rfl
  have hz' : a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) (X.dual_rep.h 0) = X.f 1 := by rw [h_eq_f_of_h, swap_action_on_X_f]; rfl
  have h' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) (X.dual_rep.f 0))
      (a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) (X.dual_rep.h 0)) := hz ▸ hz' ▸ h
  have hc := homomorphism_commutes_with_construction (p := p) X.dual_rep.weight_inverse_exists j θ ϱ (a.hom (swap_as_eventually_basis_fixing_element p 0 1)) (a.theta_log_map (swap_as_eventually_basis_fixing_element p 0 1) Unit) h'
  rw [respects_equivalence_one_point_action_gl_transform h h' hz.symm hz'.symm, shifted_eval_equals_transformed hM X.dual_rep, group_action_on_matroid.to_module_map,
    commutes_with_morphism (p := p) _ _ _ _ _ _ _ hc.1 hc.2]
  have sum_type_family : (fun s => finite_strict_complete_distance.lift_filter_from_submodule _ _ (X.dual_rep.half_sum_def s)) = fun s => X.half_sum_def (γ • s) :=
    funext (negation_matrix_action_on_vector X hinf hγ)
  rw [sum_type_family, ← embed_zero_teichmuller_lift_aggregation (K := K) (p := p), cocycle_gl_action_equivariance, hγ, mul_zero]
  rfl

theorem approximation_structure_probabilistic_independence_bounds.exists_approximation_with_small_disagreement {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ (Φ : approximation_structure_probabilistic_independence_bounds X η) (c : matrix_step_filtration_foundations.pair_with_step_bound M),
    (∀ g, a.to_module_map (reindex_hom_x p nat_succ_embedding g) c.z = c.z ∧ a.to_module_map (reindex_hom_x p nat_succ_embedding g) c.z' = c.z') →
    (∀ i ≤ 1, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' (X.f i) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' (X.h i)) →
    ∃ Φ' : approximation_structure_probabilistic_independence_bounds X ε, (∀ v, Φ'.H v = c.map_gen_x.to_module_map (Φ.H v)) ∧ ∀ δ, Φ.filter_structure_shift_lift_convexity δ → Φ'.filter_structure_shift_lift_convexity δ := by
  have e₁ := continuous_vanishing_at_zero (E := fun η => 3 * η) (by fun_prop) (by simp) hε
  have e₂ := continuous_vanishing_at_zero (E := fun η => η + 2 * ((p + 1) * √(2 * η)) *
    ((p + 1) * (p_adic_norm_formula X.compose_with_map + η + p_adic_norm_formula (X.f 0)))) (by fun_prop) (by simp) hε
  obtain ⟨η, ⟨b₁, b₂⟩, hη⟩ := ((e₁.and e₂).and self_mem_nhdsWithin).exists
  refine ⟨η, hη, fun Φ c inv transitive_via => ?_⟩
  have hc : good_configuration_one_point_action_gl_transform X c := ⟨inv, transitive_via⟩
  refine ⟨{
    H := fun v => c.map_gen_x.to_module_map (Φ.H v)
    module_map_eq g v boolean_component_weight := by rw [hc.map_commutes_with_reindex_action, Φ.module_map_eq g v boolean_component_weight]
    h_map_smul r v hr := by rw [Φ.h_map_smul r v hr]
    tail A := by
      have e := step_function_structure_entropy_decomposition_determinant.soft_threshold_distance_squared A (c.map_gen_x.to_module_map Φ.H₀)
      rw [inverse_isometry_preserves_probabilistic_independence_bounds_3, ← step_function_structure_entropy_decomposition_determinant.soft_threshold_distance_squared, sq_eq_sq₀ dist_nonneg dist_nonneg] at e
      linarith [Φ.tail A]
    norm := by rw [inverse_isometry_preserves_norm]; linarith [Φ.norm]
    mean := by rw [inverse_isometry_preserves_probabilistic_independence_bounds_2]; linarith [Φ.mean]
    phi_from_scaled i hi := (hc.phi_from_scaled Φ i hi).trans (by linarith)
    h_bound_13 := (hc.abs_sum_minus_norm_sq_bound Φ).trans (by linarith)
    lift_additivity_formula := (hc.lift_additivity_formula Φ hM).trans (by linarith) }, fun _ => rfl,
    fun δ hs N φ hφ n n' hn hk =>
      (hs N φ hφ n n' hn hk).trans (monotone_map_preserves_distance c φ (hφ Unit) hn hk _)⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
