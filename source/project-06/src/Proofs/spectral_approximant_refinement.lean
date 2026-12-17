module

public import Proofs.gauss_sum_one_point_action_2
import Proofs.one_point_shift_invariant
import Proofs.shifted_proximity_bounds
import Proofs.modular_lattice_step_metric

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
open full_equivalence_data one_point_action_gl_transform
variable [IsAlgClosed K] (hM : M.top_val = 1) (X : full_equivalence_data a)
include hM
theorem existence_of_approximant_with_properties {ε : ℝ} (hε : 0 < ε) : ∃ j₀ j_lower_bound, ∀ j ≥ j₀, ∀ ϱ ≥ j_lower_bound, ∀ θ ∈ Set.Ico (0 : ℝ) 1,
    ∃ Φ : approximation_structure_probabilistic_independence_bounds X ε, Φ.H = X.evaluate_component_probabilistic_independence_bounds j θ ϱ ∧ (∀ Z, Φ.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 0 Z) ∧ (∀ Y, Φ.tree_node_tree_pullback_submodule ε Y) ∧ Φ.filter_structure_shift_lift_convexity 0 := by
  have hS := norm_nonneg_normed_cone_structure_2 X.compose_with_map
  obtain ⟨η, mul_decay_bound, mul_decay_le, hη⟩ := ((continuous_vanishes_near_zero (E := fun η => 4 * (p + 1) * η * poly_resultant X.compose_with_map)
    (by fun_prop) (by simp) hε).and ((continuous_vanishes_near_zero (E := fun η =>
      (p + 1) * (2 * η * poly_resultant X.compose_with_map) + p * (2 * η * poly_resultant (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * poly_resultant X.compose_with_map + p * poly_resultant (X.f 0)) + ((2 * p + 1) * η) ^ 2)
    (by fun_prop) (by simp) hε).and self_mem_nhdsWithin)).exists
  have hη : 0 < η := hη
  have mul_succ_bound : 2 * η * poly_resultant X.compose_with_map ≤ ε := by nlinarith [mul_nonneg hη.le hS, Nat.cast_nonneg (α := ℝ) p]
  have digit_weight : Tendsto (fun j : ℕ => 2 / (p : ℝ) ^ j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop 2
  obtain ⟨j₀, sieve_bound⟩ := eventually_atTop.1 (digit_weight.eventually (eventually_le_nhds (half_pos hη)))
  obtain ⟨j_lower_bound, h_eventually_bound_2⟩ :=
    eventually_atTop.1 ((step_function_structure_entropy_decomposition_determinant.truncation_converges_orthogonal_pair_lattice_steps (X.f 0)).eventually (eventually_le_nhds (half_pos hη)))
  refine ⟨j₀, j_lower_bound, fun j hj ϱ h_kernel_cond θ hθ => ?_⟩
  have submodule_family_from_aux := approximation_exists_one_point_action_gl_transform hM X j hθ ϱ
  have le : dist (X.f 0) ((X.f 0).is_unit_dilation ϱ) + 2 / p ^ j ≤ η := by linarith [sieve_bound j hj, h_eventually_bound_2 ϱ h_kernel_cond]
  have h : approximation_conditions_one_point_action_gl_transform X j (choose_valuation_data p X.H_dominates_image j θ ϱ) η := ⟨submodule_family_from_aux.inv, submodule_family_from_aux.step_bound_transfer, submodule_family_from_aux.of_target.trans le, submodule_family_from_aux.valuation_inequality_via_constant_substitution.trans le⟩
  refine ⟨{ H := scaled_approximation X j (choose_valuation_data p X.H_dominates_image j θ ϱ)
            module_map_eq := fun g _ => h.equivariance_under_group g
            H_nnreal_smul := fun _ v hr => scalar_invariance_one_point_action_gl_transform X j _ hr v
            tail := fun A => by rw [distance_preserved_one_point_action_gl_transform]; linarith
            norm := by rw [at_identity_one_point_action_gl_transform_3, sub_self, abs_zero]; exact hε.le
            mean := by rw [vanishes_one_point_action_gl_transform, abs_zero]; exact hε.le
            eval_with_bound := fun i hi => (h.eval_with_bound i hi).trans mul_succ_bound
            h_bound_6 := h.quadratic_sum_bound.trans mul_succ_bound
            half_module := h.half_module.trans (add_le_add le_rfl mul_decay_le) }, rfl, fun Z morphism_evaluation_at_points => ?_, fun Y hY => ?_,
    fun N φ hφ n n' hn hk => ?_⟩
  · simpa using h.rank_by_counting_less morphism_evaluation_at_points
  · refine (h.block_to_move hY).trans (add_le_add le_rfl (mul_decay_bound.trans ?_))
    exact le_mul_of_one_le_right hε.le (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg_normed_cone_structure_2 _)))
  · simpa using sum_bound_via_homomorphism X j θ ϱ φ (hφ Unit) hn hk
theorem shifted_vector_equals_mapped_expression (j θ ϱ) : X.evaluate_component_probabilistic_independence_bounds j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V' =
    (lift_to_probabilistic_independence_bounds X.midpoint_def).proj_map_x j (0 : K) (choose_valuation_data p X.H_dominates_image j θ ϱ) := by
  have keep := cocycle_shift_identity j (0 : K) X.v_and_v_prime_orthogonal (fun s => (X.equiv_relation_reflexive.equiv_preserves_betweenness_with_vertices s).1)
    (z_components_approximate_n (p := p) X.H_dominates_image j θ ϱ (pairwise_condition_holds_for_V X)) (z_components_approximate_n X.H_dominates_image j θ ϱ (pairwise_condition_holds_for_V_prime X)) (1 / 2)
  simp only [(X.point_decomposition_via_midpoint _).1, mul_one_div] at keep
  rw [evaluate_component_probabilistic_independence_bounds, zero_eq_2, keep]
theorem action_preserves_mapped_expression (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.h 1) (X.f 1)) (j θ ϱ) :
    a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) (X.global_map.evaluate_component_probabilistic_independence_bounds j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.global_map.V') =
      (lift_to_probabilistic_independence_bounds X.midpoint_def).proj_map_x j (0 : K) (choose_valuation_data p h j θ ϱ) := by
  obtain ⟨γ, h₁, h₂⟩ := exists_gl_scaling_fixing_infinity (p := p) (neg_ne_zero.2 one_ne_zero)
  have H_dominates_image := (isometry_preserves_relation_iff (a.hom (swap_as_eventually_basis_fixing_element p 0 1)) (a.log_cubed_bound _ Unit)).2 X.global_map.H_dominates_image
  have cells := construction_commutes_with_homomorphism (p := p) X.global_map.H_dominates_image j θ ϱ _ _ H_dominates_image
  have hf : a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) (X.global_map.f 0) = X.h 1 := by rw [swap_f_eq_h, swap_action_on_h, Equiv.swap_apply_left]
  have hh : a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) (X.global_map.h 0) = X.f 1 := by rw [swap_h_eq_f, swap_action_on_f, Equiv.swap_apply_left]
  rw [construction_well_defined (p := p) H_dominates_image h hf hh] at cells
  have sum_type_family : (fun s => finite_strict_complete_distance.cone_maps_to_cone (a.hom (swap_as_eventually_basis_fixing_element p 0 1)) (a.log_cubed_bound _ Unit) (X.global_map.midpoint_def s)) = fun s => X.midpoint_def (γ • s) :=
    funext (negation_swap_compat X h₁ h₂)
  rw [shifted_vector_equals_mapped_expression hM, group_action_on_matroid.to_module_map, transfer_cocycle_compatibility _ _ _ _ _ _ _ cells.1 cells.2, sum_type_family, ← ring_hom_preserves_zero_in_zmod (p := p), cocycle_gl_action_equivariance,
    h₂, mul_zero]
theorem approximation_structure_probabilistic_independence_bounds.exists_spectral_decomp {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ (Φ : approximation_structure_probabilistic_independence_bounds X η) (c : matrix_step_filtration_foundations.pair_with_step_bound M),
    (∀ g, a.to_module_map (reindex_hom_x p nat_succ_embedding g) c.z = c.z ∧ a.to_module_map (reindex_hom_x p nat_succ_embedding g) c.z' = c.z') →
    (∀ i ≤ 1, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' (X.f i) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' (X.h i)) →
    ∃ Φ' : approximation_structure_probabilistic_independence_bounds X ε, (∀ v, Φ'.H v = c.map_gen_x.to_module_map (Φ.H v)) ∧ ∀ δ, Φ.filter_structure_shift_lift_convexity δ → Φ'.filter_structure_shift_lift_convexity δ := by
  obtain ⟨η, mul_decay_bound, mul_decay_le, hη⟩ := ((continuous_vanishes_near_zero (E := fun η => 3 * η) (by fun_prop) (by simp) hε).and
    ((continuous_vanishes_near_zero (E := fun η => η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (poly_resultant X.compose_with_map + η + poly_resultant (X.f 0))))
      (by fun_prop) (by simp) hε).and self_mem_nhdsWithin)).exists
  have hη : 0 < η := hη
  have le : η ≤ ε := by linarith
  refine ⟨η, hη, fun Φ c inv step_bound_transfer => ?_⟩
  have h : good_configuration_one_point_action_gl_transform X c := ⟨inv, step_bound_transfer⟩
  have tail (A : ℝ≥0) : dist (c.map_gen_x.to_module_map Φ.H₀) ((c.map_gen_x.to_module_map Φ.H₀).is_unit_dilation A) = dist Φ.H₀ (Φ.H₀.is_unit_dilation A) := by
    rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, step_function_structure_entropy_decomposition_determinant.clamp_operator_dist_sq, step_function_structure_entropy_decomposition_determinant.clamp_operator_dist_sq, d_map_snd]
  refine ⟨{ H := fun v => c.map_gen_x.to_module_map (Φ.H v)
            module_map_eq := fun g v boolean_component_weight => by rw [h.action_commutes_with_shift_proximity_variance_distance_bounds, Φ.module_map_eq g v boolean_component_weight]
            H_nnreal_smul := fun r v hr => by rw [Φ.H_nnreal_smul r v hr]
            tail := fun A => (tail A).trans_le ((Φ.tail A).trans (add_le_add le_rfl le))
            norm := by rw [map_preserves_norm_probabilistic_independence_bounds_3]; exact Φ.norm.trans le
            mean := by rw [d_map_fst]; exact Φ.mean.trans le
            eval_with_bound := fun i hi => (h.eval_with_bound Φ i hi).trans le
            h_bound_6 := (h.quadratic_sum_bound Φ).trans mul_decay_bound
            half_module := (h.half_module Φ hM).trans (add_le_add le_rfl mul_decay_le) }, fun _ => rfl,
    fun δ upper_range_set_is_closed N φ hφ n n' hn hk => ?_⟩
  exact (upper_range_set_is_closed N φ hφ n n' hn hk).trans (homomorphism_preserves_dist_ineq c φ (hφ Unit) hn hk _)

end entropy_decomposition_determinant.probabilistic_independence_bounds
