module

public import Proofs.valuation_independence_bounds
import Proofs.morphism_structure_preservation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime]
variable {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ)
theorem z_component_projection :
    (choose_valuation_data p h j θ ϱ).z = trunc_id_of_bounded (ϱ * p ^ j) ((((p : ℝ≥0) ^ j) • n).translate_step θ) :=
  (prime_power_approx_pair p h j θ ϱ).z
theorem relation_preserved_under_construction_probabilistic_independence_bounds {x} (hx : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' x) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (choose_valuation_data p h j θ ϱ).z (choose_valuation_data p h j θ ϱ).z' x :=
  (prime_power_approx_pair p h j θ ϱ).transitive_via hx
theorem z_components_satisfy_approximation : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (choose_valuation_data p h j θ ϱ).z ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (choose_valuation_data p h j θ ϱ).z' :=
  (prime_power_approx_pair p h j θ ϱ).phi_from_scaled
theorem both_components_related {u u'} (hu : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair u u') (h₁ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' n)
    (h₂ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' n') :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' (choose_valuation_data p h j θ ϱ).z ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' (choose_valuation_data p h j θ ϱ).z' :=
  (prime_power_approx_pair p h j θ ϱ).approx_pair_relation_transfer hu h₁ h₂
theorem homomorphism_commutes_with_construction (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A)
    (h' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (finite_strict_complete_distance.lift_filter_from_submodule φ hφ n) (finite_strict_complete_distance.lift_filter_from_submodule φ hφ n')) :
    (choose_valuation_data p h' j θ ϱ).z = finite_strict_complete_distance.lift_filter_from_submodule φ hφ (choose_valuation_data p h j θ ϱ).z ∧
      (choose_valuation_data p h' j θ ϱ).z' = finite_strict_complete_distance.lift_filter_from_submodule φ hφ (choose_valuation_data p h j θ ϱ).z' := by
  have hz : (choose_valuation_data p h' j θ ϱ).z = finite_strict_complete_distance.lift_filter_from_submodule φ hφ (choose_valuation_data p h j θ ϱ).z := by
    rw [z_component_projection, z_component_projection]
    exact (approx_pair_commutes_with_map _ hφ _ _ _ _ _).symm
  refine ⟨hz, (prime_power_approx_pair p h' j θ ϱ).approx_pair_z_prime_unique ?_ ((preserves_relation_matroid_filtration_valuation_3 φ hφ).2 (z_components_satisfy_approximation h j θ ϱ).2)⟩
  exact hz ▸ (map_preserves_relation_matroid_filtration_valuation φ hφ).2 (pair_with_step_bound.weight_inverse_exists _)
theorem distance_bound_scaled_components (hM : M.lift_sum_formula = 1) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    dist (((p : ℝ≥0) ^ j)⁻¹ • (choose_valuation_data p h j θ ϱ).z) n ≤ dist n (n.is_rat_trunc ϱ) + 2 / p ^ j ∧
      dist (((p : ℝ≥0) ^ j)⁻¹ • (choose_valuation_data p h j θ ϱ).z') n' ≤ dist n (n.is_rat_trunc ϱ) + 2 / p ^ j := by
  simpa only [NNReal.coe_pow, NNReal.coe_natCast] using (prime_power_approx_pair p h j θ ϱ).limit_is_lipschitz hM
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    ((abs_of_nonneg hθ.1).trans_le hθ.2.le) (ϱ := ϱ) (by push_cast; ring)
theorem triangle_inequality_with_steps (h_top_val_eq_one : M.lift_sum_formula = 1) {x y : M.F} {η : ℝ}
    (hxy : ∀ t, valued_lattice.D1_lt_d (x.step t) (y.step t) ≤ η)
    (A : ℝ≥0) : dist x y ≤ dist x (x.is_rat_trunc A) + dist y (y.is_rat_trunc A) + 2 * A * √η :=
  step_function_structure_entropy_decomposition_determinant.dist_bound_via_truncation_orthogonal_pair_lattice_steps_3 hxy A
variable [Infinite K] [CharP K p] [PerfectRing K p]
variable {α α' β β' : M.F}
theorem approximation_decomposition_existence_probabilistic_independence_bounds (hM : M.lift_sum_formula = 1) (H : paired_relation α α' β β') (hβ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair β' β)
    (ξ : linear_recurrence_and_polynomial_bounds p M) (hξ : ∀ t, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (α ⊞₂ β) (α' ⊞₂ β') (ξ.box_sum_over_finite_set t)) (s : OnePoint K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ j_lower_bound J : ℕ, 0 < J ∧ ∀ ϱ ≥ j_lower_bound, ∀ j, ∃ (e : matrix_step_filtration_foundations.pair_with_step_bound M) (c : Fin J → matrix_step_filtration_foundations.pair_with_step_bound M),
      (∀ S, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (α ⊞₂ β) (α' ⊞₂ β') S → step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S) ∧
      (∃ (κ : ℝ≥0) (R : ℕ), e.z = trunc_id_of_bounded R (κ • (α ⊞₂ β))) ∧
      (∀ i, compatible_triple e (c i) fun m => choose_valuation_data p H.orthogonality_pair j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.proj_map_x j s (c i)) (ξ.proj_map_x j s (choose_valuation_data p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  obtain ⟨j_lower_bound, J, left_kernel_of_one_minus_eps, main⟩ := approximation_existence_probabilistic_independence_bounds_4 (p := p) hM H hβ ξ hξ s hε
  exact ⟨j_lower_bound, J, left_kernel_of_one_minus_eps, fun ϱ h_kernel_cond j => let ⟨e, c, κ, R, _, he, hc, Z_satisfies_relation⟩ := main ϱ h_kernel_cond j
    ⟨e, c, he.preserves_distinguished, ⟨κ, R, by rw [he.z, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]⟩, hc, Z_satisfies_relation⟩⟩
theorem evaluation_approximation_bound_probabilistic_independence_bounds (hM : M.lift_sum_formula = 1) (H : paired_relation α α' β β') (hβ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair β' β)
    (ξ : linear_recurrence_and_polynomial_bounds p M) (hξ : ∀ t, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (α ⊞₂ β) (α' ⊞₂ β') (ξ.box_sum_over_finite_set t)) (s : OnePoint K)
    (d : finite_strict_complete_distance.chain_transfer_class M N) (hd : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map (α ⊞₂ β)) (d.to_module_map (α' ⊞₂ β'))) (z : N.F)
    (hz : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (d.to_module_map (α ⊞₂ β)) (d.to_module_map (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ j_lower_bound : ℕ, ∀ ϱ ≥ j_lower_bound, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      fin_sum_inclusion (d.to_module_map (ξ.proj_map_x j s (choose_valuation_data p hβ j θ' ϱ))) z - ε ≤
        fin_sum_inclusion (d.to_module_map (ξ.proj_map_x j s (choose_valuation_data p H.orthogonality_pair j θ ϱ))) z := by
  obtain ⟨j_lower_bound, main⟩ := asymptotic_approximation_bound_probabilistic_independence_bounds (p := p) hM H hβ ξ hξ s d hd z hz hε
  exact ⟨j_lower_bound, fun ϱ h_kernel_cond j => (main ϱ h_kernel_cond j).imp fun θ ⟨hθ, le⟩ => ⟨hθ, θ, hθ, le⟩⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds
