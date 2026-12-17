module

public import Proofs.valuation_data_approximation
import Proofs.vander_corput_submodule

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M N : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem convergence_of_dynamical_sequence (hM : M.top_val = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F) {α α' : M.F}
    (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair α α') (ϱ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀, ∀ j ≥ j₀, ∀ (e c : matrix_step_filtration_foundations.pair_with_step_bound M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ v ∈ T, step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element e.z e.z' (z v)) → step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element e.z e.z' α → step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element e.z e.z' α' →
      compatible_triple e c (fun m => choose_valuation_data p h j (τ m) ϱ) → ∃ j₁, ∀ j' ≥ j₁,
        dist ((limit_under_at_top_construction p T z).proj_map_2 j' (0 : K) (choose_valuation_data p h j' 0 ϱ))
          ((choose_valuation_data p h j' 0 ϱ).map_gen_x.to_module_map ((limit_under_at_top_construction p T z).proj_map_2 j (0 : K) c)) ≤ ε := by
  obtain ⟨f, hf⟩ := ((Metric.tendsto_nhds.1 (tendsto_limit_construction p T z)) (ε / 3) (by positivity)).exists
  obtain ⟨j₀, sieve_bound⟩ := eventually_atTop.1 (submodule_filtration_floor_decomposition.asymptotic_distance_bound_submodule_filtration_floor_decomposition hM h ϱ f (construct_twisted_object (chain_threshold_structure.iterated_frobenius K p) T z f).mk_step_function_data
    (inv_ne_zero ((chain_threshold_structure.iterated_frobenius K p).q_positive f).ne') (show 0 < ε / 3 by positivity))
  refine ⟨j₀, fun j hj e c τ hτ hz h₁ h₂ hc => ?_⟩
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 (sieve_bound j hj e c τ hτ
    (fun u hu => submodule_filtration_floor_decomposition.step_b_van_der_corput_inequality_variant T z f u fun v frame_derivative_formula a => hu _ (hz v frame_derivative_formula a)) h₁ h₂ hc)
  refine ⟨j₁, fun j' hj' => (dist_triangle4 _ _ _ _).trans ((add_le_add_three
    ((transcendental_extension_transcendental_valuation_approximation_2.proj_map_dist_nonexpanding ..).trans ((dist_comm ..).trans_le hf.le)) (hj₁ j' hj')
    (((step_function_structure_entropy_decomposition_determinant.projection_lipschitz_one _ _ _).dist_le_mul _ _).trans ?_)).trans (add_thirds ε).le)⟩
  rw [NNReal.coe_one, one_mul]
  exact (transcendental_extension_transcendental_valuation_approximation_2.proj_map_dist_nonexpanding ..).trans hf.le
theorem convergence_of_composite_sequence (hM : M.top_val = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F) {α α' β β' : M.F}
    (H : paired_relation α α' β β') (hβ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair β' β) (hz : ∀ v ∈ T, step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (α ⊞₂ β) (α' ⊞₂ β') (z v)) {ε : ℝ}
    (hε : 0 < ε) (j₀ j_lower_bound : ℕ) : ∃ ϱ ≥ j_lower_bound, ∃ j ≥ j₀, ∃ j' ≥ j₀, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      dist ((limit_under_at_top_construction p T z).proj_map_2 j' (0 : K) (choose_valuation_data p H.orthogonality_pair j' 0 ϱ))
        ((choose_valuation_data p H.orthogonality_pair j' 0 ϱ).map_gen_x.to_module_map ((limit_under_at_top_construction p T z).proj_map_2 j (0 : K) (choose_valuation_data p hβ j θ' ϱ))) ≤ ε := by
  obtain ⟨h_sym_transfer, sym_relation_transfer⟩ := symmetric_relation_transfer H.orthogonal_pair H.orthogonality_pair H.step_bound_transfer.1 H.step_bound_transfer.2
  obtain ⟨vanishing_poly_exists, existence_of_homogeneous_vanishing_polynomial⟩ := box_product_relation H.orthogonal_pair H.orthogonality_pair (H.orthogonal_pair.mirror_eq_alternate_char.1 h_sym_transfer) (H.orthogonal_pair.mirror_eq_alternate_char.1 sym_relation_transfer)
  have vanishing_poly_exists : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (α ⊞₂ β) (α' ⊞₂ β') := vanishing_poly_exists
  have h_orthogonal_sum {x} (h₁ : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element α α' x) (h₂ : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element β β' x) : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (α ⊞₂ β) (α' ⊞₂ β') x :=
    vanishing_poly_exists.mirror_eq_alternate_char.2 (existence_of_homogeneous_vanishing_polynomial x (H.orthogonal_pair.mirror_eq_alternate_char.1 h₂) (H.orthogonality_pair.mirror_eq_alternate_char.1 h₁))
  have fib (t) : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (α ⊞₂ β) (α' ⊞₂ β') ((limit_under_at_top_construction p T z).ef t) := eval_at_point_probabilistic_independence_bounds p T z t ▸ distance_preserved_under_construction p T z t vanishing_poly_exists hz
  obtain ⟨h_finite_partition, J, left_kernel_of_one_minus_eps, of_target⟩ := existence_of_finite_partition_approximation hM H hβ (limit_under_at_top_construction p T z) fib (0 : K) (half_pos hε)
  obtain ⟨j₁, refine⟩ := convergence_of_dynamical_sequence (p := p) hM T z H.orthogonality_pair (max j_lower_bound h_finite_partition) (half_pos hε)
  obtain ⟨e, c, step_bound_transfer, -, matrix_patch, sum⟩ := of_target (max j_lower_bound h_finite_partition) (le_max_right _ _) (max j₀ j₁)
  have : Nonempty (Fin J) := ⟨⟨0, left_kernel_of_one_minus_eps⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (g := fun _ => ε / 2) Finset.univ_nonempty
    (sum.trans_eq (by simp))
  obtain ⟨j₂, submodule_family_from_aux⟩ := refine (max j₀ j₁) (le_max_right _ _) e (c i) _
    (fun _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) (fun v frame_derivative_formula t => step_bound_transfer _ (hz v frame_derivative_formula t))
    (fun t => step_bound_transfer _ (h_orthogonal_sum H.orthogonality_pair.mirror_point_n h_sym_transfer t)) (fun t => step_bound_transfer _ (h_orthogonal_sum H.orthogonality_pair.mirror_point_n_prime sym_relation_transfer t)) (matrix_patch i)
  have pos : (0 : ℝ) < J := Nat.cast_pos.2 left_kernel_of_one_minus_eps
  refine ⟨max j_lower_bound h_finite_partition, le_max_left _ _, max j₀ j₁, le_max_left _ _, max j₀ j₂, le_max_left _ _, (i : ℕ) / J,
    ⟨by positivity, (div_lt_one pos).2 (Nat.cast_lt.2 i.2)⟩, ?_⟩
  have cut := (map_is_lipschitz_one_probabilistic_independence_bounds (choose_valuation_data p H.orthogonality_pair (max j₀ j₂) 0 (max j_lower_bound h_finite_partition)).map_gen_x).dist_le_mul_of_le hi
  rw [NNReal.coe_one, one_mul] at cut
  exact (dist_triangle _ _ _).trans ((add_le_add (submodule_family_from_aux _ (le_max_right _ _)) cut).trans_eq (add_halves ε))

end entropy_decomposition_determinant.probabilistic_independence_bounds
