module
public import Proofs.gauge_function_additivity
public import Proofs.bilinear_form_nonneg
public import Proofs.auxiliary_height_inequality

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.binomial_matrix_interpolation_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n r : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

theorem sum_bound_some_case (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {ι : Type} (l : List ι) (hl : l.Nodup) {U : ι → Set ℝ}
    (hU : ∀ k ∈ l, IsOpen (U k)) (hUI : ∀ k ∈ l, U k ⊆ open_interval_one_to_p p)
    (pairwise_disjoint_x : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    {d : ι → Fin (r + 1) → ℕ → ℝ≥0} (hd : ∀ k ∈ l, antitone_finitely_supported n (d k))
    (hgd : ∀ k ∈ l, approximate_nondecreasing p (combined_subspace (U k)) (scalar_multiple_of_set_sequence (d k) (U k))) {v : ℤ} {τ : ι → linear_recurrence_and_polynomial_bounds p W.M}
    (hτ : ∀ k ∈ l, height_bound_structure_cone_evaluation_bounds_3 S n (U k) Z v (d k) (τ k)) {w : linear_recurrence_and_polynomial_bounds p W.M} (hw : w.martingale_integrable) :
    (l.map fun k => inner_product_form (τ k) w).sum ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension (option_int_type.def_height_bounds_and_constructions_3 p (some v)) (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l d U) Z (some v)) w := by
  induction l with
  | nil =>
    have h0 : all_satisfy_predicate n (sum_of_weighted_gauge_functions ([] : List ι) d U) := list_sum_is_good (p := p) [] (by simp) (by simp) (by simp)
    have hz : cone_family_by_option_int S n (sum_of_weighted_gauge_functions ([] : List ι) d U) Z (some v) = 0 := by
      have h := linear_in_first_arg S h0 0 one_point_weighted_sum_probabilistic_independence_bounds (some v)
      have e : (0 : ℝ≥0) • sum_of_weighted_gauge_functions ([] : List ι) d U = sum_of_weighted_gauge_functions ([] : List ι) d U := by simp [sum_of_weighted_gauge_functions]
      rw [e] at h
      simpa using h
    rw [hz, martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz]
    simp
  | cons a l ih =>
    have implies_hecke_eigenvec_and_sl2_triple_3 : a ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    have integrality_from_condition : a ∈ a :: l := List.mem_cons_self ..
    have hsub : ∀ k ∈ l, k ∈ a :: l := fun k hk => List.mem_cons_of_mem a hk
    have last_component_8 : all_satisfy_predicate n (scalar_multiple_of_set_sequence (d a) (U a)) := single_term_is_good (hd a integrality_from_condition) (hU a integrality_from_condition).measurableSet (hUI a integrality_from_condition)
    have h_t : all_satisfy_predicate n (sum_of_weighted_gauge_functions l d U) := list_sum_is_good l (fun k hk => hd k (hsub k hk))
      (fun k hk => (hU k (hsub k hk)).measurableSet) (fun k hk => hUI k (hsub k hk))
    have hsum : sum_of_weighted_gauge_functions (a :: l) d U = scalar_multiple_of_set_sequence (d a) (U a) + sum_of_weighted_gauge_functions l d U := by simp [sum_of_weighted_gauge_functions]
    have height_product_bound_height_invariance_and_dependence : cone_family_by_option_int S n (sum_of_weighted_gauge_functions (a :: l) d U) Z (some v) =
        cone_family_by_option_int S n (sum_of_weighted_gauge_functions l d U) Z (some v) ⊞₂ cone_with_integer_shift S n (scalar_multiple_of_set_sequence (d a) (U a)) Z v := by
      rw [hsum, cone_eval_additive S last_component_8 h_t one_point_weighted_sum_probabilistic_independence_bounds, op_commutativity]
      rfl
    have gram_det_result : inner_product_form (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l d U) Z (some v)) (cone_with_integer_shift S n (scalar_multiple_of_set_sequence (d a) (U a)) Z v) = 0 := by
      have h1 := cross_eval_same_residue S h_t last_component_8 one_point_weighted_sum_probabilistic_independence_bounds (some v)
      rw [show cone_with_integer_shift S n (scalar_multiple_of_set_sequence (d a) (U a)) Z v = cone_family_by_option_int S n (scalar_multiple_of_set_sequence (d a) (U a)) Z (some v) from rfl, h1,
        pairing_left_list_sum l (fun k hk => hd k (hsub k hk)) (fun k hk => (hU k (hsub k hk)).measurableSet)
          (fun k hk => hUI k (hsub k hk)) last_component_8]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      exact pairing_disjoint_supports_zero (pairwise_disjoint_x k (hsub k hk) a integrality_from_condition fun h => implies_hecke_eigenvec_and_sl2_triple_3 (h ▸ hk)) _ _
    have hpos : 0 ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l d U) Z (some v))) (τ a) :=
      (hτ a integrality_from_condition).pos _ ((cone_eval_is_nonneg S h_t one_point_weighted_sum_probabilistic_independence_bounds (some v)).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer one_point_weighted_sum_probabilistic_independence_bounds.1)
    have ball_bounded_prop := reverse_lipschitz_bound S hW (hU a integrality_from_condition) (hUI a integrality_from_condition) one_point_weighted_sum_probabilistic_independence_bounds (hd a integrality_from_condition) (hgd a integrality_from_condition) (hτ a integrality_from_condition) hw
      (z₀ := cone_family_by_option_int S n (sum_of_weighted_gauge_functions l d U) Z (some v)) (by rw [gram_det_result]; exact hpos)
    have ih' := ih hl' (fun k hk => hU k (hsub k hk)) (fun k hk => hUI k (hsub k hk))
      (fun k hk k' hk' => pairwise_disjoint_x k (hsub k hk) k' (hsub k' hk')) (fun k hk => hd k (hsub k hk))
      (fun k hk => hgd k (hsub k hk)) (fun k hk => hτ k (hsub k hk))
    rw [List.map_cons, List.sum_cons, height_product_bound_height_invariance_and_dependence]
    linarith

theorem sum_bound_none_case (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {ι : Type} (l : List ι) (hl : l.Nodup) {U : ι → Set ℝ}
    (hU : ∀ k ∈ l, IsOpen (U k)) (hUI : ∀ k ∈ l, U k ⊆ open_interval_one_to_p p)
    (pairwise_disjoint_x : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    {d : ι → Fin (r + 1) → ℕ → ℝ≥0} (hd : ∀ k ∈ l, antitone_finitely_supported n (d k)) (hfd : ∀ k ∈ l, modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence (d k) (U k)))
    (hgd : ∀ k ∈ l, approximate_nondecreasing p (combined_subspace (U k)) (scalar_multiple_of_set_sequence (d k) (U k))) {v : ℤ} {τ : ι → linear_recurrence_and_polynomial_bounds p W.M}
    (hτ : ∀ k ∈ l, height_bound_structure_cone_evaluation_bounds_3 S n (U k) Z v (d k) (τ k)) {w : linear_recurrence_and_polynomial_bounds p W.M} (hw : w.martingale_integrable) :
    (l.map fun k => inner_product_form (τ k) w).sum ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension (option_int_type.def_height_bounds_and_constructions_3 p none) (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l d U) Z none) w := by
  induction l with
  | nil =>
    have h0 : all_satisfy_predicate n (sum_of_weighted_gauge_functions ([] : List ι) d U) := list_sum_is_good (p := p) [] (by simp) (by simp) (by simp)
    have hz : cone_family_by_option_int S n (sum_of_weighted_gauge_functions ([] : List ι) d U) Z none = 0 := by
      have h := linear_in_first_arg S h0 0 one_point_weighted_sum_probabilistic_independence_bounds none
      have e : (0 : ℝ≥0) • sum_of_weighted_gauge_functions ([] : List ι) d U = sum_of_weighted_gauge_functions ([] : List ι) d U := by simp [sum_of_weighted_gauge_functions]
      rw [e] at h
      simpa using h
    rw [hz, martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz]
    simp
  | cons a l ih =>
    have implies_hecke_eigenvec_and_sl2_triple_3 : a ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    have integrality_from_condition : a ∈ a :: l := List.mem_cons_self ..
    have hsub : ∀ k ∈ l, k ∈ a :: l := fun k hk => List.mem_cons_of_mem a hk
    have last_component_8 : all_satisfy_predicate n (scalar_multiple_of_set_sequence (d a) (U a)) := single_term_is_good (hd a integrality_from_condition) (hU a integrality_from_condition).measurableSet (hUI a integrality_from_condition)
    have h_t : all_satisfy_predicate n (sum_of_weighted_gauge_functions l d U) := list_sum_is_good l (fun k hk => hd k (hsub k hk))
      (fun k hk => (hU k (hsub k hk)).measurableSet) (fun k hk => hUI k (hsub k hk))
    have hsum : sum_of_weighted_gauge_functions (a :: l) d U = scalar_multiple_of_set_sequence (d a) (U a) + sum_of_weighted_gauge_functions l d U := by simp [sum_of_weighted_gauge_functions]
    have height_product_bound_height_invariance_and_dependence : cone_family_by_option_int S n (sum_of_weighted_gauge_functions (a :: l) d U) Z none =
        cone_family_by_option_int S n (sum_of_weighted_gauge_functions l d U) Z none ⊞₂ cone_reversed_coefficients S n (scalar_multiple_of_set_sequence (d a) (U a)) Z := by
      rw [hsum, cone_eval_additive S last_component_8 h_t one_point_weighted_sum_probabilistic_independence_bounds, op_commutativity]
      rfl
    have gram_det_result : inner_product_form (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l d U) Z none) (cone_reversed_coefficients S n (scalar_multiple_of_set_sequence (d a) (U a)) Z) = 0 := by
      have h1 := cross_eval_same_residue S h_t last_component_8 one_point_weighted_sum_probabilistic_independence_bounds none
      rw [show cone_reversed_coefficients S n (scalar_multiple_of_set_sequence (d a) (U a)) Z = cone_family_by_option_int S n (scalar_multiple_of_set_sequence (d a) (U a)) Z none from rfl, h1,
        pairing_left_list_sum l (fun k hk => hd k (hsub k hk)) (fun k hk => (hU k (hsub k hk)).measurableSet)
          (fun k hk => hUI k (hsub k hk)) last_component_8]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      exact pairing_disjoint_supports_zero (pairwise_disjoint_x k (hsub k hk) a integrality_from_condition fun h => implies_hecke_eigenvec_and_sl2_triple_3 (h ▸ hk)) _ _
    have hpos : 0 ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (cone_family_by_option_int S n (sum_of_weighted_gauge_functions l d U) Z none)) (τ a) :=
      (hτ a integrality_from_condition).pos _ ((cone_eval_is_nonneg S h_t one_point_weighted_sum_probabilistic_independence_bounds none).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer one_point_weighted_sum_probabilistic_independence_bounds.1)
    have ball_bounded_prop := auxiliary_height_inequality_infinite S hW (hU a integrality_from_condition) (hUI a integrality_from_condition) one_point_weighted_sum_probabilistic_independence_bounds (hd a integrality_from_condition) (hfd a integrality_from_condition) (hgd a integrality_from_condition) (hτ a integrality_from_condition) hw
      (z₀ := cone_family_by_option_int S n (sum_of_weighted_gauge_functions l d U) Z none) (by rw [gram_det_result]; exact hpos)
    have ih' := ih hl' (fun k hk => hU k (hsub k hk)) (fun k hk => hUI k (hsub k hk))
      (fun k hk k' hk' => pairwise_disjoint_x k (hsub k hk) k' (hsub k' hk')) (fun k hk => hd k (hsub k hk))
      (fun k hk => hfd k (hsub k hk)) (fun k hk => hgd k (hsub k hk)) (fun k hk => hτ k (hsub k hk))
    rw [List.map_cons, List.sum_cons, height_product_bound_height_invariance_and_dependence]
    have existence_special_eigenvector : option_int_type.def_height_bounds_and_constructions_3 p none = OnePoint.infty := rfl
    rw [existence_special_eigenvector] at ih'
    rw [existence_special_eigenvector]
    linarith

end spectral_character_approximation.cone_evaluation_bounds.binomial_matrix_interpolation_properties
