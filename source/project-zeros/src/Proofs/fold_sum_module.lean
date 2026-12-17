module
public import Proofs.gauge_function_additivity
public import Proofs.bilinear_form_nonneg
public import Proofs.approximation_map_estimate
public import Proofs.step_function_approximation_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.binomial_matrix_interpolation_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n r : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

def fold_sum {α : Type} (l : List α) (u : α → linear_recurrence_and_polynomial_bounds p W.M) : linear_recurrence_and_polynomial_bounds p W.M := (l.map u).foldr (· ⊞₂ ·) 0

private theorem fold_sum_cons {α : Type} (a : α) (l : List α) (u : α → linear_recurrence_and_polynomial_bounds p W.M) :
    fold_sum (a :: l) u = u a ⊞₂ fold_sum l u := rfl

private theorem zero_eval_is_zero (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : (0 : linear_recurrence_and_polynomial_bounds p W.M).support_pair s = 0 := by
  simpa using martingale_type_via_monotone_linear_growth.smul_eq_filtration_winding_number_lattice (0 : linear_recurrence_and_polynomial_bounds p W.M) s 0

private theorem zero_properties : (0 : linear_recurrence_and_polynomial_bounds p W.M).martingale_integrable ∧ (0 : linear_recurrence_and_polynomial_bounds p W.M).sup_value = 0 := by
  have h := martingale_type_via_monotone_linear_growth.norm_scalar_mul_martingale_evaluation_projection_properties (ξ := (0 : linear_recurrence_and_polynomial_bounds p W.M)) (a := 0)
  simp only [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, ENNReal.coe_zero, zero_mul] at h
  exact ⟨by simp [martingale_type_via_monotone_linear_growth.martingale_integrable, h], by simp [martingale_type_via_monotone_linear_growth.sup_value, h]⟩

private theorem fold_sum_properties (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {ι : Type} {U : ι → Set ℝ} {c : ι → Fin (r + 1) → ℕ → ℝ≥0}
    {T : ι → linear_recurrence_and_polynomial_bounds p W.M} (l : List ι) (hl : l.Nodup) (hU : ∀ k ∈ l, IsOpen (U k))
    (hUI : ∀ k ∈ l, U k ⊆ open_interval_one_to_p p) (pairwise_disjoint_x : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    (hc : ∀ k ∈ l, antitone_finitely_supported n (c k)) (h_is_integral_16 : ∀ k ∈ l, nondecreasing_with_shifted_j p (scalar_multiple_of_set_sequence (c k) (U k)))
    (hT : ∀ k ∈ l, height_bound_structure_cone_evaluation_bounds_3 S n (U k) Z 0 (c k) (T k)) :
    (fold_sum l T).martingale_integrable ∧ (fold_sum l T).sup_value ≤ (l.map fun k => (T k).sup_value).sum ∧
      (∀ g : equiv_relabeling_as_monodromy_matrix, loc_action g Z = Z → martingale_type_via_monotone_linear_growth.hom (W.act.hom g) (W.log_bound_invariant g Unit) (fold_sum l T) = fold_sum l T) ∧
      (∀ v : option_int_type, (fold_sum l T).support_pair (option_int_type.def_height_bounds_and_constructions_3 p v) = cone_family_by_option_int S n (sum_of_weighted_gauge_functions l c U) Z v) ∧
      ∀ ξ : linear_recurrence_and_polynomial_bounds p W.M, (l.map fun k => inner_product_form ξ (T k)).sum ≤ inner_product_form ξ (fold_sum l T) := by
  induction l with
  | nil =>
    obtain ⟨h_z_zero_result, h0d⟩ := zero_properties (p := p) (W := W)
    refine ⟨h_z_zero_result, by simp [fold_sum, h0d], fun g _ => step_function_structure_entropy_decomposition_determinant.map_zero_orthogonal_pair_lattice_steps _ _ _, fun v => ?_, fun ξ => ?_⟩
    · simp only [list_sum_decompose_fold_sum_and_gauge_properties S one_point_weighted_sum_probabilistic_independence_bounds [] (by simp) (by simp) (by simp) v, List.map_nil, List.foldr_nil]
      exact zero_eval_is_zero _
    · simp [fold_sum]
  | cons a l ih =>
    have ha : a ∈ a :: l := List.mem_cons_self ..
    have hsub : ∀ k ∈ l, k ∈ a :: l := fun k hk => List.mem_cons_of_mem a hk
    have hna : a ∉ l := (List.nodup_cons.1 hl).1
    have h_mem_nhds : ∀ k ∈ a :: l, MeasurableSet (U k) := fun k hk => (hU k hk).measurableSet
    obtain ⟨h_add_mem, h1_2, ih_result_4, ihn, ihp⟩ := ih (List.nodup_cons.1 hl).2
      (fun k hk => hU k (hsub k hk)) (fun k hk => hUI k (hsub k hk))
      (fun k hk k' hk' => pairwise_disjoint_x k (hsub k hk) k' (hsub k' hk')) (fun k hk => hc k (hsub k hk))
      (fun k hk => h_is_integral_16 k (hsub k hk)) (fun k hk => hT k (hsub k hk))
    have last_component_8 := hT a ha
    rw [fold_sum_cons]
    refine ⟨last_component_8.property_2.box h_add_mem, ?_, ?_, ?_, ?_⟩
    · have hb : (T a ⊞₂ fold_sum l T).residual_half_max ≤ (T a).residual_half_max + (fold_sum l T).residual_half_max := martingale_type_via_monotone_linear_growth.norm_subadditive_martingale_evaluation_projection_properties _ _
      have h1 : (T a ⊞₂ fold_sum l T).sup_value ≤ (T a).sup_value + (fold_sum l T).sup_value := by
        unfold martingale_type_via_monotone_linear_growth.sup_value
        rw [← ENNReal.toReal_add last_component_8.property_2 h_add_mem]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨last_component_8.property_2, h_add_mem⟩) hb
      simp only [List.map_cons, List.sum_cons]
      linarith
    · intro g hg
      have alg_hom_result : ∀ y : W.M.F, finite_strict_complete_distance.lift_filter_from_submodule (W.act.hom g) (W.log_bound_invariant g Unit) y = g • y := fun y => rfl
      rw [additive_combinatorics_sieve.step_function_approximation.hom_preserves_binary_op, ih_result_4 g hg]
      congr 1
      exact martingale_type_via_monotone_linear_growth.projection_injectivity _ _ fun t => by rw [martingale_type_via_monotone_linear_growth.hom_app_unit, alg_hom_result]; exact last_component_8.fix t g hg
    · intro v
      have sum_abs_nonneg : cone_pairing_sum p n (scalar_multiple_of_set_sequence (c a) (U a)) (sum_of_weighted_gauge_functions l c U) = 0 := by
        rw [pairing_right_list_sum l (fun k hk => hc k (hsub k hk)) (fun k hk => h_mem_nhds k (hsub k hk))
          (fun k hk => hUI k (hsub k hk)) (single_term_is_good (hc a ha) (h_mem_nhds a ha) (hUI a ha))]
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
        exact pairing_disjoint_supports_zero (pairwise_disjoint_x a ha k (hsub k hk) fun e => hna (by subst e; exact hk)) _ _
      have house_nonneg_house_function_and_theta_polynomials : 0 ≤ inner_product_form (T a) (fold_sum l T) := by
        refine le_trans ?_ (ihp (T a))
        refine List.sum_nonneg fun x hx => ?_
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
        exact nonneg_bilinear_form_under_loc one_point_weighted_sum_probabilistic_independence_bounds.1 last_component_8.fix (hT k (hsub k hk)).pos
      have bilinear_form_add_left_pointwise_product_bilinear_shift := last_component_8.cone_evaluation_bound_2 (h_is_integral_16 a ha) v
      have h_nilpotent_3 : inner_product_form ((T a).support_pair (option_int_type.def_height_bounds_and_constructions_3 p v)) ((fold_sum l T).support_pair (option_int_type.def_height_bounds_and_constructions_3 p v)) ≤ inner_product_form (T a) (fold_sum l T) := by
        rw [bilinear_form_add_left_pointwise_product_bilinear_shift, ihn v, cross_eval_same_residue S (single_term_is_good (hc a ha) (h_mem_nhds a ha) (hUI a ha))
          (list_sum_is_good l (fun k hk => hc k (hsub k hk)) (fun k hk => h_mem_nhds k (hsub k hk))
            (fun k hk => hUI k (hsub k hk))) one_point_weighted_sum_probabilistic_independence_bounds v, sum_abs_nonneg]
        exact house_nonneg_house_function_and_theta_polynomials
      have hR : cone_family_by_option_int S n (sum_of_weighted_gauge_functions (a :: l) c U) Z v =
          cone_family_by_option_int S n (scalar_multiple_of_set_sequence (c a) (U a)) Z v ⊞₂ cone_family_by_option_int S n (sum_of_weighted_gauge_functions l c U) Z v := by
        simp only [list_sum_decompose_fold_sum_and_gauge_properties S one_point_weighted_sum_probabilistic_independence_bounds (a :: l) hc h_mem_nhds hUI v,
          list_sum_decompose_fold_sum_and_gauge_properties S one_point_weighted_sum_probabilistic_independence_bounds l (fun k hk => hc k (hsub k hk)) (fun k hk => h_mem_nhds k (hsub k hk))
            (fun k hk => hUI k (hsub k hk)) v, List.map_cons, List.foldr_cons]
      rw [martingale_type_via_monotone_linear_growth.map_add_under_bound _ _ _ h_nilpotent_3, bilinear_form_add_left_pointwise_product_bilinear_shift, ihn v, hR]
    · intro ξ
      simp only [List.map_cons, List.sum_cons]
      have h1 := ihp ξ
      have h2 := normed_smul_metric_space.additive_pairing ξ (T a) (fold_sum l T)
      linarith

theorem fold_sum_properties_variant (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {ι : Type} (l : List ι) (hl : l.Nodup) {U : ι → Set ℝ}
    (hU : ∀ k ∈ l, IsOpen (U k)) (hUI : ∀ k ∈ l, U k ⊆ open_interval_one_to_p p)
    (pairwise_disjoint_x : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    {c : ι → Fin (r + 1) → ℕ → ℝ≥0} (hc : ∀ k ∈ l, antitone_finitely_supported n (c k))
    (h_is_integral_16 : ∀ k ∈ l, nondecreasing_with_shifted_j p (scalar_multiple_of_set_sequence (c k) (U k))) {T : ι → linear_recurrence_and_polynomial_bounds p W.M}
    (hT : ∀ k ∈ l, height_bound_structure_cone_evaluation_bounds_3 S n (U k) Z 0 (c k) (T k)) :
    (fold_sum l T).martingale_integrable ∧ (fold_sum l T).sup_value ≤ (l.map fun k => (T k).sup_value).sum ∧
      (∀ s, stabilizer_of_coloring Z ((fold_sum l T).support_pair s)) ∧
      (∀ v : option_int_type, (fold_sum l T).support_pair (option_int_type.def_height_bounds_and_constructions_3 p v) = cone_family_by_option_int S n (sum_of_weighted_gauge_functions l c U) Z v) ∧
      ∀ ξ : linear_recurrence_and_polynomial_bounds p W.M, (l.map fun k => inner_product_form ξ (T k)).sum ≤ inner_product_form ξ (fold_sum l T) := by
  obtain ⟨hf, hd, hh, hn, hp⟩ := fold_sum_properties S one_point_weighted_sum_probabilistic_independence_bounds l hl hU hUI pairwise_disjoint_x hc h_is_integral_16 hT
  refine ⟨hf, hd, fun s g hg => ?_, hn, hp⟩
  calc g • (fold_sum l T).support_pair s = finite_strict_complete_distance.lift_filter_from_submodule (W.act.hom g) (W.log_bound_invariant g Unit) ((fold_sum l T).support_pair s) := rfl
    _ = (martingale_type_via_monotone_linear_growth.hom (W.act.hom g) (W.log_bound_invariant g Unit) (fold_sum l T)).support_pair s := (martingale_type_via_monotone_linear_growth.hom_app_unit _ _ _ _).symm
    _ = (fold_sum l T).support_pair s := by rw [hh g hg]

end spectral_character_approximation.cone_evaluation_bounds.binomial_matrix_interpolation_properties
