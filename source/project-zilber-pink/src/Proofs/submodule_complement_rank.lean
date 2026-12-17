module
public import Proofs.zeta_subgroup_relations
public import Proofs.norm_midpoint_interpolation_2

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.norm_interpolation_bounds
open normed_smul_metric_space probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] (g : transfer_structure_congruence p m)

abbrev lift_additivity_formula : theta_function_properties_trace_identities_and_valuation_bounds p m := .span _ {probabilistic_independence_bounds.apply_group_element_at_index g 0, probabilistic_independence_bounds.apply_group_element_at_index g 1}
theorem submodule_g_fg : (lift_additivity_formula g).FG := by rw [lift_additivity_formula, span_two_basis_is_max]; exact is_fg_module_map_teichmuller_4 g _
theorem submodule_g_compl_2 : IsCompl (lift_additivity_formula g) (tail_span g 2) := by
  rw [lift_additivity_formula, span_two_basis_is_max]; convert compl_2 g 2 using 2; ext i; fin_cases i <;> rfl
theorem submodule_g_rank_eq_2m_plus_2 : log_relative_index (lift_additivity_formula g) ⊥ = 2 * m + 2 := by
  rw [lift_additivity_formula, span_two_basis_is_max, entropy_of_direct_sum_equals_sum_indices (by simp [Fin.forall_fin_two])]; simp; ring
omit [Fact p.Prime] in
theorem span_v0_plus_sv1_le_submodule_g (s : ZMod (p ^ (m + 1))) :
    (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 0 + s • probabilistic_independence_bounds.apply_group_element_at_index g 1} : theta_function_properties_trace_identities_and_valuation_bounds p m) ≤ lift_additivity_formula g :=
  (Submodule.span_singleton_le_iff_mem _ _).2 <| add_mem (Submodule.subset_span (by simp))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
omit [Fact p.Prime] in
theorem le_submodule_g (s) : span_two_element_submodule g s ≤ lift_additivity_formula g := by
  refine Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨?_, Set.singleton_subset_iff.2 ?_⟩)
  · exact (Submodule.span_singleton_le_iff_mem _ _).1 (span_v0_plus_sv1_le_submodule_g g s)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
theorem fg_measure_interpolation_bounds (s) : (span_two_element_submodule g s).FG := let ⟨g', _, _, e⟩ := exists_basis_modification g s; e ▸ is_fg_module_map_teichmuller_4 g' _
theorem rank_eq_2m_plus_1 (s) : log_relative_index (span_two_element_submodule g s) ⊥ = 2 * m + 1 := by
  obtain ⟨g', -, -, e⟩ := exists_basis_modification g s
  rw [e, entropy_of_direct_sum_equals_sum_indices (by simp [Fin.forall_fin_two])]; simp; ring
theorem span_v_compl_hyp (s : ZMod (p ^ (m + 1))) :
    IsCompl (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 0 + s • probabilistic_independence_bounds.apply_group_element_at_index g 1}) (hyp g 0) := by
  obtain ⟨g', zero, off, -⟩ := exists_basis_modification g s
  have e : hyp g' 0 = hyp g 0 := congrArg (Submodule.span _) (Set.image_congr fun l hl => off l hl)
  rw [← zero, ← e]; exact isCompl_span_singleton_hyp g' 0
omit [Fact p.Prime] in
theorem x_2_le_hyp : tail_span g 2 ≤ hyp g 0 :=
  Submodule.span_mono <| Set.image_mono fun l (hl : 2 ≤ l) =>
    Set.mem_compl_singleton_iff.2 (by omega)
theorem hyp_codisjoint_submodule_g : Codisjoint (hyp g 0) (lift_additivity_formula g) :=
  (Codisjoint.mono_right (x_2_le_hyp g) (submodule_g_compl_2 g).codisjoint).symm
theorem hyp_one_meet_span_eq : hyp g 0 ⊓ lift_additivity_formula g = .span _ {probabilistic_independence_bounds.apply_group_element_at_index g 1} := by
  have le : (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 1} : theta_function_properties_trace_identities_and_valuation_bounds p m) ≤ hyp g 0 :=
    Submodule.span_mono (by rintro _ rfl; exact ⟨1, one_ne_zero, rfl⟩)
  rw [lift_additivity_formula, Submodule.span_insert, sup_comm, inf_comm, sup_inf_assoc_of_le _ le,
    (isCompl_span_singleton_hyp g 0).inf_eq_bot, sup_bot_eq]

variable {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} {κ : ℝ} {ζ : theta_function_properties_trace_identities_and_valuation_bounds p m → M.F} (h : zeta_modular_properties m κ ζ)
include h
theorem zeta_join_squared_eq_8m5_kappa (s) : p_adic_norm_formula (ζ (lift_additivity_formula g) ⊞₂ ζ (span_two_element_submodule g s)) ^ 2 = (8 * m + 5) * κ := by
  rw [norm_sq_expansion, h.zeta_fg_squared_equals_kappa_times_log_relative_index (submodule_g_fg g), h.zeta_fg_squared_equals_kappa_times_log_relative_index (fg_measure_interpolation_bounds g s), h.inner_product_formula _ _ (submodule_g_fg g)
    (fg_measure_interpolation_bounds g s), inf_eq_right.2 (le_submodule_g g s), submodule_g_rank_eq_2m_plus_2, rank_eq_2m_plus_1]; ring
theorem zeta_span_v1_eq_zeta_join : ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 1}) = ζ (hyp g 0) ⊞₂ ζ (lift_additivity_formula g) := by
  rw [h.zeta_codisjoint_meet (.inr (hyp_satisfies_property g 0)) (.inl (submodule_g_fg g)) (hyp_codisjoint_submodule_g g),
    hyp_one_meet_span_eq]
theorem orthogonality_zeta_pair : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (ζ (lift_additivity_formula g)) (ζ (tail_span g 2)) :=
  h.weight_inverse_exists (.inl (submodule_g_fg g)) (.inr (satisfies_property_module_map_teichmuller g 2)) (submodule_g_compl_2 g)
theorem span_and_functional_constructions_are_disjoint (s : ZMod (p ^ (m + 1))) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 0 + s • probabilistic_independence_bounds.apply_group_element_at_index g 1})) (ζ (hyp g 0)) :=
  h.weight_inverse_exists (.inl (Submodule.fg_span_singleton _)) (.inr (hyp_satisfies_property g 0)) (span_v_compl_hyp g s)
theorem zeta_triple_submodule_g {N : theta_function_properties_trace_identities_and_valuation_bounds p m} (le : N ≤ lift_additivity_formula g) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (ζ (lift_additivity_formula g)) (ζ (tail_span g 2)) (ζ N) :=
  h.zeta_triple_ordering_one (submodule_g_fg g) (satisfies_property_module_map_teichmuller g 2) (submodule_g_compl_2 g) (.inl (submodule_fg_of_le_fg (submodule_g_fg g) le))
    (.inl le)
theorem zeta_triple_hyp : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (ζ (lift_additivity_formula g)) (ζ (tail_span g 2)) (ζ (hyp g 0)) :=
  h.zeta_triple_ordering_two (submodule_g_fg g) (satisfies_property_module_map_teichmuller g 2) (submodule_g_compl_2 g) (.inr (hyp_satisfies_property g 0))
    (.inr (x_2_le_hyp g))
theorem bound_on_quadratic_form_g0_g1 :
    p_adic_norm_formula (omega_comap p (three_point_finset p) (one_point_case_split_module_map_teichmuller (ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 0})) (ζ (span_two_element_submodule g 1))
      (ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 1})))) ^ 2 ≤ (8 * m + 5) * κ := by
  rw [zeta_span_v1_eq_zeta_join g h, ← zeta_join_squared_eq_8m5_kappa g h 1]
  refine pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) (interpolation_bound_ac_le (orthogonality_zeta_pair g h)
    (zeta_triple_submodule_g g h (Submodule.span_mono (by simp))) (zeta_triple_submodule_g g h (le_submodule_g g 1))
    (zeta_triple_hyp g h) ?_) 2
  simpa using span_and_functional_constructions_are_disjoint g h 0
theorem bound_on_quadratic_form_g0_plus_g1 :
    p_adic_norm_formula (omega_comap p (three_point_finset p) (one_point_case_split_module_map_teichmuller (ζ (span_two_element_submodule g 0)) (ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 0 + probabilistic_independence_bounds.apply_group_element_at_index g 1}))
      (ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 1})))) ^ 2 ≤ (8 * m + 5) * κ := by
  rw [zeta_span_v1_eq_zeta_join g h, ← zeta_join_squared_eq_8m5_kappa g h 0]
  refine pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) (interpolation_bound_bc_le (orthogonality_zeta_pair g h)
    (zeta_triple_submodule_g g h (le_submodule_g g 0)) (zeta_triple_submodule_g g h ?_) (zeta_triple_hyp g h) ?_) 2
  · simpa using span_v0_plus_sv1_le_submodule_g g 1
  · simpa using span_and_functional_constructions_are_disjoint g h 1
end entropy_decomposition_determinant.module_map_teichmuller.norm_interpolation_bounds
