module
public import Proofs.zeta_map_complementary_subgroups
public import Proofs.midpoint_norm_estimates

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.norm_interpolation_bounds
open normed_smul_metric_space probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] (g : transfer_structure_congruence p m)

abbrev half_module : cost_structure p m := .span _ {probabilistic_independence_bounds.derivation_wronskian_property_transfer g 0, probabilistic_independence_bounds.derivation_wronskian_property_transfer g 1}

theorem span_of_two_generators_fg : (half_module g).FG := by
  rw [half_module, span_pair_eq]
  exact is_fg_module_map_teichmuller_2 g _
theorem span_compl_with_level_two : IsCompl (half_module g) (tail_span g 2) := by
  convert compl_shifted_by_constant_map g 2 using 1
  rw [half_module, span_pair_eq]
  exact congrArg (const_map_witt_vector_valuation_filtration_2 g) (funext fun l => by fin_cases l <;> rfl)
theorem span_orthogonal_complement_dim : log_relative_index (half_module g) ⊥ = 2 * m + 2 := by
  rw [half_module, span_pair_eq, distance_of_flag_sum (Fin.forall_fin_two.2 ⟨le_rfl, le_rfl⟩), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring
omit [Fact p.Prime] in
theorem shifted_generator_in_span (s : ZMod (p ^ (m + 1))) : (.span _ {probabilistic_independence_bounds.derivation_wronskian_property_transfer g 0 + s • probabilistic_independence_bounds.derivation_wronskian_property_transfer g 1} : cost_structure p m) ≤ half_module g :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_span_pair.2 ⟨1, s, by rw [one_smul]⟩)
omit [Fact p.Prime] in
theorem level_submodule_in_span (s) : span_two_element_submodule g s ≤ half_module g :=
  Submodule.span_le.2 (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1, s, by rw [one_smul]⟩)
    (Submodule.mem_span_pair.2 ⟨0, p, by rw [zero_smul, zero_add]⟩))
theorem level_submodule_fg (s) : (span_two_element_submodule g s).FG := fg_downward_closed (span_of_two_generators_fg g) (level_submodule_in_span g s)
theorem level_orthogonal_complement_dim (s) : log_relative_index (span_two_element_submodule g s) ⊥ = 2 * m + 1 := by
  obtain ⟨g', -, -, e⟩ := exists_row_operation g s
  rw [e, distance_of_flag_sum (Fin.forall_fin_two.2 ⟨le_rfl, Nat.le_succ m⟩), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring
theorem span_one_compl_hyperplane (s : ZMod (p ^ (m + 1))) : IsCompl (.span _ {probabilistic_independence_bounds.derivation_wronskian_property_transfer g 0 + s • probabilistic_independence_bounds.derivation_wronskian_property_transfer g 1}) (hyp g 0) := by
  obtain ⟨g', e₀, e, -⟩ := exists_row_operation g s
  have T_r_determine_point : hyp g' 0 = hyp g 0 := congrArg (Submodule.span _) (Set.image_congr fun l hl => e l hl)
  exact e₀ ▸ T_r_determine_point ▸ span_compl_hyp g' 0
omit [Fact p.Prime] in
theorem hyperplane_le_submodule : tail_span g 2 ≤ hyp g 0 :=
  Submodule.span_mono (Set.image_mono fun l (hl : 2 ≤ l) => show l ≠ 0 by omega)
theorem hyperplane_codisjoint : Codisjoint (hyp g 0) (half_module g) :=
  (span_compl_hyp g 0).symm.codisjoint.mono_right (Submodule.span_mono (by simp))
theorem hyp_one_inf_span_eq_line : hyp g 0 ⊓ half_module g = .span _ {probabilistic_independence_bounds.derivation_wronskian_property_transfer g 1} := by
  have le : (.span _ {probabilistic_independence_bounds.derivation_wronskian_property_transfer g 1} : cost_structure p m) ≤ hyp g 0 := Submodule.span_mono (by rintro _ rfl; exact ⟨1, by simp, rfl⟩)
  rw [half_module, Set.pair_comm, Submodule.span_insert, inf_comm, sup_inf_assoc_of_le _ le, (span_compl_hyp g 0).inf_eq_bot,
    sup_bot_eq]

variable {M : finite_strict_complete_distance.{0} (alg_closure p)} {κ : ℝ} {ζ : cost_structure p m → M.F} (h : zeta_modular_properties m κ ζ)
include h

theorem zeta_sum_squared_bound (s) : norm_from_origin (ζ (half_module g) ⊞₂ ζ (span_two_element_submodule g s)) ^ 2 = (8 * m + 5) * κ := by
  rw [norm_add_sq_x, h.zeta_fg_squared_equals_kappa_times_log_relative_index (span_of_two_generators_fg g), h.zeta_fg_squared_equals_kappa_times_log_relative_index (level_submodule_fg g s), h.inner_product_formula _ _ (span_of_two_generators_fg g) (level_submodule_fg g s),
    inf_eq_right.2 (level_submodule_in_span g s), span_orthogonal_complement_dim, level_orthogonal_complement_dim]
  ring
theorem zeta_span_decomposition : ζ (.span _ {probabilistic_independence_bounds.derivation_wronskian_property_transfer g 1}) = ζ (hyp g 0) ⊞₂ ζ (half_module g) := by
  rw [h.zeta_map_codisjoint_add (.inr (hyp_preserves_fg g 0)) (.inl (span_of_two_generators_fg g)) (hyperplane_codisjoint g), hyp_one_inf_span_eq_line]
theorem orthogonality_zeta_pair : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (ζ (half_module g)) (ζ (tail_span g 2)) :=
  h.H_dominates_image (.inl (span_of_two_generators_fg g)) (.inr (shift_d_preserves_fg g 2)) (span_compl_with_level_two g)
theorem orthogonality_zeta_span_shifted (s : ZMod (p ^ (m + 1))) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (ζ (.span _ {probabilistic_independence_bounds.derivation_wronskian_property_transfer g 0 + s • probabilistic_independence_bounds.derivation_wronskian_property_transfer g 1})) (ζ (hyp g 0)) :=
  h.H_dominates_image (.inl (Submodule.fg_span_singleton _)) (.inr (hyp_preserves_fg g 0)) (span_one_compl_hyperplane g s)
theorem triple_relation_submodule {N : cost_structure p m} (le : N ≤ half_module g) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (ζ (half_module g)) (ζ (tail_span g 2)) (ζ N) :=
  h.zeta_map_compl_le_sup (span_of_two_generators_fg g) (shift_d_preserves_fg g 2) (span_compl_with_level_two g) (.inl (fg_downward_closed (span_of_two_generators_fg g) le)) (.inl le)
theorem triple_relation_hyperplane : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (ζ (half_module g)) (ζ (tail_span g 2)) (ζ (hyp g 0)) :=
  h.zeta_map_compl_dual (span_of_two_generators_fg g) (shift_d_preserves_fg g 2) (span_compl_with_level_two g) (.inr (hyp_preserves_fg g 0)) (.inr (hyperplane_le_submodule g))

theorem quadratic_form_bound_case1 :
    norm_from_origin (limit_under_at_top_construction p (three_point_finset p) (one_point_case_split_module_map_teichmuller (ζ (.span _ {probabilistic_independence_bounds.derivation_wronskian_property_transfer g 0})) (ζ (span_two_element_submodule g 1)) (ζ (.span _ {probabilistic_independence_bounds.derivation_wronskian_property_transfer g 1})))) ^ 2 ≤
      (8 * m + 5) * κ := by
  have H_dominates_image := orthogonality_zeta_span_shifted g h 0
  have step_bound_transfer := triple_relation_submodule g h (shifted_generator_in_span g 0)
  rw [zero_smul, add_zero] at H_dominates_image step_bound_transfer
  rw [zeta_span_decomposition g h, ← zeta_sum_squared_bound g h 1]
  exact pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _)
    (valuation_bound_via_c_comparison (orthogonality_zeta_pair g h) step_bound_transfer (triple_relation_submodule g h (level_submodule_in_span g 1)) (triple_relation_hyperplane g h) H_dominates_image) 2

theorem quadratic_form_bound_case2 :
    norm_from_origin (limit_under_at_top_construction p (three_point_finset p) (one_point_case_split_module_map_teichmuller (ζ (span_two_element_submodule g 0)) (ζ (.span _ {probabilistic_independence_bounds.derivation_wronskian_property_transfer g 0 + probabilistic_independence_bounds.derivation_wronskian_property_transfer g 1})) (ζ (.span _ {probabilistic_independence_bounds.derivation_wronskian_property_transfer g 1})))) ^ 2 ≤
      (8 * m + 5) * κ := by
  have H_dominates_image := orthogonality_zeta_span_shifted g h 1
  have step_bound_transfer := triple_relation_submodule g h (shifted_generator_in_span g 1)
  rw [one_smul] at H_dominates_image step_bound_transfer
  rw [zeta_span_decomposition g h, ← zeta_sum_squared_bound g h 0]
  exact pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _)
    (valuation_bound_via_b_comparison (orthogonality_zeta_pair g h) (triple_relation_submodule g h (level_submodule_in_span g 0)) step_bound_transfer (triple_relation_hyperplane g h) H_dominates_image) 2

end entropy_decomposition_determinant.module_map_teichmuller.norm_interpolation_bounds
