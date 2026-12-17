module

public import Proofs.bounded_measurable_valuations
public import Proofs.spectral_sum_isometry

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.orthogonal_family_cross_orthogonality
open normed_smul_metric_space katet_metric_space full_equivalence_data shifted_map_pairing_identities

theorem norm_eq_of_inequality {E : Type*} [MetricSpace E] [normed_smul_metric_space E] {x y : E} (h : norm_from_origin x ^ 2 ≤ norm_from_origin y ^ 2)
    (h' : norm_from_origin y ^ 2 ≤ inner_product_form x y) : x = y :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [dist_sq_formula_geodesic_square_embedding x y]) (sq_nonneg _)))

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
section integral_generator_norm
variable {X Y A A' C D T : full_equivalence_data a}
theorem relation_preserves_f (h : all_four_evals_vanish X Y) (i j : ℕ) : Y.pairwise_condition_abbreviation i (X.f j) :=
  h.equiv_f_v_orthogonality (dual_basis_finite_support i) (by simp) (basis_ne_zero_x j) (by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, by simp⟩, .inl (by simp [hij])])
theorem relation_preserves_h (h : all_four_evals_vanish X Y) (i j : ℕ) : Y.pairwise_condition_abbreviation i (X.h j) :=
  h.equiv_h_psi_orthogonality (dual_basis_finite_support i) (by simp) (dual_basis_finite_support j) (by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, by simp⟩, .inl (by simp [hij.symm])])
theorem cross_orthogonality (h : all_four_evals_vanish X Y) {i j : ℕ} (hij : i ≠ j) : inner_product_form (X.h i) (Y.f j) = 0 := by
  rw [dist_symm_normed_cone_structure, h.symm.f_h_cross_invariant (dual_basis_finite_support i) (basis_ne_zero_x j)]
  simp [hij]
theorem dual_Xf_Yf_orthogonal (h : all_four_evals_vanish X Y) {i j : ℕ} (hij : i ≠ j) : inner_product_form (X.f i) (Y.f j) = 0 := by
  have h₁ := (f_h_dependent Y j).relation_implies_negation (relation_preserves_f h j i)
  rw [dist_symm_normed_cone_structure, cross_orthogonality h.symm hij.symm] at h₁
  exact neg_eq_zero.1 h₁.symm
theorem cross_pairing_equality (hC : good_tuple_structure_growth_sequence_moments A D C) (hT : good_tuple_structure_growth_sequence_moments A' D T) (i : ℕ) :
    C.f i ⊞₂ T.h i = A.f i ⊞₂ A'.h i := by
  have o := f_h_dependent D i
  have threshold_k := relation_preserves_f hC.1 i i
  have h_relation_2 := relation_preserves_h hT.1 i i
  rw [f, full_equivalence_data.h, hC.F (basis_ne_zero_x i), hT.H (dual_basis_finite_support i),
    ← o.symm.add_assoc_under_relation (o.mirror_add threshold_k o.mirror_point_n).symm h_relation_2.symm, add2_comm _ (A'.h i), ← o.add_assoc_under_relation h_relation_2 threshold_k,
    o.add_right_inv (o.mirror_add h_relation_2 threshold_k), add2_comm]
theorem relation_preserved_under_index_map_orthogonal_family_cross_orthogonality (h : good_tuple_structure_growth_sequence_moments X Y C) (i : group_compatible_matroid_morphism a b) : good_tuple_structure_growth_sequence_moments (X.le_map_bounded_linear_combination_extremality_3 i) (Y.le_map_bounded_linear_combination_extremality_3 i) (C.le_map_bounded_linear_combination_extremality_3 i) :=
  ⟨(equiv_iff_alt i).2 h.1, (congrArg i.to_module_map h.2.1).trans (isometry_preserves_addition_matroid_filtration_valuation _ _ _ _),
    (congrArg i.to_module_map h.2.2).trans (isometry_preserves_addition_matroid_filtration_valuation _ _ _ _)⟩
theorem index_map_preserves_V_fields (X : full_equivalence_data a) (i : group_compatible_matroid_morphism a b) : (X.le_map_bounded_linear_combination_extremality_3 i).V = i.to_module_map X.V ∧ (X.le_map_bounded_linear_combination_extremality_3 i).V' = i.to_module_map X.V' :=
  ⟨(isometry_preserves_addition_matroid_filtration_valuation _ _ _ _).symm, (isometry_preserves_addition_matroid_filtration_valuation _ _ _ _).symm⟩
theorem morphism_preserves_V_fields {d : equivariant_matroid_morphism a b} {X' : full_equivalence_data b} (h : d.perm_preserves_agreement_sets X X') : d.to_module_map X.V = X'.V ∧ d.to_module_map X.V' = X'.V' := by
  have hf := fun i => h.F (basis_ne_zero_x i)
  have hh := fun i => h.H (dual_basis_finite_support i)
  constructor
  · rw [V, V, f, f, f, f, hf, hf]
    exact d_map_add d.tosubmodule_morphism (by rw [X.inner_product_zero]; exact (hf 0 ▸ hf 1 ▸ X'.inner_product_zero).le)
  · rw [V', V', full_equivalence_data.h, full_equivalence_data.h, full_equivalence_data.h, full_equivalence_data.h, hh, hh]
    exact d_map_add d.tosubmodule_morphism (by rw [X.orthogonality_eq]; exact (hh 0 ▸ hh 1 ▸ X'.orthogonality_eq).le)
end integral_generator_norm

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : full_equivalence_data a} (B : measure_supported_on_interval_with_add_smul_inner_product_axioms X)
def is_orthogonal_family (i : ℕ) (u : M.F) : Prop := ∀ δ, (B.invariant_extends_to_all_levels δ).pairwise_condition_abbreviation i u ∧ inner_product_form u ((B.invariant_extends_to_all_levels δ).f i) = 0
variable {B} {i j : ℕ} {u v : M.F}
theorem is_orthogonal_family.orthogonal_family_h_component (h : is_orthogonal_family B i u) (δ) : inner_product_form u ((B.invariant_extends_to_all_levels δ).h i) = 0 := by
  rw [(f_h_dependent _ i).relation_implies_negation (h δ).1, (h δ).2, neg_zero]
theorem is_orthogonal_family.box (h : is_orthogonal_family B i u) (h' : is_orthogonal_family B i v) : is_orthogonal_family B i (u ⊞₂ v) := fun δ =>
  ⟨(f_h_dependent _ i).mirror_add (h δ).1 (h' δ).1, by
    rw [dist_symm_normed_cone_structure, (f_h_dependent _ i).norm_add_distrib (h δ).1 (h' δ).1, dist_symm_normed_cone_structure _ u, dist_symm_normed_cone_structure _ v, (h δ).2, (h' δ).2, add_zero]⟩
theorem is_orthogonal_family.smul (h : is_orthogonal_family B i u) (t : ℝ≥0) : is_orthogonal_family B i (t • u) := fun δ =>
  ⟨(f_h_dependent _ i).mirror_smul_x (h δ).1 t, by rw [bregman_smul_left, (h δ).2, mul_zero]⟩
theorem f_component_orthogonal_family (B : measure_supported_on_interval_with_add_smul_inner_product_axioms X) (γ) (h : j ≠ i) : is_orthogonal_family B i ((B.invariant_extends_to_all_levels γ).f j) := fun δ =>
  ⟨relation_preserves_f (B.Le_implies_mem γ δ) i j, dual_Xf_Yf_orthogonal (B.Le_implies_mem γ δ) h⟩
theorem h_component_orthogonal_family (B : measure_supported_on_interval_with_add_smul_inner_product_axioms X) (γ) (h : j ≠ i) : is_orthogonal_family B i ((B.invariant_extends_to_all_levels γ).h j) := fun δ =>
  ⟨relation_preserves_h (B.Le_implies_mem γ δ) i j, cross_orthogonality (B.Le_implies_mem γ δ) h⟩
theorem combined_component_orthogonal_family (B : measure_supported_on_interval_with_add_smul_inner_product_axioms X) (γ γ') (h : j ≠ i) : is_orthogonal_family B i (B.tag_of γ γ' j) :=
  (f_component_orthogonal_family B γ h).box (h_component_orthogonal_family B γ' h)
theorem is_orthogonal_family.tag_of (h : is_orthogonal_family B i u) (γ γ') :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (B.tag_of γ γ' i) (B.tag_of γ' γ i) u ∧ inner_product_form u (B.tag_of γ γ' i) = 0 := by
  have ge : ∀ δ δ', 0 ≤ inner_product_form u (B.tag_of δ δ' i) := fun δ δ' => by
    simpa only [(h δ).2, h.orthogonal_family_h_component δ', add_zero, measure_supported_on_interval_with_add_smul_inner_product_axioms.tag_of] using inner_add_le_right u ((B.invariant_extends_to_all_levels δ).f i) ((B.invariant_extends_to_all_levels δ').h i)
  have le := (B.mixed_pair_orthogonal γ γ' i).mirror_inner_product_nonpos u
  exact ⟨(B.mixed_pair_orthogonal γ γ' i).zeta_map_compl_le_sup (add_nonneg (ge _ _) (ge _ _)), by linarith [ge γ γ', ge γ' γ]⟩
theorem smul_component_bounds (B : measure_supported_on_interval_with_add_smul_inner_product_axioms X) (γ : bounded_measurable_function (p := p)) (i : ℕ) :
    (B.invariant_extends_to_all_levels γ.ceil_power_op).f i ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.invariant_extends_to_all_levels γ).h i = B.tag_of γ.op_a γ.op_b i := by
  have hs := (B.smul ((p + 1) / 2) γ (γ.smul ((p + 1) / 2)) fun _ => rfl).H (dual_basis_finite_support i)
  rw [full_equivalence_data.h, ← smul_H_component, ← hs]
  refine cross_pairing_equality (D := B.invariant_extends_to_all_levels (γ.ceil_power_op.sub_bounded_measurable_valuations γ.op_a)) (B.add _ _ _ fun μ => ?_) (B.add _ _ _ fun μ => ?_) i
  · exact (add_tsub_cancel_of_le (tsub_le_self : γ.op_a.1 μ ≤ γ.ceil_power_op.1 μ)).symm
  · change _ = _ - _ + (_ - (_ - _))
    rw [tsub_tsub_eq_min, min_comm, tsub_add_min]
theorem combined_component_index_relation (B : measure_supported_on_interval_with_add_smul_inner_product_axioms X) (γ γ') : a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) (B.tag_of γ γ' 1) = B.tag_of γ γ' 0 := by
  rw [measure_supported_on_interval_with_add_smul_inner_product_axioms.tag_of, norm_preserving_map_additive, module_map_equiv _ _ _ (basis_ne_zero_x 1), module_map_eq _ _ _ (dual_basis_finite_support 1), swap_map_eval_on_embedding,
    show _ ∘ₗ _ = _ from swap_map_composition_with 0 1 1, Equiv.swap_apply_right, measure_supported_on_interval_with_add_smul_inner_product_axioms.tag_of]

end entropy_decomposition_determinant.probabilistic_independence_bounds.orthogonal_family_cross_orthogonality
