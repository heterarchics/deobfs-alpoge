module

public import Proofs.bounded_measurable_functions
public import Proofs.isometry_action_invariance

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.orthogonal_family_cross_orthogonality
open normed_smul_metric_space katet_metric_space full_equivalence_data shifted_map_pairing_identities
theorem norm_equality_from_bound {E : Type*} [MetricSpace E] [normed_smul_metric_space E] {x y : E} (h : p_adic_norm_formula x ^ 2 ≤ p_adic_norm_formula y ^ 2)
    (h' : p_adic_norm_formula y ^ 2 ≤ fin_sum_inclusion x y) : x = y := by
  rw [fin_sum_inclusion] at h'
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
  {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
section integral_generator_norm
variable {X Y A A' C D T : full_equivalence_data a}
private theorem seq_f_h_orthogonality (X : full_equivalence_data a) (i : ℕ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.f i) (X.h i) :=
  X.F_H_compatibility (basis_vector_is_finite_support i) (by simp)
theorem dual_pair_Y_f (h : all_four_evals_vanish X Y) (i j : ℕ) : Y.pairwise_condition_abbreviation i (X.f j) :=
  h.equiv_relation_F_H_pairing (basis_vector_is_finite_support i) (by simp) (basis_ne_zero_x j) <| by
    rcases eq_or_ne i j with rfl | hij; exacts [.inr ⟨1, (one_smul _ _).symm⟩, .inl (by simp [hij])]
theorem dual_pair_Y_h (h : all_four_evals_vanish X Y) (i j : ℕ) : Y.pairwise_condition_abbreviation i (X.h j) :=
  h.equiv_relation_H_H_pairing (basis_vector_is_finite_support i) (by simp) (basis_vector_is_finite_support j) <| by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, (one_smul _ _).symm⟩, .inl (by simp [hij.symm])]
theorem dual_pair_cross_h_f_orthogonal (h : all_four_evals_vanish X Y) {i j : ℕ} (hij : i ≠ j) : fin_sum_inclusion (X.h i) (Y.f j) = 0 := by
  rw [hermitian_trace_form_symmetric, h.symm.f_h_inner_product (basis_vector_is_finite_support i) (basis_ne_zero_x j)]; simp [hij]
theorem dual_pair_f_f_orthogonal (h : all_four_evals_vanish X Y) {i j : ℕ} (hij : i ≠ j) : fin_sum_inclusion (X.f i) (Y.f j) = 0 := by
  simpa [h.f_h_inner_product (basis_vector_is_finite_support j) (basis_ne_zero_x i), hij.symm] using
    ((seq_f_h_orthogonality Y j).bilinear_form_tau_equivalence _).1 (dual_pair_Y_f h j i)
theorem dual_pair_decomposition (hC : structured_height_bound A D C) (hT : structured_height_bound A' D T) (i : ℕ) :
    C.f i ⊞₂ T.h i = A.f i ⊞₂ A'.h i := by
  have o := seq_f_h_orthogonality D i
  rw [show C.f i = _ from hC.F (basis_ne_zero_x i), show T.h i = _ from hT.H (basis_vector_is_finite_support i)]
  have hx := dual_pair_Y_f hC.1 i i
  have hy := dual_pair_Y_h hT.1 i i
  rw [← o.symm.smooth_add_assoc (o.between_add_closed hx o.mirror_point_n).symm hy.symm, op_commutativity (A.f i ⊞₂ D.f i),
    ← o.smooth_add_assoc hy hx, o.between_add_n_identity (o.between_add_closed hy hx), op_commutativity]
theorem dual_pair_indexed (h : structured_height_bound X Y C) (i : equivariant_morphism_structure a b) : structured_height_bound (X.map_isometry_bounded_linear_combination_extremality_2 i) (Y.map_isometry_bounded_linear_combination_extremality_2 i) (C.map_isometry_bounded_linear_combination_extremality_2 i) :=
  ⟨(equiv_iff_alt i).2 h.1, (congrArg i.to_module_map h.2.1).trans (map_preserves_addition_matroid_filtration_valuation i.hom (i.theta_log_map Unit) _ _),
    (congrArg i.to_module_map h.2.2).trans (map_preserves_addition_matroid_filtration_valuation i.hom (i.theta_log_map Unit) _ _)⟩
theorem indexed_component_V (X : full_equivalence_data a) (i : equivariant_morphism_structure a b) :
    (X.map_isometry_bounded_linear_combination_extremality_2 i).V = i.to_module_map X.V ∧ (X.map_isometry_bounded_linear_combination_extremality_2 i).V' = i.to_module_map X.V' :=
  ⟨(map_preserves_addition_matroid_filtration_valuation i.hom (i.theta_log_map Unit) _ _).symm, (map_preserves_addition_matroid_filtration_valuation i.hom (i.theta_log_map Unit) _ _).symm⟩
theorem morphism_preserves_V_orthogonal_family_cross_orthogonality {d : equivariant_matroid_morphism a b} {X' : full_equivalence_data b} (h : d.perm_preserves_agreement_sets X X') :
    d.to_module_map X.V = X'.V ∧ d.to_module_map X.V' = X'.V' := by
  have f₁ : X'.f 1 = d.to_module_map (X.f 1) := h.F (basis_ne_zero_x 1)
  have h₁ : X'.h 1 = d.to_module_map (X.h 1) := h.H (basis_vector_is_finite_support 1)
  exact ⟨(inverse_isometry_additive_under_condition d.tochain_transfer_class ((congrArg₂ fin_sum_inclusion h.1 f₁).symm.trans
    (X'.inner_product_zero.trans X.inner_product_zero.symm)).le).trans (congrArg₂ (· ⊞₂ ·) h.1 f₁).symm,
    (inverse_isometry_additive_under_condition d.tochain_transfer_class ((congrArg₂ fin_sum_inclusion h.2 h₁).symm.trans
    (X'.orthogonality_eq.trans X.orthogonality_eq.symm)).le).trans (congrArg₂ (· ⊞₂ ·) h.2 h₁).symm⟩

end integral_generator_norm

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : full_equivalence_data a}
  (B : hilbert_space_like_structure X)
def is_orthogonal_family (i : ℕ) (u : M.F) : Prop := ∀ δ, (B.is_orthogonal_to_span_generalized δ).pairwise_condition_abbreviation i u ∧ fin_sum_inclusion u ((B.is_orthogonal_to_span_generalized δ).f i) = 0
variable {B} {i j : ℕ} {u v : M.F}
theorem is_orthogonal_family.box_orthogonal_to_h (h : is_orthogonal_family B i u) (δ) : fin_sum_inclusion u ((B.is_orthogonal_to_span_generalized δ).h i) = 0 := by
  rw [(seq_f_h_orthogonality (B.is_orthogonal_to_span_generalized δ) i).pairing_antisymmetry_row_update_invariants (h δ).1, (h δ).2, neg_zero]
theorem is_orthogonal_family.box (h : is_orthogonal_family B i u) (h' : is_orthogonal_family B i v) : is_orthogonal_family B i (u ⊞₂ v) := fun δ => by
  have o := seq_f_h_orthogonality (B.is_orthogonal_to_span_generalized δ) i
  refine ⟨o.between_add_closed (h δ).1 (h' δ).1, ?_⟩
  rw [hermitian_trace_form_symmetric, o.bilinear_addition_formula (h δ).1 (h' δ).1, hermitian_trace_form_symmetric, (h δ).2, hermitian_trace_form_symmetric, (h' δ).2, add_zero]
theorem is_orthogonal_family.smul (h : is_orthogonal_family B i u) (t : ℝ≥0) : is_orthogonal_family B i (t • u) := fun δ =>
  ⟨(seq_f_h_orthogonality (B.is_orthogonal_to_span_generalized δ) i).mirror_smul_x (h δ).1 t, by rw [inner_smul_left_nnreal, (h δ).2, mul_zero]⟩
theorem f_component_orthogonal_family (B : hilbert_space_like_structure X) (γ) (h : j ≠ i) : is_orthogonal_family B i ((B.is_orthogonal_to_span_generalized γ).f j) := fun δ =>
  ⟨dual_pair_Y_f (B.sub_right_in γ δ) i j, dual_pair_f_f_orthogonal (B.sub_right_in γ δ) h⟩
theorem h_component_orthogonal_family (B : hilbert_space_like_structure X) (γ) (h : j ≠ i) : is_orthogonal_family B i ((B.is_orthogonal_to_span_generalized γ).h j) := fun δ =>
  ⟨dual_pair_Y_h (B.sub_right_in γ δ) i j, dual_pair_cross_h_f_orthogonal (B.sub_right_in γ δ) h⟩
theorem combined_component_orthogonal_family (B : hilbert_space_like_structure X) (γ γ') (h : j ≠ i) : is_orthogonal_family B i (B.tag_of γ γ' j) :=
  (f_component_orthogonal_family B γ h).box (h_component_orthogonal_family B γ' h)
theorem is_orthogonal_family.tag_of (h : is_orthogonal_family B i u) (γ γ') :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.tag_of γ γ' i) (B.tag_of γ' γ i) u ∧ fin_sum_inclusion u (B.tag_of γ γ' i) = 0 := by
  have o' := (seq_f_h_orthogonality (B.is_orthogonal_to_span_generalized γ') i).symm
  have k₁ := (dual_pair_Y_f (B.sub_right_in γ γ') i i).symm
  refine ⟨?_, ?_⟩
  · rw [hilbert_space_like_structure.tag_of, hilbert_space_like_structure.tag_of, op_commutativity ((B.is_orthogonal_to_span_generalized γ').f i)]
    exact o'.relation_additive_row_update_invariants (seq_f_h_orthogonality _ i) k₁ (dual_pair_Y_h (B.sub_right_in γ γ') i i).symm (h γ').1.symm (h γ).1
  · rw [hilbert_space_like_structure.tag_of, o'.additive_pairing k₁ (h γ').1.symm, (h γ).2, h.box_orthogonal_to_h, add_zero]
theorem smul_p_component_bounds (B : hilbert_space_like_structure X) (γ : bounded_measurable_function (p := p)) (i : ℕ) :
    (B.is_orthogonal_to_span_generalized γ.nat_ceil_bound_bounded_arithmetic_instances_3).f i ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.is_orthogonal_to_span_generalized γ).h i = B.tag_of γ.op_a γ.op_b i := by
  have hC := B.add γ.op_a (γ.nat_ceil_bound_bounded_arithmetic_instances_3.sub_bounded_measurable_valuations γ.op_a) γ.nat_ceil_bound_bounded_arithmetic_instances_3 fun _ =>
    (add_tsub_cancel_of_le tsub_le_self).symm
  have hT := B.add γ.op_b (γ.nat_ceil_bound_bounded_arithmetic_instances_3.sub_bounded_measurable_valuations γ.op_a) (γ.smul ((p + 1) / 2)) fun μ => by
    change _ = _ - _ + (_ - (_ - _))
    rw [tsub_tsub_eq_min, min_comm, tsub_add_min]
  rw [← smul_H_component, ← (B.smul _ γ (γ.smul _) fun _ => rfl).H (basis_vector_is_finite_support i), dual_pair_decomposition hC hT i]
  rfl
theorem boundary_step_zero_eq_origin (B : hilbert_space_like_structure X) (γ γ') :
    a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) (B.tag_of γ γ' 1) = B.tag_of γ γ' 0 := by
  have hf : a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) ((B.is_orthogonal_to_span_generalized γ).f 1) = (B.is_orthogonal_to_span_generalized γ).f 0 := by
    rw [(B.is_orthogonal_to_span_generalized γ).module_map_equiv _ _ (basis_ne_zero_x 1), swap_action_on_basis, Equiv.swap_apply_right]
  have hh : a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) ((B.is_orthogonal_to_span_generalized γ').h 1) = (B.is_orthogonal_to_span_generalized γ').h 0 :=
    ((B.is_orthogonal_to_span_generalized γ').module_map_eq _ _ (basis_vector_is_finite_support 1)).trans
      (congrArg _ ((swap_action_on_dual_basis 0 1 1).trans (by rw [Equiv.swap_apply_right])))
  rw [hilbert_space_like_structure.tag_of, hilbert_space_like_structure.tag_of, complex_shift_existence, hf, hh]

end entropy_decomposition_determinant.probabilistic_independence_bounds.orthogonal_family_cross_orthogonality
