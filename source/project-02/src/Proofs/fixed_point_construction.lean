module

public import Proofs.extension_compatibility
import Proofs.spectral_sum_isometry

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.extension_compatibility
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open full_equivalence_data shifted_map_pairing_identities

theorem d_map_add_smul {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N} (d : equivariant_matroid_morphism a b) {x x' z : M.F}
    (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map x) (d.to_module_map x')) (hz : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element x x' z) (t : ℝ≥0) :
    d.to_module_map (z ⊞₂ t • x) = d.to_module_map z ⊞₂ t • d.to_module_map x := by
  simp only [equivariant_matroid_morphism.to_module_map]
  rw [d_map_add, d_map_smul]
  rw [d_map_smul, bregman_smul_right, bregman_smul_right, (triple_relation_preservation d.tosubmodule_morphism h hz).2.1]

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
structure canonical_submodule_pair (σ : full_setup_structure K p) (l : ℝ≥0) (Φ : approximation_structure_probabilistic_independence_bounds (l • σ.X) 0) (u : σ.S.src.M.F) : Prop where
  nonneg_measure_cond : nonneg_measure_condition p σ.B.m l
  interleaved_element_construction : σ.S.d.to_module_map Φ.interleaved_element_construction = σ.B.tag_of (bounded_measurable_function.const l).op_b (bounded_measurable_function.const l).op_a 0
  geometric_sum_def : σ.S.d.to_module_map u = σ.B.tag_of (bounded_measurable_function.const l).op_a (bounded_measurable_function.const l).op_b 0
  fixed : ∀ g, σ.S.src.a.to_module_map (reindex_hom_x p nat_succ_embedding g) u = u
  eval_with_bound : σ.X.pairwise_condition_abbreviation 0 u
def corrected_point {σ : full_setup_structure K p} (l : ℝ≥0) (u : σ.S.src.M.F) : σ.S.src.M.F := u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0

set_option linter.unusedSectionVars false
namespace canonical_submodule_pair
variable {σ : full_setup_structure K p} {l : ℝ≥0} {Φ : approximation_structure_probabilistic_independence_bounds (l • σ.X) 0} {u : σ.S.src.M.F} (h : canonical_submodule_pair σ l Φ u)
include h
theorem orthogonality_of_d_images : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (σ.S.d.to_module_map Φ.interleaved_element_construction) (σ.S.d.to_module_map u) := by
  rw [h.interleaved_element_construction, h.geometric_sum_def]
  exact σ.B.mixed_pair_orthogonal _ _ 0
theorem vanishing_u : (l • σ.X).pairwise_condition_abbreviation 0 u := (f_h_dependent σ.X 0).mirror_smul_pair h.eval_with_bound l
omit h in
theorem vanishing_phi (Φ : approximation_structure_probabilistic_independence_bounds (l • σ.X) 0) : (l • σ.X).pairwise_condition_abbreviation 0 Φ.interleaved_element_construction :=
  (f_h_dependent _ 0).mirror_add (approximation_structure_probabilistic_independence_bounds.bounded_pairwise_condition.coefficients_vanish_at_b Φ Φ.eval_with_bound).1 ((f_h_dependent _ 0).mirror_smul_x (f_h_dependent _ 0).mirror_point_n_prime _)
theorem corrected_point_invariant (g : eventually_basis_fixing_subgroup p) : σ.S.src.a.to_module_map (reindex_hom_x p nat_succ_embedding g) (corrected_point l u) = corrected_point l u := by
  rw [corrected_point, norm_preserving_map_additive, shifted_map_pairing_identities.matrix_toLin_smul_apply, h.fixed, action_h_zero_is_fixed]
theorem d_map_relation_phi_b : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (σ.S.d.to_module_map Φ.b) (σ.S.d.to_module_map (corrected_point l u)) := by
  have o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (σ.S.d.to_module_map ((l • σ.X).f 0)) (σ.S.d.to_module_map ((l • σ.X).h 0)) := (σ.nonscalar_mult_preserves_span l).eval_shift_hom.step_bound_transfer
  rw [← Φ.b_decomposition, corrected_point, d_map_add_smul _ o (vanishing_phi Φ), d_map_add_smul _ o.symm h.vanishing_u.symm]
  exact (o.smul _).box h.orthogonality_of_d_images (o.mirror_smul_pair (triple_relation_preservation _ o (vanishing_phi Φ)).1 _)
    (o.mirror_smul_pair (triple_relation_preservation _ o h.vanishing_u).1 _)
theorem relation_phi_b_lu : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Φ.b (corrected_point l u) := orthogonality_preserved_by_partial_spectral_sum σ.S.d.tosubmodule_morphism h.d_map_relation_phi_b
theorem d_map_bound_delta (δ : bounded_measurable_function) : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (σ.S.d.to_module_map Φ.b) (σ.S.d.to_module_map (corrected_point l u)) ((σ.B.invariant_extends_to_all_levels δ).f 1) := by
  have o := f_h_dependent (σ.B.invariant_extends_to_all_levels δ) 1
  have eval_shift_hom := (σ.nonscalar_mult_preserves_span l).eval_shift_hom
  have kf : ∀ γ, (σ.B.invariant_extends_to_all_levels δ).pairwise_condition_abbreviation 1 ((σ.B.invariant_extends_to_all_levels γ).f 0) := fun γ =>
    (σ.B.Le_implies_mem γ δ).equiv_f_v_orthogonality (dual_basis_finite_support 1) (by simp) (basis_ne_zero_x 0) (.inl (by simp))
  have uniform_zero_bound : ∀ γ, (σ.B.invariant_extends_to_all_levels δ).pairwise_condition_abbreviation 1 ((σ.B.invariant_extends_to_all_levels γ).h 0) := fun γ => (σ.B.Le_implies_mem γ δ).orthogonality_X_h_distinct_indices _ zero_ne_one
  refine (symmetric_relation_transfer h.d_map_relation_phi_b o ?_ ?_).1
  · rw [← Φ.b_decomposition, d_map_add_smul _ eval_shift_hom.step_bound_transfer (vanishing_phi Φ), h.interleaved_element_construction, ← eval_shift_hom.1]
    exact o.mirror_add (o.mirror_add (kf _) (uniform_zero_bound _)) (o.mirror_smul_x (kf _) _)
  · rw [corrected_point, d_map_add_smul _ eval_shift_hom.step_bound_transfer.symm h.vanishing_u.symm, h.geometric_sum_def, ← eval_shift_hom.2]
    exact o.mirror_add (o.mirror_add (kf _) (uniform_zero_bound _)) (o.mirror_smul_x (uniform_zero_bound _) _)
theorem bound_for_constrained_G {G : full_equivalence_data σ.S.src.a} (hc : all_four_evals_vanish σ.X G) (hG : Φ.bounded_pairwise_condition G 0) (hu : G.pairwise_condition_abbreviation 1 u) :
    step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element Φ.b (corrected_point l u) (G.f 1) ∧ step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element Φ.b (corrected_point l u) (G.h 1) := by
  have hc' : all_four_evals_vanish (l • σ.X) G := by simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2] using hc.smul l 1
  have o := f_h_dependent G 1
  exact symmetric_relation_transfer h.relation_phi_b_lu o (Φ.successor_coefficients_vanish hc' (hG 2 le_rfl) 0).1
    (o.mirror_add hu (o.mirror_smul_x (hc'.orthogonality_X_h_distinct_indices G zero_ne_one) _))
theorem positivity_and_bound_of_z {z : σ.S.src.M.F} (hf : inner_product_form z ((l • σ.X).f 0) = 0) (hh : inner_product_form z ((l • σ.X).h 0) = 0)
    (h₁ : 0 ≤ inner_product_form z Φ.interleaved_element_construction) (h₂ : 0 ≤ inner_product_form z u) : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element Φ.b (corrected_point l u) z ∧ 0 ≤ inner_product_form z (corrected_point l u) := by
  have h₃ := inner_add_le_right z Φ.interleaved_element_construction ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).f 0)
  have h₄ := inner_add_le_right z u ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0)
  rw [Φ.b_decomposition, bregman_smul_right, hf, mul_zero, add_zero] at h₃
  rw [bregman_smul_right, hh, mul_zero, add_zero] at h₄
  exact ⟨h.relation_phi_b_lu.zeta_map_compl_le_sup (add_nonneg (h₁.trans h₃) (h₂.trans h₄)), h₂.trans h₄⟩

theorem extension_d_map_identity {T : partial_rref_form K (eventually_basis_fixing_subgroup p)} (E : Ext (σ.S.residue_map_abbrev (reindex_hom_x p nat_succ_embedding)) T)
    {c : equivariant_matroid_morphism (σ.S.src.a.comp (reindex_hom_x p nat_succ_embedding)) T.src.a} (hc : finite_strict_complete_distance.isometric_submodule_morphism c.tosubmodule_morphism Φ.b (E.i.to_module_map (corrected_point l u)))
    (hd : ∀ x, inner_product_form (σ.S.d.to_module_map x) (σ.S.d.to_module_map Φ.b) ≤ inner_product_form x Φ.b →
      step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (σ.S.d.to_module_map Φ.b) (σ.S.d.to_module_map (corrected_point l u)) (σ.S.d.to_module_map x) → T.d.to_module_map (c.to_module_map x) = E.i'.to_module_map (σ.S.d.to_module_map x)) :
    T.d.to_module_map (c.to_module_map Φ.H₀ ⊞₂ E.i.to_module_map (corrected_point l u)) = E.i'.to_module_map ((σ.B.invariant_extends_to_all_levels (bounded_measurable_function.const l).ceil_power_op).f 1) := by
  obtain ⟨-, split, prod, -⟩ := σ.existence_of_gamma h.nonneg_measure_cond Φ
  have o := h.d_map_relation_phi_b
  have bound_upper_root_height_bounds_3 := h.d_map_bound_delta (bounded_measurable_function.const l).ceil_power_op
  have scaled_k_pow8 : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (σ.S.d.to_module_map Φ.b) (σ.S.d.to_module_map (corrected_point l u)) (σ.S.d.to_module_map Φ.H₀) :=
    split ▸ o.mirror_add o.mirror_point_n bound_upper_root_height_bounds_3
  have e₁ := hd _ prod.le scaled_k_pow8
  have e₂ : T.d.to_module_map (E.i.to_module_map (corrected_point l u)) = E.i'.to_module_map (σ.S.d.to_module_map (corrected_point l u)) := E.comm _
  have galois_equivariant_pair_implies_approx_sequence : inner_product_form (T.d.to_module_map (c.to_module_map Φ.H₀)) (T.d.to_module_map (E.i.to_module_map (corrected_point l u))) = inner_product_form (c.to_module_map Φ.H₀) (E.i.to_module_map (corrected_point l u)) := by
    rw [e₁, e₂, group_compatible_matroid_morphism.to_module_map, group_compatible_matroid_morphism.to_module_map, preserves_distance_matroid_filtration_valuation, o.relation_implies_negation scaled_k_pow8, prod]
    exact ((hc.H_dominates_image.relation_implies_negation (hc.step_bound_transfer _)).trans (congrArg _ (hc.up_n_eq_low_iff _))).symm
  refine (d_map_add T.d.tosubmodule_morphism galois_equivariant_pair_implies_approx_sequence.le).trans ?_
  change T.d.to_module_map _ ⊞₂ T.d.to_module_map _ = _
  rw [e₁, e₂, group_compatible_matroid_morphism.to_module_map, group_compatible_matroid_morphism.to_module_map, ← isometry_preserves_addition_matroid_filtration_valuation, split, add2_comm (σ.S.d.to_module_map Φ.b), o.add_right_inv bound_upper_root_height_bounds_3]
  rfl

theorem exists_modular_inverse_of_two : ∃ (T : partial_rref_form K (eventually_basis_fixing_subgroup p)) (E : Ext (σ.S.residue_map_abbrev (reindex_hom_x p nat_succ_embedding)) T) (Q : single_map_equivalence_data T.src.a),
    (∀ v ≠ 0, T.d.to_module_map (Q.F v) = E.i'.to_module_map ((σ.B.invariant_extends_to_all_levels (bounded_measurable_function.const l).ceil_power_op).F (lmap_domain_finsupp nat_succ_embedding v))) ∧
    (p ^ 2 + 1) * norm_from_origin (Q.F (e p 0)) ^ 2 ≤ norm_at_infty (fun s => Q.F (one_point_to_finsupp s)) ^ 2 ∧
    (∀ G, all_four_evals_vanish σ.X G → Φ.bounded_pairwise_condition G 0 → G.pairwise_condition_abbreviation 1 u → Q.bounded_pairwise_condition ((G.residue_map_abbrev nat_succ_embedding).le_map_bounded_linear_combination_extremality_3 E.i)) ∧
    ∀ z, inner_product_form z ((l • σ.X).f 0) = 0 → inner_product_form z ((l • σ.X).h 0) = 0 → 0 ≤ inner_product_form z Φ.H₀ → 0 ≤ inner_product_form z Φ.interleaved_element_construction → 0 ≤ inner_product_form z u →
      0 ≤ inner_product_form (E.i.to_module_map z) (Q.F (e p 0)) := by
  obtain ⟨T, E, c, hc, T_r_determine_point, hd⟩ :=
    extension_of_invariant_pair (σ.S.residue_map_abbrev (reindex_hom_x p nat_succ_embedding)) Φ.b (corrected_point l u) h.d_map_relation_phi_b Φ.group_action_fixes_b h.corrected_point_invariant
  obtain ⟨Q, hQ, -, star, -, hG⟩ := Φ.exists_modular_inverse_of_two σ.S.src.one (σ.existence_of_gamma h.nonneg_measure_cond Φ).1.le c hc fun g => by
    rw [← E.i.iso_map_commutes_with_equiv, group_action_on_matroid.comp_coe_2, h.corrected_point_invariant]
  refine ⟨T, E, Q, fun v frame_derivative_formula => ?_, star, fun G hc' hK hu => ?_, fun z hf hh h₀ h₁ h₂ => ?_⟩
  · obtain ⟨g, rfl⟩ := gamma_exists_for_related_forms frame_derivative_formula
    rw [← Q.module_map_equiv g _ (basis_ne_zero_x 0), T.d.iso_map_commutes_with_equiv, hQ, h.extension_d_map_identity E hc hd, ← E.i'.iso_map_commutes_with_equiv, group_action_on_matroid.comp_coe_2, action_f_successor_via_F _ g 0]
  · obtain ⟨G', eval_shift_hom, eval_with_bound⟩ := hG G hK
    obtain ⟨kf, uniform_zero_bound⟩ := h.bound_for_constrained_G hc' hK hu
    have eval_shifted : c.to_module_map ((G.residue_map_abbrev nat_succ_embedding).f 0) = E.i.to_module_map ((G.residue_map_abbrev nat_succ_embedding).f 0) := T_r_determine_point _ (by rwa [reindex_f_eq])
    have algebra_extension_property_valuation_approximation_main : c.to_module_map ((G.residue_map_abbrev nat_succ_embedding).h 0) = E.i.to_module_map ((G.residue_map_abbrev nat_succ_embedding).h 0) := T_r_determine_point _ (by rwa [reindex_h_eq])
    rwa [single_map_equivalence_data.bounded_pairwise_condition, pairwise_condition_abbreviation, pairwise_condition_abbreviation, eval_shift_hom.1, eval_shift_hom.2, eval_shifted, algebra_extension_property_valuation_approximation_main] at eval_with_bound
  · obtain ⟨val_D_L, h₃⟩ := h.positivity_and_bound_of_z hf hh h₁ h₂
    rw [hQ]
    refine le_trans (add_nonneg ?_ ?_) (inner_add_le_right _ _ _)
    · rw [← T_r_determine_point z val_D_L]
      exact h₀.trans (distance_increases_under_map_probabilistic_independence_bounds c.tosubmodule_morphism _ _)
    · rwa [group_compatible_matroid_morphism.to_module_map, group_compatible_matroid_morphism.to_module_map, preserves_distance_matroid_filtration_valuation]
end canonical_submodule_pair

end entropy_decomposition_determinant.probabilistic_independence_bounds.extension_compatibility
