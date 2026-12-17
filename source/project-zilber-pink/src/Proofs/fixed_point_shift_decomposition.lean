module
public import Proofs.extension_data_compatibility
import Proofs.isometry_action_invariance

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.extension_compatibility
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open full_equivalence_data shifted_map_pairing_identities

theorem d_map_add_smul_eq {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N} (d : equivariant_matroid_morphism a b)
    {x x' z : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map x) (d.to_module_map x')) (hz : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate x x' z) (t : ℝ≥0) :
    d.to_module_map (z ⊞₂ t • x) = d.to_module_map z ⊞₂ t • d.to_module_map x := by
  have hk := relation_triple_preserved_under_embedding d.tochain_transfer_class h hz
  have hle : fin_sum_inclusion (d.to_module_map z) (d.to_module_map (t • x)) ≤ fin_sum_inclusion z (t • x) := by
    rw [equivariant_matroid_morphism.to_module_map, equivariant_matroid_morphism.to_module_map, inverse_isometry_preserves_smul, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, hk.2.1]
  rw [equivariant_matroid_morphism.to_module_map, inverse_isometry_additive_under_condition d.tochain_transfer_class hle, inverse_isometry_preserves_smul]
  rfl

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
structure canonical_submodule_pair (σ : full_setup_structure K p) (l : ℝ≥0) (Φ : approximation_structure_probabilistic_independence_bounds (l • σ.X) 0) (u : σ.S.src.M.F) : Prop where
  nonneg_measure_cond : nonneg_measure_condition p σ.B.m l
  reindex_family_via_equiv_structure_transfer_via_reindexing : σ.S.d.to_module_map Φ.reindex_family_via_equiv_structure_transfer_via_reindexing = σ.B.tag_of (bounded_measurable_function.const l).op_b (bounded_measurable_function.const l).op_a 0
  trace_of_triple_product : σ.S.d.to_module_map u = σ.B.tag_of (bounded_measurable_function.const l).op_a (bounded_measurable_function.const l).op_b 0
  fixed : ∀ g, σ.S.src.a.to_module_map (reindex_hom_x p nat_succ_embedding g) u = u
  phi_from_scaled : σ.X.pairwise_condition_abbreviation 0 u
def shifted_element_def {σ : full_setup_structure K p} (l : ℝ≥0) (u : σ.S.src.M.F) : σ.S.src.M.F :=
  u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0

namespace canonical_submodule_pair
variable {σ : full_setup_structure K p} {l : ℝ≥0} {Φ : approximation_structure_probabilistic_independence_bounds (l • σ.X) 0} {u : σ.S.src.M.F} (h : canonical_submodule_pair σ l Φ u)
include h
theorem d_map_phi_u_related : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (σ.S.d.to_module_map Φ.reindex_family_via_equiv_structure_transfer_via_reindexing) (σ.S.d.to_module_map u) := by
  rw [h.reindex_family_via_equiv_structure_transfer_via_reindexing, h.trace_of_triple_product]
  exact σ.B.swap_pairing_is_orthogonal _ _ 0

theorem scaled_X_eval_at_zero_u : (l • σ.X).pairwise_condition_abbreviation 0 u :=
  (dual_pair_predicate_holds σ.X 0).mirror_smul_pair h.phi_from_scaled l

omit h in
theorem scaled_X_eval_at_zero_phi (Φ : approximation_structure_probabilistic_independence_bounds (l • σ.X) 0) : (l • σ.X).pairwise_condition_abbreviation 0 Φ.reindex_family_via_equiv_structure_transfer_via_reindexing := by
  have ho := dual_pair_predicate_holds (l • σ.X) 0
  exact ho.between_add_closed (approximation_structure_probabilistic_independence_bounds.bounded_pairwise_condition.g_level_zero_properties Φ Φ.phi_from_scaled).1 (ho.mirror_smul_x ho.between_self _)

omit h in
private theorem d_map_preserves_eval_zero {z : σ.S.src.M.F} (hz : (l • σ.X).pairwise_condition_abbreviation 0 z) :
    (l • σ.X').pairwise_condition_abbreviation 0 (σ.S.d.to_module_map z) := by
  have hc := σ.eval_shift_hom.smul l
  show step_function_structure_entropy_decomposition_determinant.good_matrix_predicate ((l • σ.X').f 0) ((l • σ.X').h 0) (σ.S.d.to_module_map z)
  rw [hc.1, hc.2]
  exact (relation_triple_preserved_under_embedding σ.S.d.tochain_transfer_class hc.transitive_via hz).1

private theorem d_map_shift_decomposition :
    σ.S.d.to_module_map Φ.b = σ.S.d.to_module_map Φ.reindex_family_via_equiv_structure_transfer_via_reindexing ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X').f 0 ∧
    σ.S.d.to_module_map (shifted_element_def l u) = σ.S.d.to_module_map u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X').h 0 := by
  have hc := σ.eval_shift_hom.smul l
  have hb := (approximation_structure_probabilistic_independence_bounds.bounded_pairwise_condition.g_level_zero_properties Φ Φ.phi_from_scaled).1
  have ho := dual_pair_predicate_holds (l • σ.X') 0
  rw [approximation_structure_probabilistic_independence_bounds.reindex_family_via_equiv_structure_transfer_via_reindexing, shifted_element_def, d_map_add_smul_eq σ.S.d hc.transitive_via.symm hb.symm, ← hc.2,
    d_map_add_smul_eq σ.S.d hc.transitive_via.symm h.scaled_X_eval_at_zero_u.symm, ← hc.2,
    (ho.symm.smul _).between_add_n_identity (ho.mirror_smul_pair (d_map_preserves_eval_zero hb) _).symm]
  exact ⟨rfl, rfl⟩

theorem a_map_fixes_shifted (g : eventually_basis_fixing_subgroup p) : σ.S.src.a.to_module_map (reindex_hom_x p nat_succ_embedding g) (shifted_element_def l u) = shifted_element_def l u := by
  rw [shifted_element_def, shifted_map_pairing_identities.complex_shift_existence, shifted_map_pairing_identities.matrix_vec_mul_smul, h.fixed, shifted_map_pairing_identities.action_h_zero_is_fixed]

theorem d_map_phi_b_shifted_related : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (σ.S.d.to_module_map Φ.b) (σ.S.d.to_module_map (shifted_element_def l u)) := by
  have ho := dual_pair_predicate_holds (l • σ.X') 0
  rw [h.d_map_shift_decomposition.1, h.d_map_shift_decomposition.2]
  exact (ho.smul _).box h.d_map_phi_u_related (ho.mirror_smul_pair (d_map_preserves_eval_zero (scaled_X_eval_at_zero_phi Φ)) _)
    (ho.mirror_smul_pair (d_map_preserves_eval_zero h.scaled_X_eval_at_zero_u) _)

theorem phi_b_shifted_related : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Φ.b (shifted_element_def l u) := relation_reflects_under_embedding σ.S.d.tochain_transfer_class h.d_map_phi_b_shifted_related

theorem d_map_phi_b_shifted_between (δ : bounded_measurable_function) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (σ.S.d.to_module_map Φ.b) (σ.S.d.to_module_map (shifted_element_def l u)) ((σ.B.is_orthogonal_to_span_generalized δ).f 1) := by
  have hP := dual_pair_predicate_holds (σ.B.is_orthogonal_to_span_generalized δ) 1
  have kf : ∀ γ, (σ.B.is_orthogonal_to_span_generalized δ).pairwise_condition_abbreviation 1 ((σ.B.is_orthogonal_to_span_generalized γ).f 0) := fun γ =>
    (σ.B.sub_right_in γ δ).equiv_relation_F_H_pairing (basis_vector_is_finite_support 1) (by simp) (basis_ne_zero_x 0) (.inl (by simp))
  have uniform_zero_bound_2 : ∀ γ, (σ.B.is_orthogonal_to_span_generalized δ).pairwise_condition_abbreviation 1 ((σ.B.is_orthogonal_to_span_generalized γ).h 0) := fun γ =>
    (σ.B.sub_right_in γ δ).support_disjointness _ (by norm_num)
  have el := σ.B.const_smul_eqv l
  have kl : (σ.B.is_orthogonal_to_span_generalized δ).pairwise_condition_abbreviation 1 (σ.S.d.to_module_map Φ.reindex_family_via_equiv_structure_transfer_via_reindexing) :=
    ((σ.exists_geodesic_segment h.nonneg_measure_cond Φ).2.2.2.2 δ 1 le_rfl).1
  have k₁ : (σ.B.is_orthogonal_to_span_generalized δ).pairwise_condition_abbreviation 1 (σ.S.d.to_module_map Φ.b) := by
    rw [h.d_map_shift_decomposition.1, ← el.1]
    exact hP.between_add_closed kl (hP.mirror_smul_x (kf (bounded_measurable_function.const l)) _)
  have k₂ : (σ.B.is_orthogonal_to_span_generalized δ).pairwise_condition_abbreviation 1 (σ.S.d.to_module_map (shifted_element_def l u)) := by
    rw [h.d_map_shift_decomposition.2, ← el.2, h.trace_of_triple_product, hilbert_space_like_structure.tag_of]
    exact hP.between_add_closed (hP.between_add_closed (kf (bounded_measurable_function.const l).op_a) (uniform_zero_bound_2 (bounded_measurable_function.const l).op_b))
      (hP.mirror_smul_x (uniform_zero_bound_2 (bounded_measurable_function.const l)) _)
  exact (relation_symmetric_exchange h.d_map_phi_b_shifted_related hP k₁ k₂).1

theorem phi_b_shifted_between_G_components {G : full_equivalence_data σ.S.src.a} (hc : all_four_evals_vanish σ.X G) (hG : Φ.bounded_pairwise_condition G 0)
    (hu : G.pairwise_condition_abbreviation 1 u) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Φ.b (shifted_element_def l u) (G.f 1) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Φ.b (shifted_element_def l u) (G.h 1) := by
  have ho := dual_pair_predicate_holds G 1
  have bound_composed : G.pairwise_condition_abbreviation 1 Φ.b := by
    simpa using ((approximation_structure_probabilistic_independence_bounds.bounded_pairwise_condition.g_level_zero_properties Φ hG).2 (e p 0) (dual_eval_map p 0) (basis_vector_is_finite_support 0) (by simp)).1
  have trace_norm_lt_one_implies_x_small : G.pairwise_condition_abbreviation 1 (shifted_element_def l u) :=
    ho.between_add_closed hu (ho.mirror_smul_x (ho.mirror_smul_x (hc.support_disjointness G zero_ne_one) l) _)
  exact relation_symmetric_exchange h.phi_b_shifted_related ho bound_composed trace_norm_lt_one_implies_x_small

theorem shifted_nonneg_and_separated {z : σ.S.src.M.F} (hf : fin_sum_inclusion z ((l • σ.X).f 0) = 0)
    (hh : fin_sum_inclusion z ((l • σ.X).h 0) = 0)
    (h₁ : 0 ≤ fin_sum_inclusion z Φ.reindex_family_via_equiv_structure_transfer_via_reindexing) (h₂ : 0 ≤ fin_sum_inclusion z u) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Φ.b (shifted_element_def l u) z ∧ 0 ≤ fin_sum_inclusion z (shifted_element_def l u) := by
  have ho := dual_pair_predicate_holds (l • σ.X) 0
  have e := (ho.symm.smul (((p : ℝ≥0) + 1) / 2)).between_add_n_identity
    (ho.mirror_smul_pair (approximation_structure_probabilistic_independence_bounds.bounded_pairwise_condition.g_level_zero_properties Φ Φ.phi_from_scaled).1 _).symm
  have i₁ := additive_pairing z Φ.reindex_family_via_equiv_structure_transfer_via_reindexing ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).f 0)
  have i₂ := additive_pairing z u ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0)
  rw [approximation_structure_probabilistic_independence_bounds.reindex_family_via_equiv_structure_transfer_via_reindexing] at h₁ i₁
  rw [e, inner_smul_right_normed_cone_structure, hf] at i₁
  rw [inner_smul_right_normed_cone_structure, hh, ← shifted_element_def] at i₂
  exact ⟨h.phi_b_shifted_related.zeta_triple_ordering_one (by linarith), by linarith⟩

theorem isometry_segment_distance {T : partial_rref_form K (eventually_basis_fixing_subgroup p)} (E : Ext (σ.S.lift_zmod_equidistribution_approximation (reindex_hom_x p nat_succ_embedding)) T)
    {c : equivariant_matroid_morphism (σ.S.src.a.comp (reindex_hom_x p nat_succ_embedding)) T.src.a}
    (hc : finite_strict_complete_distance.asymptotic_cone_structure c.tochain_transfer_class Φ.b (E.i.to_module_map (shifted_element_def l u)))
    (hd : ∀ x, fin_sum_inclusion (σ.S.d.to_module_map x) (σ.S.d.to_module_map Φ.b) ≤ fin_sum_inclusion x Φ.b →
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (σ.S.d.to_module_map Φ.b) (σ.S.d.to_module_map (shifted_element_def l u)) (σ.S.d.to_module_map x) →
        T.d.to_module_map (c.to_module_map x) = E.i'.to_module_map (σ.S.d.to_module_map x)) :
    T.d.to_module_map (c.to_module_map Φ.H₀ ⊞₂ E.i.to_module_map (shifted_element_def l u)) = E.i'.to_module_map ((σ.B.is_orthogonal_to_span_generalized (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3).f 1) := by
  obtain ⟨-, hH, hip, -, -⟩ := σ.exists_geodesic_segment h.nonneg_measure_cond Φ
  have ho := h.d_map_phi_b_shifted_related
  have W_c1_eq_M1_c := h.d_map_phi_b_shifted_between (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3
  have scaled_k_pow8 := ho.between_add_closed ho.mirror_point_n W_c1_eq_M1_c
  rw [← hH] at scaled_k_pow8
  have e₁ := hd Φ.H₀ hip.le scaled_k_pow8
  have e₂ : T.d.to_module_map (E.i.to_module_map (shifted_element_def l u)) = E.i'.to_module_map (σ.S.d.to_module_map (shifted_element_def l u)) := E.comm _
  have a₁ := hc.weight_inverse_exists.pairing_antisymmetry_row_update_invariants (hc.transitive_via Φ.H₀)
  rw [hc.invariant_2] at a₁
  have hle : fin_sum_inclusion (T.d.to_module_map (c.to_module_map Φ.H₀)) (T.d.to_module_map (E.i.to_module_map (shifted_element_def l u))) ≤
      fin_sum_inclusion (c.to_module_map Φ.H₀) (E.i.to_module_map (shifted_element_def l u)) := by
    rw [e₁, e₂, equivariant_morphism_structure.to_module_map, equivariant_morphism_structure.to_module_map, preserves_inner_product, ho.pairing_antisymmetry_row_update_invariants scaled_k_pow8, hip]
    exact a₁.ge
  refine (inverse_isometry_additive_under_condition T.d.tochain_transfer_class hle).trans ?_
  show T.d.to_module_map _ ⊞₂ T.d.to_module_map _ = _
  rw [e₁, e₂, equivariant_morphism_structure.to_module_map, equivariant_morphism_structure.to_module_map, equivariant_morphism_structure.to_module_map, ← map_preserves_addition_matroid_filtration_valuation, hH, op_commutativity (σ.S.d.to_module_map Φ.b),
    ho.between_add_n_identity W_c1_eq_M1_c]

theorem exists_inverse_of_two_mod_p_pow :
    ∃ (T : partial_rref_form K (eventually_basis_fixing_subgroup p)) (E : Ext (σ.S.lift_zmod_equidistribution_approximation (reindex_hom_x p nat_succ_embedding)) T) (Q : single_map_equivalence_data T.src.a),
    (∀ v ≠ 0, T.d.to_module_map (Q.F v) = E.i'.to_module_map ((σ.B.is_orthogonal_to_span_generalized (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3).F (lmap_domain_finsupp nat_succ_embedding v))) ∧
    (p ^ 2 + 1) * p_adic_norm_formula (Q.F (e p 0)) ^ 2 ≤ norm_at_infty (fun s => Q.F (one_point_to_finsupp s)) ^ 2 ∧
    (∀ G, all_four_evals_vanish σ.X G → Φ.bounded_pairwise_condition G 0 → G.pairwise_condition_abbreviation 1 u → Q.bounded_pairwise_condition ((G.lift_zmod_equidistribution_approximation nat_succ_embedding).map_isometry_bounded_linear_combination_extremality_2 E.i)) ∧
    ∀ z, fin_sum_inclusion z ((l • σ.X).f 0) = 0 → fin_sum_inclusion z ((l • σ.X).h 0) = 0 → 0 ≤ fin_sum_inclusion z Φ.H₀ → 0 ≤ fin_sum_inclusion z Φ.reindex_family_via_equiv_structure_transfer_via_reindexing →
      0 ≤ fin_sum_inclusion z u → 0 ≤ fin_sum_inclusion (E.i.to_module_map z) (Q.F (e p 0)) := by
  obtain ⟨T, E, c, hc, hci, hd⟩ :=
    extension_of_fixed_pair (σ.S.lift_zmod_equidistribution_approximation (reindex_hom_x p nat_succ_embedding)) Φ.b (shifted_element_def l u) h.d_map_phi_b_shifted_related Φ.action_fixes_b h.a_map_fixes_shifted
  obtain ⟨Q, hQ, -, h_nonzero_points_sum, -, h_frame_cond⟩ := approximation_structure_probabilistic_independence_bounds.exists_inverse_of_two_mod_p_pow Φ σ.S.src.one (σ.exists_geodesic_segment h.nonneg_measure_cond Φ).1.le
    c hc fun g => (E.i.morphism_equivariance g _).symm.trans (congrArg E.i.to_module_map (h.a_map_fixes_shifted g))
  have h0 : T.d.to_module_map (Q.F (e p 0)) = E.i'.to_module_map ((σ.B.is_orthogonal_to_span_generalized (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3).f 1) := by
    rw [hQ]
    exact h.isometry_segment_distance E hc hd
  refine ⟨T, E, Q, fun v boolean_component_weight => ?_, h_nonzero_points_sum, fun G power_series_homogenized_eval hG hu => ?_, fun z hf hh hH hbl hu => ?_⟩
  · obtain ⟨g, rfl⟩ := shifted_map_pairing_identities.exists_gamma_property boolean_component_weight
    rw [← Q.module_map_equiv g _ (basis_ne_zero_x 0), equivariant_matroid_morphism.morphism_equivariance, h0, ← equivariant_morphism_structure.morphism_equivariance]
    congr 1
    exact shifted_map_pairing_identities.equivariance_on_f_shifted _ g 0
  · obtain ⟨G', h_apply, term_osxqzu⟩ := h_frame_cond G hG
    obtain ⟨k₁, k₂⟩ := h.phi_b_shifted_between_G_components power_series_homogenized_eval hG hu
    rw [single_map_equivalence_data.bounded_pairwise_condition, pairwise_condition_abbreviation, pairwise_condition_abbreviation, h_apply.1, h_apply.2,
      hci ((G.lift_zmod_equidistribution_approximation nat_succ_embedding).f 0) (by rw [full_equivalence_data.reindex_f_eq]; simpa using k₁),
      hci ((G.lift_zmod_equidistribution_approximation nat_succ_embedding).h 0) (by rw [full_equivalence_data.reindex_h_commutes]; simpa using k₂)] at term_osxqzu
    exact term_osxqzu
  · obtain ⟨val_D_L, nz⟩ := h.shifted_nonneg_and_separated hf hh hbl hu
    rw [hQ, ← hci z val_D_L]
    have i₁ := additive_pairing (c.to_module_map z) (c.to_module_map Φ.H₀) (E.i.to_module_map (shifted_element_def l u))
    have i₂ : fin_sum_inclusion z Φ.H₀ ≤ fin_sum_inclusion (c.to_module_map z) (c.to_module_map Φ.H₀) := inverse_isometry_distance_increases c.tochain_transfer_class z Φ.H₀
    have i₃ : fin_sum_inclusion (c.to_module_map z) (E.i.to_module_map (shifted_element_def l u)) = fin_sum_inclusion z (shifted_element_def l u) := by
      rw [hci z val_D_L]
      exact preserves_inner_product _ _ _ _
    linarith

end canonical_submodule_pair

end entropy_decomposition_determinant.probabilistic_independence_bounds.extension_compatibility
