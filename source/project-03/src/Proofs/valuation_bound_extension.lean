module

public import Proofs.extension_compatibility
public import Proofs.approximation_transfer
public import Proofs.ultrapower_limit_convergence
import Proofs.signature_relation_transfer
import Proofs.lp_piecewise_measurable

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open full_equivalence_data orthogonal_family_cross_orthogonality shifted_map_pairing_identities
theorem extension_existence_with_valuation_bound (S : partial_rref_form K (eventually_basis_fixing_subgroup p)) {X : full_equivalence_data S.src.a} {X' : full_equivalence_data S.tgt.a} (hX : S.d.perm_preserves_agreement_sets X X')
    (z : S.tgt.M.F) (hz : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels X'.V X'.V' z) :
    ∃ (T : partial_rref_form K (eventually_basis_fixing_subgroup p)) (E : Ext S T) (Φ : approximation_structure_probabilistic_independence_bounds (X.le_map_bounded_linear_combination_extremality_3 E.i) 0) (Ψ : approximation_structure_probabilistic_independence_bounds (X.le_map_bounded_linear_combination_extremality_3 E.i).global_map 0), Φ.good_function_structure_probabilistic_independence_bounds E.i ∧
      inner_product_form (T.d.to_module_map (T.src.a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) Ψ.sig)) (E.i'.to_module_map z) ≤ inner_product_form (T.d.to_module_map Φ.sig) (E.i'.to_module_map z) := by
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  choose Φ Ψ pos var _ _ le using fun n : ℕ =>
    approximation_transfer_probabilistic_independence_bounds S.src.one S.d hX z hz (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := ultrafilter_extension_exists (Ultrafilter.of atTop : Ultrafilter ℕ) S
  obtain ⟨Φ', -, ⟨h_approx_bound_5, phi_equiv_frame⟩, -, pos', var'⟩ := approximation_structure_probabilistic_independence_bounds.full_limit_construction E hε Φ
  obtain ⟨Ψ₁, -, ⟨prob_indep_bound_2, approximation_bound_3⟩, -⟩ := approximation_structure_probabilistic_independence_bounds.full_limit_construction (E.project_x (galois_action_hom p)) (X := X.global_map) hε Ψ
  obtain ⟨ker_cod_restrict, hw_preserved, -⟩ := sig_preservation_under_eq (map_isometry_bounded_linear_combination_extremality_3 E.i X) Ψ₁
  refine ⟨T, E.toExt, Φ', ker_cod_restrict, ⟨fun Z => pos' Z fun n => pos n Z, fun Y => var' Y fun n => var n Y⟩, ?_⟩
  have stewart_theorem_identity_2 : stewart_theorem_identity (Ultrafilter.of atTop) fun n => S.src.a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) (Ψ n).sig :=
    prob_indep_bound_2.bounded_respects fun n => by rw [group_action_on_matroid.to_module_map, finite_strict_complete_distance.cone_maps_to_cone, step_function_structure_entropy_decomposition_determinant.map_measure_preserved]
  have lim : ∀ {x : ℕ → S.src.M.F}, stewart_theorem_identity (Ultrafilter.of atTop) x → Tendsto (fun n => inner_product_form (S.d.to_module_map (x n)) z)
      (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 (inner_product_form (T.d.to_module_map (E.U.lim x)) (E.i'.to_module_map z))) := fun hx => by
    rw [E.distance_commutes_with_ultrafilter_limit hx, E.constant_seq_limit_eq_embedding_i_prime]
    exact E.U'.inner_product_tendsto (fun _ => S.tgt.one) (hx.bounded_respects fun n => d_map_snd _ _) (stewart_theorem_identity.const z)
  have h := le_of_tendsto_of_tendsto' ((lim stewart_theorem_identity_2).sub hε) (lim h_approx_bound_5) le
  rwa [sub_zero, ← E.map_commutes_with_ultrafilter_limit _ prob_indep_bound_2, ← phi_equiv_frame, ← show ker_cod_restrict.sig = E.U.lim _ from hw_preserved.trans approximation_bound_3] at h
namespace full_setup_structure
variable (σ : full_setup_structure K p)
theorem square_relation_from_sigma {Y γ} (h : σ.compatibility_condition_extension_data_boundedness Y γ) : Y.S ^ 2 = γ.main_integral σ.B.m := by
  obtain ⟨T, E, Φ, -, good, -⟩ := extension_existence_with_valuation_bound σ.S h.eval_shift_hom 0
    (((σ.B.invariant_extends_to_all_levels γ).v_and_v_prime_orthogonal.step_decomposition_iff _).2 (by rw [inner_zero_right_normed_cone_structure_2, inner_zero_right_normed_cone_structure_2, add_zero]))
  have h₁ := (σ.push E).compatibility_quadratic_identity_galois_descent_heights (h.push E) Φ
    (nonpositive_at (level_2_relation_from (h.push E).compat (good.1 (σ.X.f 2)) (good.1 (σ.X.h 2))))
  rwa [map_preserves_S_bounded_linear_combination_extremality σ.S.src.one, measure_supported_on_interval_with_add_smul_inner_product_axioms.map_base_eq] at h₁
private theorem valuation_equality_under_bound_extension_data_boundedness {l : ℝ≥0} (hl : nonneg_measure_condition p σ.B.m l) (Φ : approximation_structure_probabilistic_independence_bounds (l • σ.X) 0) (Ψ : approximation_structure_probabilistic_independence_bounds (l • σ.global_map.X) 0)
    (h : inner_product_form (σ.S.d.to_module_map (σ.S.src.a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) Ψ.sig)) (σ.B.tag_of (bounded_measurable_function.const l).op_b (bounded_measurable_function.const l).op_a 0) ≤
      inner_product_form (σ.S.d.to_module_map Φ.sig) (σ.B.tag_of (bounded_measurable_function.const l).op_b (bounded_measurable_function.const l).op_a 0)) :
    σ.S.d.to_module_map Φ.interleaved_element_construction = σ.B.tag_of (bounded_measurable_function.const l).op_b (bounded_measurable_function.const l).op_a 0 := by
  set γ : bounded_measurable_function (p := p) := .const l
  obtain ⟨n₁, -, -, e₁, k₁⟩ := σ.existence_of_gamma hl Φ
  obtain ⟨-, -, -, e₂, k₂⟩ := σ.global_map.existence_of_gamma (by rwa [measure_supported_on_interval_with_add_smul_inner_product_axioms.global_map_base_eq]) Ψ
  have flip : ∀ δ δ', σ.global_map.B.tag_of δ δ' 1 = σ.B.tag_of δ' δ 1 := fun δ δ' => by
    rw [measure_supported_on_interval_with_add_smul_inner_product_axioms.tag_of, measure_supported_on_interval_with_add_smul_inner_product_axioms.global_map_fiber_eq, measure_supported_on_interval_with_add_smul_inner_product_axioms.global_map_fiber_eq, swap_f_eq_h, swap_h_eq_f, add2_comm, measure_supported_on_interval_with_add_smul_inner_product_axioms.tag_of]
  have h₁ : inner_product_form (σ.S.d.to_module_map Ψ.interleaved_element_construction) (σ.B.tag_of γ.op_b γ.op_a 1) = 0 :=
    flip _ _ ▸ (is_orthogonal_family.tag_of (fun δ => k₂ δ 1 le_rfl) γ.op_a γ.op_b).2
  have h₂ : norm_from_origin (σ.B.tag_of γ.op_b γ.op_a 0) ^ 2 ≤
      inner_product_form (σ.S.d.to_module_map (σ.S.src.a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) Ψ.sig)) (σ.B.tag_of γ.op_b γ.op_a 0) := by
    rw [σ.S.d.iso_map_commutes_with_equiv, ← combined_component_index_relation, action_preserves_distance_shifted_map_pairing_identities, norm_preserving_map_preserves_norm, show σ.S.d.to_module_map Ψ.sig = _ from e₂, flip, dist_symm_normed_cone_structure, ← dist_self_eq_norm_sq]
    exact (zero_add _).ge.trans ((add_le_add_left ((dist_symm_normed_cone_structure _ _).trans h₁).ge _).trans (inner_add_le_right _ _ _))
  obtain ⟨k₃, h₃⟩ := (combined_component_orthogonal_family σ.B γ.op_b γ.op_a zero_ne_one).tag_of γ.op_a γ.op_b
  rw [e₁, dist_symm_normed_cone_structure (_ ⊞₂ _), (σ.B.mixed_pair_orthogonal _ _ 1).inner_add_le_right (is_orthogonal_family.tag_of (fun δ => k₁ δ 1 le_rfl) _ _).1 k₃, h₃, add_zero,
    dist_symm_normed_cone_structure _ (σ.S.d.to_module_map Φ.interleaved_element_construction)] at h
  refine norm_eq_of_inequality (le_of_eq ?_) (h₂.trans h)
  rw [equivariant_matroid_morphism.to_module_map, map_preserves_norm_probabilistic_independence_bounds_3, n₁, σ.square_relation_from_sigma (σ.scalar_multiple_compatible l), ← (σ.B.mixed_pair_orthogonal _ _ 0).F_variance_equals_norm,
    σ.B.squared_opaque_function_equals_half_measure σ.S.tgt.one]
theorem extension_existence_push_section {l : ℝ≥0} (hl : nonneg_measure_condition p σ.B.m l) :
    ∃ (T : partial_rref_form K (eventually_basis_fixing_subgroup p)) (E : Ext σ.S T) (Φ : approximation_structure_probabilistic_independence_bounds ((l • σ.X).le_map_bounded_linear_combination_extremality_3 E.i) 0), Φ.good_function_structure_probabilistic_independence_bounds E.i ∧
      T.d.to_module_map Φ.interleaved_element_construction = (σ.push E).B.tag_of (bounded_measurable_function.const l).op_b (bounded_measurable_function.const l).op_a 0 := by
  set γ : bounded_measurable_function (p := p) := .const l
  have keep := fun δ => (σ.B.Le_implies_mem δ γ).equiv_preserves_betweenness_with_vertices
  have hz : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (σ.B.invariant_extends_to_all_levels γ).V (σ.B.invariant_extends_to_all_levels γ).V' (σ.B.tag_of γ.op_b γ.op_a 0) := (σ.B.invariant_extends_to_all_levels γ).v_and_v_prime_orthogonal.mirror_add
    (by simpa only [galois_descent_heights.at_zero_is_e0] using (keep γ.op_b (0 : ZMod p)).2.1) (keep γ.op_a OnePoint.infty).2.2
  obtain ⟨T, E, Φ, Ψ, good, le⟩ := extension_existence_with_valuation_bound σ.S (σ.scalar_multiple_compatible l).eval_shift_hom _ hz
  obtain ⟨Φ', sig_preservation_result, h_phi_preserved⟩ := sig_preservation_under_eq (map_isometry_smul E.i l σ.X) Φ
  obtain ⟨ker_cod_restrict, h_disjoint_sum, -⟩ := sig_preservation_under_eq ((congrArg full_equivalence_data.global_map (map_isometry_smul E.i l σ.X)).trans (smul_bounded_linear_combination_extremality_2 l _)) Ψ
  have tag_of : (σ.push E).B.tag_of γ.op_b γ.op_a 0 = E.i'.to_module_map (σ.B.tag_of γ.op_b γ.op_a 0) := by
    rw [measure_supported_on_interval_with_add_smul_inner_product_axioms.tag_of, measure_supported_on_interval_with_add_smul_inner_product_axioms.map_fiber_eq, measure_supported_on_interval_with_add_smul_inner_product_axioms.map_fiber_eq]
    exact (isometry_preserves_addition_matroid_filtration_valuation _ _ _ _).symm
  refine ⟨T, E, Φ, good, h_phi_preserved ▸ (σ.push E).valuation_equality_under_bound_extension_data_boundedness (by rwa [measure_supported_on_interval_with_add_smul_inner_product_axioms.map_base_eq]) Φ' ker_cod_restrict ?_⟩
  rwa [tag_of, sig_preservation_result, h_disjoint_sum]
private theorem approximation_by_integral_element_gaussian_theta_transformations {l : ℝ≥0} (hl : 0 < l) {G γ} (h : σ.compatibility_condition_extension_data_boundedness G γ) {C : ℝ≥0} (hG : Le G (C • σ.X)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ∃ Y₁ Y₂, good_tuple_structure_growth_sequence_moments (l • σ.X) (ε • G) Y₁ ∧ good_tuple_structure_growth_sequence_moments (ε • G) Y₂ (l • σ.X) ∧
      σ.compatibility_condition_extension_data_boundedness Y₁ ((bounded_measurable_function.const l).add (γ.smul ε)) ∧ σ.compatibility_condition_extension_data_boundedness Y₂ ((bounded_measurable_function.const l).sub_bounded_measurable_valuations (γ.smul ε)) := by
  obtain ⟨R, hR⟩ := galois_descent_heights.uniform_bound_exists_multivariable_power_series_bounds γ
  have small : ∀ c : ℝ≥0, ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ε * c ≤ l := fun c =>
    (((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).eventually_le_const hl).filter_mono nhdsWithin_le_nhds
  filter_upwards [small C, small R] with ε h₁ h₂
  have cG : all_four_evals_vanish (ε • G) σ.X := by simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2] using h.compat.symm.smul ε 1
  have variable_in_iterated_poly_has_degree_one := (σ.scalar_multiple_compatible l).compat.symm
  have c := h.compat.smul l ε
  have h_perm_agreement : σ.S.d.perm_preserves_agreement_sets (ε • G) (σ.B.invariant_extends_to_all_levels (γ.smul ε)) := (h.eval_shift_hom.smul ε).congr ⟨rfl, rfl⟩
    ⟨(σ.B.smul ε γ _ fun _ => rfl).1.symm, (σ.B.smul ε γ _ fun _ => rfl).2.symm⟩
  have le := hG.smul ε
  rw [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2] at le
  obtain ⟨Y₂, s₂⟩ := le.trans (le_smul_mono σ.X h₁) c.symm
  exact ⟨_, Y₂, box_is_box_of c, s₂, ⟨((box_is_box_of c).Le_implies_mem variable_in_iterated_poly_has_degree_one cG).symm,
      (σ.scalar_multiple_compatible l).eval_shift_hom.finsum_x h_perm_agreement (box_is_box_of c) (σ.B.add _ _ _ fun _ => rfl)⟩, (s₂.triangle_mem_left_third cG variable_in_iterated_poly_has_degree_one).symm,
    h_perm_agreement.relation_sum_backward (σ.scalar_multiple_compatible l).eval_shift_hom s₂ (galois_descent_heights.lp_additive_on_sum σ.B fun μ hμ =>
      (add_tsub_cancel_of_le ((mul_le_mul_right (hR μ hμ) ε).trans h₂)).symm)⟩
theorem section_valuation_bound_from_relation {l : ℝ≥0} (hl : nonneg_measure_condition p σ.B.m l) {G γ} (h : σ.compatibility_condition_extension_data_boundedness G γ) {C : ℝ≥0} (hG : Le G (C • σ.X))
    {N : finite_strict_complete_distance.{0} K} {a' : group_action_on_matroid (eventually_basis_fixing_subgroup p) N} (i : group_compatible_matroid_morphism σ.S.src.a a') (Φ : approximation_structure_probabilistic_independence_bounds ((l • σ.X).le_map_bounded_linear_combination_extremality_3 i) 0) (hΦ : Φ.good_function_structure_probabilistic_independence_bounds i) :
    Φ.bounded_pairwise_condition (G.le_map_bounded_linear_combination_extremality_3 i) 0 := by
  have := σ.B.fin
  have hN : N.top_val = 1 := (submodule_invariant_field i.map_gen_x.tosubmodule_morphism).trans σ.S.src.one
  have c : all_four_evals_vanish (G.le_map_bounded_linear_combination_extremality_3 i) ((l • σ.X).le_map_bounded_linear_combination_extremality_3 i) :=
    (equiv_iff_alt i).2 (by simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2] using h.compat.symm.smul 1 l)
  have h₀ : difference_poly ((G.le_map_bounded_linear_combination_extremality_3 i).f 0) ((G.le_map_bounded_linear_combination_extremality_3 i).h 0) Φ.H₀ ≤ 0 := by
    refine nonpos_of_mul_nonpos_right (tendsto_ratio_implies_nonpositive (D := 4 * ((p + 1) * norm_from_origin ((G.le_map_bounded_linear_combination_extremality_3 i).f 0)) ^ 2)
      (derivative_of_integral_ratio_vanishes σ.B.m σ.B.supp hl γ) ?_) (show (0 : ℝ) < 2 * (p + 1) by positivity)
    filter_upwards [σ.approximation_by_integral_element_gaussian_theta_transformations hl.1 h hG] with ε ⟨Y₁, Y₂, s₁, s₂, h₁, h₂⟩
    have le := sum_of_squares_bound_orthogonal_family_cross_orthogonality hN (relation_preserved_under_index_map_orthogonal_family_cross_orthogonality s₁ i) (relation_preserved_under_index_map_orthogonal_family_cross_orthogonality s₂ i) (hΦ.2 Y₁) (hΦ.2 Y₂)
    rw [map_preserves_S_bounded_linear_combination_extremality σ.S.src.one, map_preserves_S_bounded_linear_combination_extremality σ.S.src.one, map_preserves_S_bounded_linear_combination_extremality σ.S.src.one, σ.square_relation_from_sigma h₁, σ.square_relation_from_sigma h₂, σ.square_relation_from_sigma (σ.scalar_multiple_compatible l),
      map_isometry_smul i ε, difference_poly, f, full_equivalence_data.h, smul_F_component, smul_H_component, bregman_smul_right, bregman_smul_right, norm_smul_normed_cone_structure] at le
    rw [difference_poly]
    linarith
  have hV : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (G.le_map_bounded_linear_combination_extremality_3 i).V (G.le_map_bounded_linear_combination_extremality_3 i).V' Φ.H₀ :=
    relation_at_H0_from c ((index_map_preserves_V_fields G i).1 ▸ hΦ.1 _) ((index_map_preserves_V_fields G i).2 ▸ hΦ.1 _)
  intro j hj
  interval_cases j
  · exact h₀
  · exact nonpositive_at (level_1_from_level_0_and_relation ((f_h_dependent _ 0).zeta_map_compl_le_sup (neg_nonpos.1 h₀)) hV)
  · exact nonpositive_at (level_2_relation_from c (hΦ.1 (G.f 2)) (hΦ.1 (G.h 2)))
end full_setup_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
