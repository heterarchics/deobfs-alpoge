module

public import Proofs.extension_data_compatibility
public import Proofs.approximate_map_existence
public import Proofs.ultrapower_limits
import Proofs.orthogonal_family_cross_orthogonality
import Proofs.galois_automorphism_functions

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open full_equivalence_data orthogonal_family_cross_orthogonality shifted_map_pairing_identities
private theorem tendsto_inv_succ_to_zero : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (hyperfilter ℕ) (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
theorem exists_ext_with_valuation_bound (S : partial_rref_form K (eventually_basis_fixing_subgroup p)) {X : full_equivalence_data S.src.a} {X' : full_equivalence_data S.tgt.a}
    (hX : S.d.perm_preserves_agreement_sets X X')
    (z : S.tgt.M.F) (hz : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate X'.V X'.V' z) :
    ∃ (T : partial_rref_form K (eventually_basis_fixing_subgroup p)) (E : Ext S T) (Φ : approximation_structure_probabilistic_independence_bounds (X.map_isometry_bounded_linear_combination_extremality_2 E.i) 0) (Ψ : approximation_structure_probabilistic_independence_bounds (X.map_isometry_bounded_linear_combination_extremality_2 E.i).dual_rep 0),
      Φ.good_function_structure_probabilistic_independence_bounds E.i ∧ fin_sum_inclusion (T.d.to_module_map (T.src.a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) Ψ.sig)) (E.i'.to_module_map z) ≤
        fin_sum_inclusion (T.d.to_module_map Φ.sig) (E.i'.to_module_map z) := by
  choose Φ Ψ pos var _ _ le using fun n : ℕ =>
    existence_approximate_map_for_distance S.src.one S.d hX z hz (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := exists_ultrafilter_extension (hyperfilter ℕ) S
  obtain ⟨Φ', -, ⟨h_approx_bound_5, hΦ⟩, -, hpos, h_homogeneous⟩ := approximation_structure_probabilistic_independence_bounds.existence_of_phi_good_function_structure E tendsto_inv_succ_to_zero Φ
  obtain ⟨ker_cod_restrict, -, ⟨prob_indep_bound_2, hΨ⟩, -⟩ := approximation_structure_probabilistic_independence_bounds.existence_of_phi_good_function_structure (E.lift_zmod_equidistribution_approximation (delta_i p)) tendsto_inv_succ_to_zero Ψ
  refine ⟨T, E.toExt, Φ', ?_⟩
  rw [← reindex_commutes_2]
  refine ⟨ker_cod_restrict, ⟨fun Z => hpos Z (pos · Z), fun Y => h_homogeneous Y (var · Y)⟩, ?_⟩
  have iterated_power_tower_bounded_height_finiteness : stewart_theorem_identity (hyperfilter ℕ) fun n => S.src.a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) (Ψ n).sig :=
    prob_indep_bound_2.ultraconvergent_congr fun n => finite_strict_complete_distance.isometry_preserves_norm_probabilistic_independence_bounds_3 _ _ _
  have lim : ∀ {x : ℕ → S.src.M.F}, stewart_theorem_identity (hyperfilter ℕ) x →
      Tendsto (fun n => fin_sum_inclusion (S.d.to_module_map (x n)) z) (hyperfilter ℕ)
        (𝓝 (fin_sum_inclusion (T.d.to_module_map (E.U.lim x)) (E.i'.to_module_map z))) :=
    fun hx => by
      rw [E.distance_commutes_with_ultrafilter_limit hx, E.extension_target_morphism_eval_is_limit]
      exact E.U'.binary_op_continuous (fun _ => S.tgt.one) (hx.ultraconvergent_congr fun n => inverse_isometry_preserves_probabilistic_independence_bounds_3 _ _) (stewart_theorem_identity.const z)
  have L := (lim iterated_power_tower_bounded_height_finiteness).sub tendsto_inv_succ_to_zero
  rw [sub_zero, ← E.ultra_limit_torsion_action_formula _ prob_indep_bound_2] at L
  erw [hΦ, hΨ]
  exact le_of_tendsto_of_tendsto' L (lim h_approx_bound_5) le
namespace full_setup_structure
variable (σ : full_setup_structure K p)
theorem valuation_submodule_mul_ineq {Y γ} (h : σ.compatibility_condition_extension_data_boundedness Y γ) : Y.S ^ 2 = γ.integral_quadratic_expression σ.B.m := by
  have hc : ∀ i k, all_four_evals_vanish (![Y, σ.X] i) (![Y, σ.X] k) := by
    simp [Fin.forall_fin_two, h.compat, h.compat.symm, full_equivalence_data.reflexive_bounded_linear_combination_extremality]
  choose Φ _ _ phi_from_scaled _ using fun n : ℕ =>
    existence_approximate_map_for_family σ.S.src.one ![Y, σ.X] hc 0 (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := exists_ultrafilter_extension (hyperfilter ℕ) σ.S
  obtain ⟨Φ', -, -, hK, -⟩ := approximation_structure_probabilistic_independence_bounds.existence_of_phi_good_function_structure E tendsto_inv_succ_to_zero Φ
  have sq := (σ.push E.toExt).s_squared_equals_gamma (h.push E.toExt) Φ' (hK σ.X (phi_from_scaled · 1) 2 le_rfl)
  rwa [S_invariant_under_isomorphism σ.S.src.one, hilbert_space_like_structure.map_base_eq] at sq
private theorem valuation_equality_implies_section_equality {l : ℝ≥0} (hl : nonneg_measure_condition p σ.B.m l) (Φ : approximation_structure_probabilistic_independence_bounds (l • σ.X) 0)
    (Ψ : approximation_structure_probabilistic_independence_bounds (l • σ.dual_rep.X) 0)
    (h : fin_sum_inclusion (σ.S.d.to_module_map (σ.S.src.a.to_module_map (swap_as_eventually_basis_fixing_element p 0 1) Ψ.sig))
        (σ.B.tag_of (bounded_measurable_function.const l).op_b (bounded_measurable_function.const l).op_a 0) ≤
      fin_sum_inclusion (σ.S.d.to_module_map Φ.sig) (σ.B.tag_of (bounded_measurable_function.const l).op_b (bounded_measurable_function.const l).op_a 0)) :
    σ.S.d.to_module_map Φ.reindex_family_via_equiv_structure_transfer_via_reindexing = σ.B.tag_of (bounded_measurable_function.const l).op_b (bounded_measurable_function.const l).op_a 0 := by
  obtain ⟨n1, -, -, h_sig_le_lam, ad_injective_via_dot_product⟩ := σ.exists_geodesic_segment hl Φ
  obtain ⟨-, -, -, h_bound_122, h_global_map⟩ := σ.dual_rep.exists_geodesic_segment (by simpa using hl) Ψ
  set γ := bounded_measurable_function.const (p := p) l
  have nat_poly_bound_growth_bound_predicates := combined_component_orthogonal_family σ.B γ.op_b γ.op_a zero_ne_one
  have finset_product_norm_ratio : σ.dual_rep.B.tag_of γ.op_a γ.op_b 1 = σ.B.tag_of γ.op_b γ.op_a 1 := by
    simp only [hilbert_space_like_structure.tag_of, hilbert_space_like_structure.commutes_with_basis_map_pairwise_distance_and_global_maps_2, f_eq_h_of_f, h_eq_f_of_h]
    exact op_commutativity _ _
  have e1 := (σ.B.swap_pairing_is_orthogonal γ.op_a γ.op_b 1).additive_pairing (is_orthogonal_family.tag_of (fun δ => ad_injective_via_dot_product δ 1 le_rfl) _ _).1
    (nat_poly_bound_growth_bound_predicates.tag_of _ _).1
  rw [← h_sig_le_lam, (nat_poly_bound_growth_bound_predicates.tag_of _ _).2, add_zero] at e1
  rw [equivariant_matroid_morphism.morphism_equivariance] at h
  change fin_sum_inclusion (σ.S.tgt.a.to_module_map _ (σ.dual_rep.S.d.to_module_map Ψ.sig)) _ ≤ _ at h
  rw [h_bound_122, finset_product_norm_ratio, complex_shift_existence, boundary_step_zero_eq_origin] at h
  refine norm_equality_from_bound (le_of_eq ?_) ?_
  · rw [equivariant_matroid_morphism.to_module_map, inverse_isometry_preserves_norm, n1, σ.valuation_submodule_mul_ineq (σ.scalar_compat_const l), ← σ.B.squared_value_equals_measure_half σ.S.tgt.one γ 0,
      hilbert_space_like_structure.norm_squared_equals_integral_of_difference, hilbert_space_like_structure.norm_squared_equals_integral_of_difference]
    congr 1
    ext
    ring
  · rw [hermitian_trace_form_symmetric, ← e1, hermitian_trace_form_symmetric]
    refine le_trans ?_ h
    rw [hermitian_trace_form_symmetric]
    refine le_trans (le_of_eq ?_) (additive_pairing _ _ _)
    rw [norm_sq_eq_sq_norm, ← sub_eq_iff_eq_add, sub_self, eq_comm, ← boundary_step_zero_eq_origin, action_preserves_distance_shifted_map_pairing_identities, hermitian_trace_form_symmetric, ← finset_product_norm_ratio]
    exact (is_orthogonal_family.tag_of (B := σ.dual_rep.B) (fun δ => h_global_map δ 1 le_rfl) _ _).2
theorem exists_extension_with_pushforward_section {l : ℝ≥0} (hl : nonneg_measure_condition p σ.B.m l) :
    ∃ (T : partial_rref_form K (eventually_basis_fixing_subgroup p)) (E : Ext σ.S T) (Φ : approximation_structure_probabilistic_independence_bounds ((l • σ.X).map_isometry_bounded_linear_combination_extremality_2 E.i) 0), Φ.good_function_structure_probabilistic_independence_bounds E.i ∧
      T.d.to_module_map Φ.reindex_family_via_equiv_structure_transfer_via_reindexing = (σ.push E).B.tag_of (bounded_measurable_function.const l).op_b (bounded_measurable_function.const l).op_a 0 := by
  set γ := bounded_measurable_function.const (p := p) l
  have hc := fun δ => (σ.B.sub_right_in δ γ).congr ⟨rfl, rfl⟩ (σ.B.const_smul_eqv l)
  obtain ⟨T, E, Φ, Ψ, good, le⟩ := exists_ext_with_valuation_bound σ.S (σ.eval_shift_hom.smul l) (σ.B.tag_of γ.op_b γ.op_a 0)
    ((l • σ.X').V_V_prime_orthogonal.between_add_closed
      (by simpa [one_point_to_finsupp, full_equivalence_data.f] using ((hc γ.op_b).equivalent_pair_V_orthogonality (0 : ZMod p)).2.1)
      ((hc γ.op_a).equivalent_pair_V_orthogonality OnePoint.infty).2.2)
  obtain ⟨Φ₁, s₁, b₁⟩ := transport_eq (map_isometry_smul E.i l σ.X) Φ
  obtain ⟨Ψ₁, s₂, -⟩ :=
    transport_eq ((congrArg full_equivalence_data.dual_rep (map_isometry_smul E.i l σ.X)).trans (smul_commutes l _)) Ψ
  have tag_of : (σ.push E).B.tag_of γ.op_b γ.op_a 0 = E.i'.to_module_map (σ.B.tag_of γ.op_b γ.op_a 0) := by
    rw [hilbert_space_like_structure.tag_of, hilbert_space_like_structure.tag_of, hilbert_space_like_structure.map_fiber_eq, hilbert_space_like_structure.map_fiber_eq]
    exact (map_preserves_addition_matroid_filtration_valuation _ _ _ _).symm
  refine ⟨T, E, Φ, good, ?_⟩
  rw [← b₁]
  exact (σ.push E).valuation_equality_implies_section_equality (by simpa using hl) Φ₁ Ψ₁ (by rw [s₁, s₂, tag_of]; exact le)
private theorem approximation_by_reals {l : ℝ≥0} (hl : 0 < l) {G γ} (h : σ.compatibility_condition_extension_data_boundedness G γ) {C : ℝ≥0}
    (hG : Le G (C • σ.X)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ∃ Y₁ Y₂, structured_height_bound (l • σ.X) (ε • G) Y₁ ∧ structured_height_bound (ε • G) Y₂ (l • σ.X) ∧
      σ.compatibility_condition_extension_data_boundedness Y₁ ((bounded_measurable_function.const l).add (γ.smul ε)) ∧ σ.compatibility_condition_extension_data_boundedness Y₂ ((bounded_measurable_function.const l).sub_bounded_measurable_valuations (γ.smul ε)) := by
  obtain ⟨R, hR⟩ := galois_descent_heights.inverse_error_bounded γ
  filter_upwards [nhdsWithin_le_nhds
    (((show Continuous fun ε : ℝ≥0 => ε * (C + R) by fun_prop).tendsto' 0 0 (zero_mul _)).eventually
      (gt_mem_nhds hl))] with ε hε
  have hX := (σ.scalar_compat_const l).compat.symm
  have hG' : all_four_evals_vanish (ε • G) σ.X := by simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] using h.compat.symm.smul ε 1
  have hc := h.compat.smul l ε
  have cG : σ.S.d.perm_preserves_agreement_sets (ε • G) (σ.B.is_orthogonal_to_span_generalized (γ.smul ε)) := by
    have e := σ.B.smul ε γ (γ.smul ε) fun _ => rfl
    exact (h.eval_shift_hom.smul ε).congr ⟨rfl, rfl⟩ ⟨e.1.symm, e.2.symm⟩
  have h_eps_mul_le := (mul_le_mul_of_nonneg_left le_self_add zero_le').trans hε.le
  obtain ⟨Y₂, h_map_im_eq⟩ :=
    (hG.smul ε).trans (by rw [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3]; exact full_equivalence_data.smul_le_mono σ.X h_eps_mul_le) hc.symm
  refine ⟨_, Y₂, box_is_box_of hc, h_map_im_eq, ⟨((box_is_box_of hc).sub_right_in hX hG').symm, ?_⟩,
    ⟨(h_map_im_eq.sub_left_in hG' hX).symm, ?_⟩⟩
  · exact (σ.scalar_compat_const l).eval_shift_hom.height_sum_le_bounded_arithmetic_instances_3 cG (box_is_box_of hc) (σ.B.add _ _ _ fun _ => rfl)
  · exact cG.weight_dot_eq_quadratic (σ.scalar_compat_const l).eval_shift_hom h_map_im_eq (σ.B.additive_on_support fun μ hμ => (add_tsub_cancel_of_le
    ((mul_le_mul_of_nonneg_left ((hR μ hμ).trans le_add_self) zero_le').trans hε.le)).symm)
theorem section_valuation_bound_at_G {l : ℝ≥0} (hl : nonneg_measure_condition p σ.B.m l) {G γ} (h : σ.compatibility_condition_extension_data_boundedness G γ) {C : ℝ≥0}
    (hG : Le G (C • σ.X)) {N : finite_strict_complete_distance.{0} K} {a' : group_action_on_matroid (eventually_basis_fixing_subgroup p) N} (i : equivariant_morphism_structure σ.S.src.a a')
    (Φ : approximation_structure_probabilistic_independence_bounds ((l • σ.X).map_isometry_bounded_linear_combination_extremality_2 i) 0) (hΦ : Φ.good_function_structure_probabilistic_independence_bounds i) :
    Φ.bounded_pairwise_condition (G.map_isometry_bounded_linear_combination_extremality_2 i) 0 := by
  have hN : N.lift_sum_formula = 1 := (isometry_preserves_probabilistic_independence_bounds_2 i.map_gen_x.tochain_transfer_class).trans σ.S.src.one
  have hc : all_four_evals_vanish (G.map_isometry_bounded_linear_combination_extremality_2 i) ((l • σ.X).map_isometry_bounded_linear_combination_extremality_2 i) :=
    (equiv_iff_alt i).2 (by simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] using h.compat.symm.smul 1 l)
  have := σ.B.fin
  have c0 : 2 * ((p : ℝ) + 1) * codimension_irreducible_component_dimension_3 ((G.map_isometry_bounded_linear_combination_extremality_2 i).f 0) ((G.map_isometry_bounded_linear_combination_extremality_2 i).h 0) Φ.H₀ ≤ 0 := by
    refine nonpositive_limit_coefficient (D := 4 * ((p + 1) * p_adic_norm_formula ((G.map_isometry_bounded_linear_combination_extremality_2 i).f 0)) ^ 2)
      (derivative_tendsto_zero_measure σ.B.m σ.B.supp hl γ) ?_
    filter_upwards [σ.approximation_by_reals hl.1 h hG] with ε ⟨Y₁, Y₂, s₁, s₂, h₁, h₂⟩
    have b := squared_distance_bound_orthogonal_family_cross_orthogonality hN (dual_pair_indexed s₁ i) (dual_pair_indexed s₂ i) (hΦ.2 Y₁) (hΦ.2 Y₂)
    rw [S_invariant_under_isomorphism σ.S.src.one, S_invariant_under_isomorphism σ.S.src.one, S_invariant_under_isomorphism σ.S.src.one, σ.valuation_submodule_mul_ineq h₁, σ.valuation_submodule_mul_ineq h₂,
      σ.valuation_submodule_mul_ineq (σ.scalar_compat_const l), map_isometry_smul i ε G, codimension_irreducible_component_dimension_3, full_equivalence_data.f, full_equivalence_data.h, smul_F_component, smul_H_component,
      inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, norm_smul_nnreal] at b
    rw [codimension_irreducible_component_dimension_3, full_equivalence_data.f, full_equivalence_data.h]
    nlinarith [b]
  have zero := nonpos_of_mul_nonpos_right c0 (by positivity)
  have h2 := graph_property_at_two hc (hΦ.1 (G.f 2)) (hΦ.1 (G.h 2))
  have hV := relation_at_vertices hc (by rw [(indexed_component_V G i).1]; exact hΦ.1 G.V)
    (by rw [(indexed_component_V G i).2]; exact hΦ.1 G.V')
  have o := dual_pair_predicate_holds (G.map_isometry_bounded_linear_combination_extremality_2 i) 0
  have h1 :=
    level_one_from_level_zero ((o.bilinear_form_tau_equivalence _).2 (le_antisymm (o.determinant_increases_distance _) (by rw [codimension_irreducible_component_dimension_3] at zero; linarith))) hV
  intro j hj
  interval_cases j
  · exact zero
  · exact nonpositive_at_level h1
  · exact nonpositive_at_level h2
end full_setup_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
