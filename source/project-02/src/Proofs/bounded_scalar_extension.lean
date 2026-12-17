module

public import Proofs.valuation_bound_extension
public import Proofs.probabilistic_filtration
import Proofs.spectral_sum_isometry
import Proofs.cocycle_cup_product_vanishing
import Proofs.fixed_point_construction
import Proofs.quadratic_form_stabilizer
import Proofs.equivariant_extension_compat

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open full_equivalence_data
namespace full_setup_structure
variable (σ : full_setup_structure K p)
def bounded_by_scalar (G : full_equivalence_data σ.S.src.a) : Prop := ∃ (γ : bounded_measurable_function (p := p)) (C : ℝ≥0), σ.compatibility_condition_extension_data_boundedness G γ ∧ Le G (C • σ.X)
theorem reference_element_is_bounded : σ.bounded_by_scalar σ.X :=
  ⟨.const 1, 1, by simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2] using σ.nonscalar_mult_preserves_span 1, by rw [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2]; exact Le.id_2 _⟩
theorem bounded_by_scalar.push {σ : full_setup_structure K p} {G} (h : σ.bounded_by_scalar G) {T} (E : Ext σ.S T) : (σ.push E).bounded_by_scalar (G.le_map_bounded_linear_combination_extremality_3 E.i) :=
  let ⟨γ, C, map_6, le⟩ := h
  ⟨γ, C, map_6.push E, map_isometry_smul E.i C σ.X ▸ le.le_map_bounded_linear_combination_extremality_3 E.i⟩
theorem bounded_by_scalar.global_map {σ : full_setup_structure K p} {G} (h : σ.bounded_by_scalar G) : σ.global_map.bounded_by_scalar G.global_map :=
  let ⟨γ, C, map_6, le⟩ := h
  ⟨γ, C, map_6.global_map, smul_bounded_linear_combination_extremality_2 C σ.X ▸ le.global_map⟩
omit [IsAlgClosed K] in
private theorem bounded_by_scalar.Le_implies_mem {σ : full_setup_structure K p} {G} (h : σ.bounded_by_scalar G) : all_four_evals_vanish σ.X G :=
  let ⟨_, _, map_6, _⟩ := h
  map_6.compat
private theorem existence_of_extension_with_bounded_functional {l : ℝ≥0} (hl : nonneg_measure_condition p σ.B.m l) :
    ∃ (T : partial_rref_form K (eventually_basis_fixing_subgroup p)) (E : Ext σ.S T) (Φ : approximation_structure_probabilistic_independence_bounds (l • σ.X.le_map_bounded_linear_combination_extremality_3 E.i) 0), Φ.good_function_structure_probabilistic_independence_bounds E.i ∧
      T.d.to_module_map Φ.interleaved_element_construction = (σ.push E).B.tag_of (bounded_measurable_function.const l).op_b (bounded_measurable_function.const l).op_a 0 ∧
      ∀ G, σ.bounded_by_scalar G → Φ.bounded_pairwise_condition (G.le_map_bounded_linear_combination_extremality_3 E.i) 0 := by
  obtain ⟨T, E, Φ, good, tag_of⟩ := σ.extension_existence_push_section hl
  refine ⟨T, E, ?_⟩
  rw [← map_isometry_smul]
  exact ⟨Φ, good, tag_of, fun G ⟨_, _, map_6, le⟩ => σ.section_valuation_bound_from_relation hl map_6 le E.i Φ good⟩
theorem existence_of_extension_with_invariant_vector {l : ℝ≥0} (hl : nonneg_measure_condition p σ.B.m l) :
    ∃ (T : partial_rref_form K (eventually_basis_fixing_subgroup p)) (E : Ext σ.S T) (u : T.src.M.F),
      T.d.to_module_map u = (σ.push E).B.tag_of (bounded_measurable_function.const l).op_a (bounded_measurable_function.const l).op_b 0 ∧
      (∀ g, T.src.a.to_module_map (reindex_hom_x p nat_succ_embedding g) u = u) ∧ (σ.X.le_map_bounded_linear_combination_extremality_3 E.i).pairwise_condition_abbreviation 0 u ∧
      (∀ G, σ.bounded_by_scalar G → (G.le_map_bounded_linear_combination_extremality_3 E.i).pairwise_condition_abbreviation 1 u) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, dual_eval_map p 2 v = 0 → is_nonzero_vanishing_eventually p ψ → ψ v ≠ 0 → step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (E.i.hom.app Unit A)) u := by
  obtain ⟨T, E, Φ, good, tag_of, eval_with_bound⟩ := σ.global_map.existence_of_extension_with_bounded_functional (l := l) (by rwa [measure_supported_on_interval_with_add_smul_inner_product_axioms.global_map_base_eq])
  have f_eq : ∀ (G : full_equivalence_data σ.S.src.a) i, (G.global_map.le_map_bounded_linear_combination_extremality_3 E.i).f i = (G.le_map_bounded_linear_combination_extremality_3 E.ext_comp_swap.i).h i :=
    fun G i => congrArg E.i.to_module_map (G.swap_f_eq_h i)
  have h_eq : ∀ (G : full_equivalence_data σ.S.src.a) i, (G.global_map.le_map_bounded_linear_combination_extremality_3 E.i).h i = (G.le_map_bounded_linear_combination_extremality_3 E.ext_comp_swap.i).f i :=
    fun G i => congrArg E.i.to_module_map (G.swap_h_eq_f i)
  refine ⟨T.residue_map_abbrev (power_ring_hom p), E.ext_comp_swap, Φ.interleaved_element_construction, ?_, fun g => ?_, ?_, fun G hG => ?_, fun A hA => ?_⟩
  · refine tag_of.trans ((add2_comm _ _).trans ?_)
    simp only [measure_supported_on_interval_with_add_smul_inner_product_axioms.tag_of, measure_supported_on_interval_with_add_smul_inner_product_axioms.map_fiber_eq, measure_supported_on_interval_with_add_smul_inner_product_axioms.global_map_fiber_eq]
    exact congrArg₂ _ (congrArg E.i'.to_module_map (swap_h_eq_f _ 0)) (congrArg E.i'.to_module_map (swap_f_eq_h _ 0))
  · exact (congrArg (T.src.a.to_module_map · Φ.interleaved_element_construction) (galois_action_compat_embedding nat_succ_embedding g)).trans (Φ.group_action_fixes _)
  · have o := shifted_map_pairing_identities.f_h_dependent (σ.X.global_map.le_map_bounded_linear_combination_extremality_3 E.i) 0
    have h := o.mirror_add (approximation_structure_probabilistic_independence_bounds.bounded_pairwise_condition.coefficients_vanish_at_b Φ (eval_with_bound _ σ.reference_element_is_bounded.global_map)).1
      (o.mirror_smul_x (o.mirror_smul_x o.mirror_point_n_prime l) (((p : ℝ≥0) + 1) / 2))
    rw [pairwise_condition_abbreviation, ← f_eq, ← h_eq]
    exact h.symm
  · have hc : all_four_evals_vanish (l • σ.X.global_map.le_map_bounded_linear_combination_extremality_3 E.i) (G.global_map.le_map_bounded_linear_combination_extremality_3 E.i) := by
      simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2] using ((equiv_iff_alt E.i).2 hG.global_map.Le_implies_mem).smul l 1
    rw [pairwise_condition_abbreviation, ← f_eq, ← h_eq]
    exact (Φ.successor_coefficients_vanish hc (eval_with_bound _ hG.global_map 2 le_rfl) 0).2.symm
  · have h := extension_compatibility.cup_product_with_phi_nonneg Φ good (z := step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule A) ?_ fun v frame_derivative_formula h₂ => ?_
    · rwa [group_compatible_matroid_morphism.to_module_map, isometry_commutes_with_inclusion] at h
    · rw [full_equivalence_data.h, smul_H_component, bregman_smul_right, map_isometry_H, group_compatible_matroid_morphism.to_module_map, group_compatible_matroid_morphism.to_module_map, preserves_distance_matroid_filtration_valuation, ← full_equivalence_data.h, swap_h_eq_f,
        (extension_compatibility.cup_product_vanishing_on_kernel_pair σ.X hA (basis_ne_zero_x 0) (by simp)).1, mul_zero]
    · rw [smul_F_component, bregman_smul_right, map_isometry_F, group_compatible_matroid_morphism.to_module_map, group_compatible_matroid_morphism.to_module_map, preserves_distance_matroid_filtration_valuation, swap_F_eq, (extension_compatibility.cup_product_vanishing_on_kernel_pair σ.X hA frame_derivative_formula h₂).2,
        mul_zero]
theorem exists_modular_inverse_of_two {l : ℝ≥0} (hl : nonneg_measure_condition p σ.B.m l) :
    ∃ (T : partial_rref_form K (eventually_basis_fixing_subgroup p)) (E : Ext σ.S T) (Q : single_map_equivalence_data T.src.a),
      (∀ v ≠ 0, T.d.to_module_map (Q.F v) = ((σ.push E).B.invariant_extends_to_all_levels (bounded_measurable_function.const l).ceil_power_op).F v) ∧
      (p ^ 2 + 1) * norm_from_origin (Q.F (e p 0)) ^ 2 ≤ norm_at_infty (fun s => Q.F (one_point_to_finsupp s)) ^ 2 ∧
      (∀ G, σ.bounded_by_scalar G → Q.bounded_pairwise_condition (G.le_map_bounded_linear_combination_extremality_3 E.i)) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, dual_eval_map p 1 v = 0 → is_nonzero_vanishing_eventually p ψ → ψ v ≠ 0 → step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (E.i.hom.app Unit A)) (Q.F (e p 0)) := by
  obtain ⟨T₀, ⟨sh⟩⟩ := existence_shifted_curve nat_succ_embedding σ.S
  obtain ⟨T₁, E₁, u, geometric_sum_def, fixed, kX, ideal_restriction, pos⟩ := (σ.push sh.E).existence_of_extension_with_invariant_vector (l := l) (by rwa [measure_supported_on_interval_with_add_smul_inner_product_axioms.map_base_eq])
  obtain ⟨T₂, E₂, Φ, good, interleaved_element_construction, eval_with_bound⟩ := ((σ.push sh.E).push E₁).existence_of_extension_with_bounded_functional (l := l)
    (by rwa [measure_supported_on_interval_with_add_smul_inner_product_axioms.map_base_eq, measure_supported_on_interval_with_add_smul_inner_product_axioms.map_base_eq])
  have link : extension_compatibility.canonical_submodule_pair (((σ.push sh.E).push E₁).push E₂) l Φ (E₂.i.to_module_map u) := by
    refine ⟨by rwa [measure_supported_on_interval_with_add_smul_inner_product_axioms.map_base_eq, measure_supported_on_interval_with_add_smul_inner_product_axioms.map_base_eq, measure_supported_on_interval_with_add_smul_inner_product_axioms.map_base_eq], interleaved_element_construction, ?_, fun g => ?_,
      (isometry_preserves_ternary_relation_iff _ _).2 kX⟩
    · refine (E₂.comm u).trans ((congrArg _ geometric_sum_def).trans ((isometry_preserves_addition_matroid_filtration_valuation _ _ _ _).trans ?_))
      simp only [measure_supported_on_interval_with_add_smul_inner_product_axioms.tag_of, measure_supported_on_interval_with_add_smul_inner_product_axioms.map_fiber_eq]
      rfl
    · exact (E₂.i.iso_map_commutes_with_equiv _ u).symm.trans (congrArg _ (fixed g))
  obtain ⟨T, E₃, Q, line, star, hG, hz⟩ := link.exists_modular_inverse_of_two
  refine ⟨T, (sh.E'.trans ((E₁.trans E₂).residue_map_abbrev _)).trans E₃, Q, fun v frame_derivative_formula => ?_, star, fun G coeff_mem_K_tau => ?_,
    fun A hA => ?_⟩
  · rw [line v frame_derivative_formula]
    simp only [measure_supported_on_interval_with_add_smul_inner_product_axioms.map_fiber_eq]
    exact congrArg (fun x => E₃.i'.to_module_map (E₂.i'.to_module_map (E₁.i'.to_module_map x))) ((sh.target_equiv_via_embedding _).F frame_derivative_formula).symm
  · have coeff_mem_push := (coeff_mem_K_tau.push sh.E).push E₁
    have h := hG _ (coeff_mem_push.push E₂).Le_implies_mem (eval_with_bound _ coeff_mem_push) ((isometry_preserves_ternary_relation_iff _ _).2 (ideal_restriction _ (coeff_mem_K_tau.push sh.E)))
    let j (x : T₀.src.M.F) : T.src.M.F := E₃.i.to_module_map (E₂.i.to_module_map (E₁.i.to_module_map x))
    have move (z) : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (j ((G.le_map_bounded_linear_combination_extremality_3 sh.E'.i).f 0)) (j ((G.le_map_bounded_linear_combination_extremality_3 sh.E'.i).h 0)) z =
        step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (j (((G.le_map_bounded_linear_combination_extremality_3 sh.E.i).residue_map_abbrev nat_succ_embedding).f 0)) (j (((G.le_map_bounded_linear_combination_extremality_3 sh.E.i).residue_map_abbrev nat_succ_embedding).h 0)) z := by
      rw [(sh.box_eqv G).1, (sh.box_eqv G).2]
    exact ⟨(move _).mpr h.1, (move _).mpr h.2⟩
  · have hA₀ := sh.mem_map_sub σ.X 1 A hA
    set A₀ := sh.E'.i.hom.app Unit A
    have zero := fun v frame_derivative_formula h₂ => extension_compatibility.cup_product_vanishing_on_kernel_pair (σ.X.le_map_bounded_linear_combination_extremality_3 sh.E.i) hA₀ (v := v) frame_derivative_formula h₂
    have hF : ∀ v ≠ 0, dual_eval_map p 2 v = 0 → inner_product_form (E₂.i.to_module_map (E₁.i.to_module_map (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule A₀)))
        ((l • ((σ.X.le_map_bounded_linear_combination_extremality_3 sh.E.i).le_map_bounded_linear_combination_extremality_3 E₁.i).le_map_bounded_linear_combination_extremality_3 E₂.i).F v) = 0 := fun v frame_derivative_formula h₂ => by
      rw [smul_F_component, bregman_smul_right, map_isometry_F, map_isometry_F]
      simp only [group_compatible_matroid_morphism.to_module_map, preserves_distance_matroid_filtration_valuation]
      rw [(zero v frame_derivative_formula h₂).1, mul_zero]
    have hH : inner_product_form (E₂.i.to_module_map (E₁.i.to_module_map (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule A₀))) ((l • ((σ.X.le_map_bounded_linear_combination_extremality_3 sh.E.i).le_map_bounded_linear_combination_extremality_3 E₁.i).le_map_bounded_linear_combination_extremality_3 E₂.i).h 0) = 0 := by
      rw [full_equivalence_data.h, smul_H_component, bregman_smul_right, map_isometry_H, map_isometry_H]
      simp only [group_compatible_matroid_morphism.to_module_map, preserves_distance_matroid_filtration_valuation]
      rw [← pairing_basis_elem, (zero _ (basis_ne_zero_x 0) (by simp)).2, mul_zero]
    have h := hz _ (hF _ (basis_ne_zero_x 0) (by simp)) hH (extension_compatibility.cup_product_with_cyclotomic_element_nonneg Φ good hH hF zero_ne_one) (extension_compatibility.cup_product_with_phi_nonneg Φ good hH hF)
      ((pos A₀ hA₀).trans_eq ((preserves_distance_matroid_filtration_valuation _ _ _ _).trans (congrArg (inner_product_form · u) (isometry_commutes_with_inclusion _ _ A₀))).symm)
    simp only [group_compatible_matroid_morphism.to_module_map, isometry_commutes_with_inclusion] at h
    exact h
theorem existence_of_extension_with_bounded_element {l : ℝ≥0} (hl : nonneg_measure_condition p σ.B.m l) :
    ∃ (T : partial_rref_form K (eventually_basis_fixing_subgroup p)) (E : Ext σ.S T) (P : full_equivalence_data T.src.a), (σ.push E).compatibility_condition_extension_data_boundedness P (bounded_measurable_function.const l).ceil_power_op ∧
      good_pair_structure_bounded_linear_combination_extremality (l • σ.X.le_map_bounded_linear_combination_extremality_3 E.i) P ∧ ∀ G, σ.bounded_by_scalar G → all_four_evals_vanish (G.le_map_bounded_linear_combination_extremality_3 E.i) P := by
  set c : bounded_measurable_function (p := p) := (bounded_measurable_function.const l).ceil_power_op
  obtain ⟨T₁, E₁, R, h_modular_inv, -, h_modular_inverse_2, -⟩ := σ.global_map.exists_modular_inverse_of_two (l := l) (by rwa [measure_supported_on_interval_with_add_smul_inner_product_axioms.global_map_base_eq])
  obtain ⟨T, E₂, Q, h_modular_inverse, star, h_modular_inverse_3, pos⟩ := (σ.push E₁.ext_comp_swap).exists_modular_inverse_of_two (l := l) (by rwa [measure_supported_on_interval_with_add_smul_inner_product_axioms.map_base_eq])
  obtain ⟨Q', hQ'⟩ := extension_compatibility.exists_equiv_quadratic_form R E₂.i.ext_comp_swap
  set τ := σ.push (E₁.ext_comp_swap.trans E₂)
  have invariant_extends_to_all_levels : τ.B.invariant_extends_to_all_levels c = ((σ.B.invariant_extends_to_all_levels c).le_map_bounded_linear_combination_extremality_3 E₁.ext_comp_swap.i').le_map_bounded_linear_combination_extremality_3 E₂.i' := (extension_compatibility.push_is_over σ _).invariant_extends_to_all_levels c
  have h_module_map_eq : T.d.to_module_map (Q.F (e p 0)) = (τ.B.invariant_extends_to_all_levels c).f 0 := by
    rw [h_modular_inverse _ (basis_ne_zero_x 0), invariant_extends_to_all_levels]
    simp only [measure_supported_on_interval_with_add_smul_inner_product_axioms.map_fiber_eq]
    rfl
  have h_module_map_eq_2 : ∀ i, T.d.to_module_map (Q'.F (e p i)) = (τ.B.invariant_extends_to_all_levels c).h i := fun i => by
    refine (congrArg _ (hQ' _)).trans ((E₂.comm _).trans ((congrArg _ (h_modular_inv _ (basis_ne_zero_x i))).trans ?_))
    simp only [invariant_extends_to_all_levels, measure_supported_on_interval_with_add_smul_inner_product_axioms.map_fiber_eq, measure_supported_on_interval_with_add_smul_inner_product_axioms.global_map_fiber_eq]
    exact congrArg (fun x => E₂.i'.to_module_map (E₁.i'.to_module_map x)) (swap_f_eq_h _ i)
  have h_pairwise_cond : ∀ G, σ.bounded_by_scalar G → ∀ i ≤ 1, (G.le_map_bounded_linear_combination_extremality_3 E₁.ext_comp_swap.i).pairwise_condition_abbreviation 0 (R.F (e p i)) := fun G hG i hi => by
    have h := h_modular_inverse_2 _ hG.global_map
    rw [single_map_equivalence_data.bounded_pairwise_condition, pairwise_condition_abbreviation, pairwise_condition_abbreviation, f, full_equivalence_data.h, map_isometry_F, map_isometry_H, ← f, ← full_equivalence_data.h, swap_f_eq_h, swap_h_eq_f] at h
    interval_cases i
    exacts [h.1.symm, h.2.symm]
  have H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (Q.F (e p 0)) (Q'.F (e p 0)) :=
    orthogonality_preserved_by_partial_spectral_sum T.d.tosubmodule_morphism (x := Q.F _) (y := Q'.F _)
      ((congrArg₂ step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair h_module_map_eq (h_module_map_eq_2 0)).mpr (τ.B.invariant_extends_to_all_levels c).H_dominates_image)
  have greedy_orthogonal_outside : inner_product_form (Q.F (e p 0)) (Q'.F (e p 1)) = 0 := by
    refine le_antisymm ((distance_increases_under_map_probabilistic_independence_bounds T.d.tosubmodule_morphism _ _).trans_eq ?_) ?_
    · exact (congrArg₂ inner_product_form h_module_map_eq (h_module_map_eq_2 1)).trans (τ.B.invariant_extends_to_all_levels c).inner_product_zero_2
    · rw [dist_symm_normed_cone_structure, hQ']
      exact extension_compatibility.nonneg_from_step_nonneg Q.mean fun t => pos ((R.F (e p 1)).step t) fun v ψ frame_derivative_formula hψ h =>
        extension_compatibility.fixed_point_under_stabilizer _ (extension_compatibility.comp_action_fixes_generator R) (h_pairwise_cond _ σ.reference_element_is_bounded 1 le_rfl) frame_derivative_formula hψ h t
  obtain ⟨P, hF, hH⟩ := extension_existence_bounded_linear_combination_extremality Q Q' H_dominates_image greedy_orthogonal_outside
  have hh : ∀ i, P.h i = Q'.F (e p i) := fun i => by rw [full_equivalence_data.h, hH _ (dual_basis_finite_support i), inverse_of_pairing_basis]
  have compat : ∀ G, σ.bounded_by_scalar G → all_four_evals_vanish (G.le_map_bounded_linear_combination_extremality_3 (E₁.ext_comp_swap.trans E₂).i) P := fun G hG => by
    refine (from_components (fun i => hF _) hh (h_modular_inverse_3 _ (hG.push E₁.ext_comp_swap)) ?_).symm
    rw [single_map_equivalence_data.bounded_pairwise_condition, pairwise_condition_abbreviation, pairwise_condition_abbreviation, swap_f_eq_h, swap_h_eq_f, hQ', hQ']
    exact ⟨((isometry_preserves_ternary_relation_iff _ _).2 (h_pairwise_cond G hG 0 zero_le_one)).symm, ((isometry_preserves_ternary_relation_iff _ _).2 (h_pairwise_cond G hG 1 le_rfl)).symm⟩
  have map_6 : τ.compatibility_condition_extension_data_boundedness P c := ⟨compat _ σ.reference_element_is_bounded, by rw [← h_module_map_eq, f, hF], by rw [← h_module_map_eq_2, hh]⟩
  refine ⟨T, E₁.ext_comp_swap.trans E₂, P, map_6, extension_compatibility.coprime_transfer_via_extension (τ.nonscalar_mult_preserves_span l) map_6 ?_ ?_ (τ.B.boundary_distance_is_polynomial_function T.tgt.one _), compat⟩
  · simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2] using map_6.compat.smul l 1
  · refine norm_bound_implies_property T.src.one ?_
    simpa only [root_element, compose_with_map, f, hF, norm_at_infty] using star
omit [IsAlgClosed K] in
private theorem bounded_by_scalar.over {σ τ : full_setup_structure K p} {E : Ext σ.S τ.S} (o : extension_compatibility.Over σ τ E) {G} (h : σ.bounded_by_scalar G) :
    τ.bounded_by_scalar (G.le_map_bounded_linear_combination_extremality_3 E.i) :=
  let ⟨γ, C, map_6, le⟩ := h
  ⟨γ, C, o.map_6 map_6, o.X ▸ map_isometry_smul E.i C σ.X ▸ le.le_map_bounded_linear_combination_extremality_3 E.i⟩
private theorem exists_infinite_chain_with_bounds (l : ℕ → ℝ≥0) (hl : ∀ n, nonneg_measure_condition p σ.B.m (l n)) :
    ∃ (s : ℕ → full_setup_structure K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S) (P : ∀ n, full_equivalence_data (s (n + 1)).S.src.a),
      s 0 = σ ∧ ∀ n, extension_compatibility.Over (s n) (s (n + 1)) (E n) ∧ (s (n + 1)).compatibility_condition_extension_data_boundedness (P n) (bounded_measurable_function.const (l n)).ceil_power_op ∧
        good_pair_structure_bounded_linear_combination_extremality (l n • (s (n + 1)).X) (P n) ∧ ∀ G, (s n).bounded_by_scalar G → all_four_evals_vanish (G.le_map_bounded_linear_combination_extremality_3 (E n).i) (P n) := by
  choose T E P hP using fun (n : ℕ) (τ : {τ : full_setup_structure K p // τ.B.m = σ.B.m}) => τ.1.existence_of_extension_with_bounded_element (τ.2 ▸ hl n)
  let s : ℕ → {τ : full_setup_structure K p // τ.B.m = σ.B.m} :=
    Nat.rec ⟨σ, rfl⟩ fun n τ => ⟨τ.1.push (E n τ), (τ.1.B.map_base_eq τ.1.S.tgt.one _).trans τ.2⟩
  exact ⟨fun n => (s n).1, fun n => E n (s n), fun n => P n (s n), rfl, fun n => ⟨extension_compatibility.push_is_over _ _, hP n (s n)⟩⟩
private theorem exists_single_extension_with_compatible_points (l : ℕ → ℝ≥0) (hl : ∀ n, nonneg_measure_condition p σ.B.m (l n)) :
    ∃ (Ω : full_setup_structure K p) (E : Ext σ.S Ω.S) (P : ℕ → full_equivalence_data Ω.S.src.a), extension_compatibility.Over σ Ω E ∧
      (∀ n, Ω.compatibility_condition_extension_data_boundedness (P n) (bounded_measurable_function.const (l n)).ceil_power_op ∧ good_pair_structure_bounded_linear_combination_extremality (l n • Ω.X) (P n)) ∧ ∀ m n, all_four_evals_vanish (P m) (P n) := by
  obtain ⟨s, E, P, rfl, h⟩ := σ.exists_infinite_chain_with_bounds l hl
  obtain ⟨Ω, L, lim, comm⟩ := extension_compatibility.direct_limit_of_over_sequence s E fun n => (h n).1
  have coeff_mem_K_tau : ∀ m n, m + 1 ≤ n → ∃ G, (s n).bounded_by_scalar G ∧ G.le_map_bounded_linear_combination_extremality_3 (L n).i = (P m).le_map_bounded_linear_combination_extremality_3 (L (m + 1)).i := fun m n hn => by
    induction n, hn using Nat.le_induction with
    | base =>
      exact ⟨P m, ⟨_, p * l m, (h m).2.1,
        full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2 p (l m) (s (m + 1)).X ▸ ((h m).2.2.1.le (s (m + 1)).S.src.one).2⟩, rfl⟩
    | succ n _ ih =>
      obtain ⟨G, hG, e⟩ := ih
      exact ⟨_, hG.over (h n).1, (comm n G).trans e⟩
  have support_coefficient : ∀ m n, m < n → all_four_evals_vanish ((P m).le_map_bounded_linear_combination_extremality_3 (L (m + 1)).i) ((P n).le_map_bounded_linear_combination_extremality_3 (L (n + 1)).i) := fun m n hn => by
    obtain ⟨G, hG, e⟩ := coeff_mem_K_tau m n hn
    rw [← e, ← comm]
    exact (equiv_iff_alt _).2 ((h n).2.2.2 G hG)
  refine ⟨Ω, L 0, fun n => (P n).le_map_bounded_linear_combination_extremality_3 (L (n + 1)).i, lim 0, fun n => ⟨(lim _).map_6 (h n).2.1, ?_⟩, fun m n => ?_⟩
  · rw [(lim (n + 1)).X, ← map_isometry_smul]
    exact (h n).2.2.1.distance_map_preserves (s (n + 1)).S.src.one (isometry_map_preserves_relation _ _) (isometry_map_preserves_relation _ _)
  · rcases lt_trichotomy m n with hn | rfl | hn
    exacts [support_coefficient m n hn, equiv_relation_reflexive _, (support_coefficient n m hn).symm]
theorem exists_extension_with_nonempty_fiber : ∃ (T : partial_rref_form K (eventually_basis_fixing_subgroup p)) (E : Ext σ.S T), Nonempty (filtration_data_probabilistic_independence_bounds (σ.X.le_map_bounded_linear_combination_extremality_3 E.i)) := by
  have := σ.B.fin
  obtain ⟨l, dense, hl⟩ := extension_compatibility.dense_range_for_finite_measure (p := p) σ.B.m
  obtain ⟨Ω, E, P, lim, h, compat⟩ := σ.exists_single_extension_with_compatible_points l hl
  have idx : ∀ t ∈ Set.range l, l (Function.invFun l t) = t := fun t ht => Function.invFun_eq ht
  refine ⟨Ω.S, E, lim.X ▸ ⟨⟨Set.range l, dense, fun t => P (Function.invFun l t), fun t ht => ?_,
    fun t _ => (h _).1.compat, fun _ _ _ _ => compat _ _, fun t ht t' ht' h₀ h₁ h₂ => ?_⟩⟩⟩
  · simpa only [idx t ht] using (h (Function.invFun l t)).2
  ·
    refine (extension_compatibility.coprime_transfer_via_extension (h _).1 (h _).1 (compat _ _) (h _).2.lift_to_non_T_sigma ?_).le Ω.S.src.one
    rw [idx t ht, idx t' ht']
    exact Ω.B.distance_between_scaled_constants Ω.S.tgt.one h₀ h₁ h₂
end full_setup_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
