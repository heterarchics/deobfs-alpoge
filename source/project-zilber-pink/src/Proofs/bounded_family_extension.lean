module

public import Proofs.valuation_section_extension
public import Proofs.dense_monotone_approx
import Proofs.isometry_action_invariance
import Proofs.inner_product_vanishing
import Proofs.fixed_point_shift_decomposition
import Proofs.divided_power_vanishing_congruence
import Proofs.over_extension_tower_limit

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open full_equivalence_data
namespace full_setup_structure
variable (σ : full_setup_structure K p)
def is_bounded_family (G : full_equivalence_data σ.S.src.a) : Prop :=
  ∃ (γ : bounded_measurable_function (p := p)) (C : ℝ≥0), σ.compatibility_condition_extension_data_boundedness G γ ∧ Le G (C • σ.X)
theorem X_is_bounded : σ.is_bounded_family σ.X := by
  have h := σ.scalar_compat_const 1
  rw [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] at h
  exact ⟨_, 1, h, by rw [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3]; exact Le.identity_2 _⟩
theorem is_bounded_family.push {σ : full_setup_structure K p} {G} (h : σ.is_bounded_family G) {T} (E : Ext σ.S T) :
    (σ.push E).is_bounded_family (G.map_isometry_bounded_linear_combination_extremality_2 E.i) := by
  obtain ⟨γ, C, hG, hC⟩ := h
  exact ⟨γ, C, hG.push E, map_isometry_smul E.i C σ.X ▸ hC.map_isometry_bounded_linear_combination_extremality_2 E.i⟩
theorem is_bounded_family.dual_rep {σ : full_setup_structure K p} {G} (h : σ.is_bounded_family G) : σ.dual_rep.is_bounded_family G.dual_rep := by
  obtain ⟨γ, C, hG, hC⟩ := h
  exact ⟨γ, C, hG.dual_rep, smul_commutes C σ.X ▸ hC.dual_rep⟩
omit [IsAlgClosed K] in
private theorem is_bounded_family.sub_right_in {σ : full_setup_structure K p} {G} (h : σ.is_bounded_family G) : all_four_evals_vanish σ.X G := by
  let ⟨_, _, hG, _⟩ := h
  exact hG.compat
private theorem exists_extension_with_bounded_properties {l : ℝ≥0} (hl : nonneg_measure_condition p σ.B.m l) :
    ∃ (T : partial_rref_form K (eventually_basis_fixing_subgroup p)) (E : Ext σ.S T) (Φ : approximation_structure_probabilistic_independence_bounds (l • σ.X.map_isometry_bounded_linear_combination_extremality_2 E.i) 0), Φ.good_function_structure_probabilistic_independence_bounds E.i ∧
      T.d.to_module_map Φ.reindex_family_via_equiv_structure_transfer_via_reindexing = (σ.push E).B.tag_of (bounded_measurable_function.const l).op_b (bounded_measurable_function.const l).op_a 0 ∧
      ∀ G, σ.is_bounded_family G → Φ.bounded_pairwise_condition (G.map_isometry_bounded_linear_combination_extremality_2 E.i) 0 := by
  obtain ⟨T, E, Φ, good, tag_of⟩ := σ.exists_extension_with_pushforward_section hl
  have phi_from_scaled : ∀ G, σ.is_bounded_family G → Φ.bounded_pairwise_condition (G.map_isometry_bounded_linear_combination_extremality_2 E.i) 0 := fun G ⟨_, _, hG, hC⟩ =>
    σ.section_valuation_bound_at_G hl hG hC E.i Φ good
  refine ⟨T, E, ?_⟩
  revert Φ
  rw [map_isometry_smul]
  exact fun Φ good tag_of phi_from_scaled => ⟨Φ, good, tag_of, phi_from_scaled⟩
private theorem distance_invariant_under_action_scaled_grid_lattice {O O' : equivariant_module K (eventually_basis_fixing_subgroup p)} (i : equivariant_morphism_structure O.a O'.a) (x y : O.M.F) :
    fin_sum_inclusion (i.to_module_map x) (i.to_module_map y) = fin_sum_inclusion x y :=
  preserves_inner_product _ _ x y
private theorem preserved_under_embedding_extension_data_boundedness {O O' : equivariant_module K (eventually_basis_fixing_subgroup p)} (G : full_equivalence_data O.a)
    (i : equivariant_morphism_structure (O.a.comp (delta_i p)) O'.a) (j : ℕ) {z : O'.M.F} (h : (G.dual_rep.map_isometry_bounded_linear_combination_extremality_2 i).pairwise_condition_abbreviation j z) :
    (G.map_isometry_bounded_linear_combination_extremality_2 i.ext_comp_swap).pairwise_condition_abbreviation j z :=
  ((congrArg₂ (step_function_structure_entropy_decomposition_determinant.good_matrix_predicate · · z) (congrArg i.to_module_map (f_eq_h_of_f G j))
    (congrArg i.to_module_map (h_eq_f_of_h G j))).mp h).symm
theorem exists_extension_with_fixed_vector {l : ℝ≥0} (hl : nonneg_measure_condition p σ.B.m l) :
    ∃ (T : partial_rref_form K (eventually_basis_fixing_subgroup p)) (E : Ext σ.S T) (u : T.src.M.F),
      T.d.to_module_map u = (σ.push E).B.tag_of (bounded_measurable_function.const l).op_a (bounded_measurable_function.const l).op_b 0 ∧
      (∀ g, T.src.a.to_module_map (reindex_hom_x p nat_succ_embedding g) u = u) ∧ (σ.X.map_isometry_bounded_linear_combination_extremality_2 E.i).pairwise_condition_abbreviation 0 u ∧
      (∀ G, σ.is_bounded_family G → (G.map_isometry_bounded_linear_combination_extremality_2 E.i).pairwise_condition_abbreviation 1 u) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, dual_eval_map p 2 v = 0 → is_nonzero_vanishing_eventually p ψ → ψ v ≠ 0 → step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (E.i.hom.app Unit A)) u := by
  have hl' : nonneg_measure_condition p σ.dual_rep.B.m l := by simpa using hl
  obtain ⟨T, E, Φ, good, tag_of⟩ := σ.dual_rep.exists_extension_with_pushforward_section hl'
  have key : ∀ G, σ.is_bounded_family G → (G.dual_rep.map_isometry_bounded_linear_combination_extremality_2 E.i).pairwise_condition_abbreviation 0 Φ.reindex_family_via_equiv_structure_transfer_via_reindexing ∧ (G.dual_rep.map_isometry_bounded_linear_combination_extremality_2 E.i).pairwise_condition_abbreviation 1 Φ.reindex_family_via_equiv_structure_transfer_via_reindexing :=
    fun G hG => by
      obtain ⟨γ, C, hG, hC⟩ := hG.dual_rep
      have hc : all_four_evals_vanish ((l • σ.dual_rep.X).map_isometry_bounded_linear_combination_extremality_2 E.i) (G.dual_rep.map_isometry_bounded_linear_combination_extremality_2 E.i) :=
        (equiv_iff_alt E.i).2 (by simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] using hG.compat.smul l 1)
      have hk := σ.dual_rep.section_valuation_bound_at_G hl' hG hC E.i Φ good
      exact ⟨(shifted_map_pairing_identities.dual_pair_predicate_holds _ 0).between_add_closed (approximation_structure_probabilistic_independence_bounds.bounded_pairwise_condition.g_level_zero_properties Φ hk).1
        ((shifted_map_pairing_identities.dual_pair_predicate_holds _ 0).mirror_smul_x hc.2.1 _), (Φ.g_mem_successor_levels hc (hk 2 le_rfl) 0).2⟩
  refine ⟨T.lift_zmod_equidistribution_approximation (delta_i p), E.ext_comp_swap, Φ.reindex_family_via_equiv_structure_transfer_via_reindexing, ?_, fun g => ?_,
    preserved_under_embedding_extension_data_boundedness σ.X E.i 0 (key _ σ.X_is_bounded).1,
    fun G hG => preserved_under_embedding_extension_data_boundedness G E.i 1 (key G hG).2, fun A hA => ?_⟩
  · refine tag_of.trans ?_
    simp only [hilbert_space_like_structure.tag_of, hilbert_space_like_structure.map_fiber_eq, hilbert_space_like_structure.commutes_with_basis_map_pairwise_distance_and_global_maps_2]
    rw [op_commutativity]
    exact congrArg₂ (· ⊞₂ ·) (congrArg E.i'.to_module_map (h_eq_f_of_h _ 0)) (congrArg E.i'.to_module_map (f_eq_h_of_f _ 0))
  · change T.src.a.to_module_map (delta_i p (reindex_hom_x p nat_succ_embedding g)) Φ.reindex_family_via_equiv_structure_transfer_via_reindexing = Φ.reindex_family_via_equiv_structure_transfer_via_reindexing
    rw [explicit_lift_commutes_with_embedding]
    exact Φ.action_fixes _
  · have h := extension_compatibility.nonneg_eval_at_phi Φ good (z := step_function_structure_entropy_decomposition_determinant.lift_equiv A) (by
      show fin_sum_inclusion _ (E.i.to_module_map (l • σ.X.dual_rep.h 0)) = 0
      rw [distance_invariant_under_action_scaled_grid_lattice, inner_smul_right_normed_cone_structure, h_eq_f_of_h]
      exact mul_eq_zero_of_right _ (extension_compatibility.vanishing_pair_from_annihilator σ.X hA (basis_ne_zero_x 0) (by simp)).1)
      fun v boolean_component_weight h₂ => by
        show fin_sum_inclusion _ (E.i.to_module_map (l • σ.X.dual_rep.F v)) = 0
        rw [distance_invariant_under_action_scaled_grid_lattice, inner_smul_right_normed_cone_structure]
        exact mul_eq_zero_of_right _ (extension_compatibility.vanishing_pair_from_annihilator σ.X hA boolean_component_weight h₂).2
    rwa [equivariant_morphism_structure.to_module_map, isometry_commutes_with_inclusion] at h
private theorem quadratic_form_respects_equivalence {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {Q : single_map_equivalence_data a} {G G' : full_equivalence_data a}
    (h : Q.bounded_pairwise_condition G) (e : G'.Eqv G) : Q.bounded_pairwise_condition G' := by
  obtain ⟨e₁, e₂⟩ := e
  show step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (G'.f 0) (G'.h 0) _ ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (G'.f 0) (G'.h 0) _
  rw [e₁, e₂]
  exact h
theorem exists_inverse_of_two_mod_p_pow {l : ℝ≥0} (hl : nonneg_measure_condition p σ.B.m l) :
    ∃ (T : partial_rref_form K (eventually_basis_fixing_subgroup p)) (E : Ext σ.S T) (Q : single_map_equivalence_data T.src.a),
      (∀ v ≠ 0, T.d.to_module_map (Q.F v) = ((σ.push E).B.is_orthogonal_to_span_generalized (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3).F v) ∧
      (p ^ 2 + 1) * p_adic_norm_formula (Q.F (e p 0)) ^ 2 ≤ norm_at_infty (fun s => Q.F (one_point_to_finsupp s)) ^ 2 ∧
      (∀ G, σ.is_bounded_family G → Q.bounded_pairwise_condition (G.map_isometry_bounded_linear_combination_extremality_2 E.i)) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, dual_eval_map p 1 v = 0 → is_nonzero_vanishing_eventually p ψ → ψ v ≠ 0 → step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (E.i.hom.app Unit A)) (Q.F (e p 0)) := by
  obtain ⟨T₀, ⟨approx_condition_A⟩⟩ := nonvanishing_shift_exists nat_succ_embedding σ.S
  obtain ⟨T₁, E₁, u, hbq, hfix, hku, h_k_le_card, hpu⟩ := (σ.push approx_condition_A.E).exists_extension_with_fixed_vector (by simpa using hl)
  obtain ⟨T₂, E₂, Φ, good, hbl, h_bounded_extension⟩ := ((σ.push approx_condition_A.E).push E₁).exists_extension_with_bounded_properties (by simpa using hl)
  have link : extension_compatibility.canonical_submodule_pair (((σ.push approx_condition_A.E).push E₁).push E₂) l Φ (E₂.i.to_module_map u) :=
    { nonneg_measure_cond := by simpa using hl
      reindex_family_via_equiv_structure_transfer_via_reindexing := hbl
      trace_of_triple_product := by
        refine (E₂.comm u).trans ?_
        rw [hbq]
        simp only [hilbert_space_like_structure.tag_of, hilbert_space_like_structure.map_fiber_eq]
        exact map_preserves_addition_matroid_filtration_valuation _ _ _ _
      fixed := fun g => by rw [← equivariant_morphism_structure.morphism_equivariance, hfix]
      phi_from_scaled := (preserves_relation_matroid_filtration_valuation_3 _ _).2 hku }
  obtain ⟨T, E, Q, hF, h_rs_bound, hK, hpos⟩ := link.exists_inverse_of_two_mod_p_pow
  refine ⟨T, approx_condition_A.E'.trans ((E₁.lift_zmod_equidistribution_approximation (reindex_hom_x p nat_succ_embedding)).trans ((E₂.lift_zmod_equidistribution_approximation (reindex_hom_x p nat_succ_embedding)).trans E)), Q,
    fun v boolean_component_weight => ?_, h_rs_bound, fun G hG => ?_, fun A hA => ?_⟩
  · rw [hF v boolean_component_weight]
    simp only [hilbert_space_like_structure.map_fiber_eq]
    exact congrArg (fun x => E.i'.to_module_map (E₂.i'.to_module_map (E₁.i'.to_module_map x))) ((approx_condition_A.target_equiv_via_embedding _).F boolean_component_weight).symm
  · have hG₁ := (hG.push approx_condition_A.E).push E₁
    exact quadratic_form_respects_equivalence (hK _ ((equiv_iff_alt E₂.i).2 hG₁.sub_right_in) (h_bounded_extension _ hG₁)
      ((preserves_relation_matroid_filtration_valuation_3 _ _).2 (h_k_le_card _ (hG.push approx_condition_A.E))))
      ⟨congrArg (fun x => E.i.to_module_map (E₂.i.to_module_map (E₁.i.to_module_map x))) (approx_condition_A.box_eqv G).1,
        congrArg (fun x => E.i.to_module_map (E₂.i.to_module_map (E₁.i.to_module_map x))) (approx_condition_A.box_eqv G).2⟩
  · have hA₀ := approx_condition_A.preserves_distinguished σ.X 1 A hA
    have z₀ := (σ.X.map_isometry_bounded_linear_combination_extremality_2 approx_condition_A.E.i).sub_orthogonality_from_frame_data (.inr (basis_vector_is_finite_support 2)) hA₀ (v := e p 0)
      (ψ := dual_eval_map p 0) (by simp) (basis_vector_is_finite_support 0) (by simp)
    have h₀ : fin_sum_inclusion (E₂.i.to_module_map (E₁.i.to_module_map (step_function_structure_entropy_decomposition_determinant.lift_equiv (approx_condition_A.E'.i.hom.app Unit A))))
        (l • E₂.i.to_module_map (E₁.i.to_module_map ((σ.X.map_isometry_bounded_linear_combination_extremality_2 approx_condition_A.E.i).H (dual_eval_map p 0)))) = 0 := by
      rw [inner_smul_right_normed_cone_structure, distance_invariant_under_action_scaled_grid_lattice, distance_invariant_under_action_scaled_grid_lattice, z₀.2, mul_zero]
    have hz : ∀ v ≠ 0, dual_eval_map p 2 v = 0 → fin_sum_inclusion (E₂.i.to_module_map (E₁.i.to_module_map (step_function_structure_entropy_decomposition_determinant.lift_equiv (approx_condition_A.E'.i.hom.app Unit A))))
        (l • E₂.i.to_module_map (E₁.i.to_module_map ((σ.X.map_isometry_bounded_linear_combination_extremality_2 approx_condition_A.E.i).F v))) = 0 := fun v boolean_component_weight h₂ => by
      rw [inner_smul_right_normed_cone_structure, distance_invariant_under_action_scaled_grid_lattice, distance_invariant_under_action_scaled_grid_lattice, (extension_compatibility.vanishing_pair_from_annihilator _ hA₀ boolean_component_weight h₂).1, mul_zero]
    have h := hpos _ (hz _ (basis_ne_zero_x 0) (by simp)) h₀ (extension_compatibility.nonneg_eval_at_basis_element Φ good h₀ hz zero_ne_one)
      (extension_compatibility.nonneg_eval_at_phi Φ good h₀ hz)
      (by rw [distance_invariant_under_action_scaled_grid_lattice]; simpa only [equivariant_morphism_structure.to_module_map, isometry_commutes_with_inclusion] using hpu _ hA₀)
    simp only [equivariant_morphism_structure.to_module_map, isometry_commutes_with_inclusion] at h
    exact h
theorem exists_extension_with_bounded_group {l : ℝ≥0} (hl : nonneg_measure_condition p σ.B.m l) :
    ∃ (T : partial_rref_form K (eventually_basis_fixing_subgroup p)) (E : Ext σ.S T) (P : full_equivalence_data T.src.a),
      (σ.push E).compatibility_condition_extension_data_boundedness P (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3 ∧
      good_pair_structure_bounded_linear_combination_extremality (l • σ.X.map_isometry_bounded_linear_combination_extremality_2 E.i) P ∧ ∀ G, σ.is_bounded_family G → all_four_evals_vanish (G.map_isometry_bounded_linear_combination_extremality_2 E.i) P := by
  obtain ⟨T₁, E₁, Q', hF', -, hK', -⟩ := σ.dual_rep.exists_inverse_of_two_mod_p_pow (by simpa using hl)
  obtain ⟨T₂, E₂, Q, hF, h_rs_bound, hK, hpos⟩ := (σ.push E₁.ext_comp_swap).exists_inverse_of_two_mod_p_pow (by simpa using hl)
  obtain ⟨Q'', h_pderiv_ne_zero⟩ := extension_compatibility.exists_functorial_map_on_quotient Q' E₂.i.ext_comp_swap
  have down : ∀ v ≠ 0, T₂.d.to_module_map (Q''.F v) =
      E₂.i'.to_module_map (E₁.i'.to_module_map ((σ.B.is_orthogonal_to_span_generalized (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3).dual_rep.F v)) := fun v boolean_component_weight => by
    rw [h_pderiv_ne_zero]
    refine (E₂.comm _).trans (congrArg E₂.i'.to_module_map ((hF' v boolean_component_weight).trans ?_))
    simp only [hilbert_space_like_structure.map_fiber_eq, hilbert_space_like_structure.commutes_with_basis_map_pairwise_distance_and_global_maps_2]
    rfl
  have up : T₂.d.to_module_map (Q.F (e p 0)) =
      E₂.i'.to_module_map (E₁.i'.to_module_map ((σ.B.is_orthogonal_to_span_generalized (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3).F (e p 0))) := by
    rw [hF _ (basis_ne_zero_x 0)]
    simp only [hilbert_space_like_structure.map_fiber_eq]
    rfl
  have weight_inverse_exists : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (Q.F (e p 0)) (Q''.F (e p 0)) := by
    refine relation_reflects_under_embedding T₂.d.tochain_transfer_class ?_
    show step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (T₂.d.to_module_map _) (T₂.d.to_module_map _)
    rw [up, down _ (basis_ne_zero_x 0)]
    have o := shifted_map_pairing_identities.dual_pair_predicate_holds (σ.B.is_orthogonal_to_span_generalized (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3) 0
    rw [← f_eq_h_of_f] at o
    exact (map_preserves_relation_matroid_filtration_valuation _ _).2 ((map_preserves_relation_matroid_filtration_valuation E₁.i'.hom (E₁.i'.theta_log_map Unit)).2 o)
  have multidim_character_sum : fin_sum_inclusion (Q.F (e p 0)) (Q''.F (e p 1)) = 0 := by
    refine le_antisymm ((inverse_isometry_distance_increases T₂.d.tochain_transfer_class _ _).trans (le_of_eq ?_)) ?_
    · show fin_sum_inclusion (T₂.d.to_module_map _) (T₂.d.to_module_map _) = 0
      rw [up, down _ (basis_ne_zero_x 1),
        show (σ.B.is_orthogonal_to_span_generalized (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3).dual_rep.F (e p 1) = _ from f_eq_h_of_f _ 1, distance_invariant_under_action_scaled_grid_lattice, distance_invariant_under_action_scaled_grid_lattice]
      exact (σ.B.is_orthogonal_to_span_generalized (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3).inner_product_zero_3
    · rw [hermitian_trace_form_symmetric]
      refine extension_compatibility.nonneg_pairing_from_steps Q.mean fun t => ?_
      have hk := preserved_under_embedding_extension_data_boundedness σ.X E₁.i 0 (hK' _ σ.dual_rep.X_is_bounded).2
      rw [h_pderiv_ne_zero, equivariant_morphism_structure.to_module_map, finite_strict_complete_distance.isometry_step_commutes]
      exact hpos _ fun v ψ boolean_component_weight hψ h' =>
        extension_compatibility.vanishing_implies_congruence_condition _ (fun g hg => extension_compatibility.comp_action_fixes_generator Q' g hg) hk boolean_component_weight hψ h' t
  obtain ⟨P, h_intro_var_61, h_height_bound_23⟩ := extend_Q_to_X_with_H_condition Q Q'' weight_inverse_exists multidim_character_sum
  have h_nonvanishing_8 : ∀ i, P.h i = Q''.F (e p i) := fun i => by
    rw [full_equivalence_data.h, h_height_bound_23 _ (basis_vector_is_finite_support i), inverse_of_pairing_basis]
  have compat : ∀ G, σ.is_bounded_family G → all_four_evals_vanish (G.map_isometry_bounded_linear_combination_extremality_2 (E₁.ext_comp_swap.trans E₂).i) P := fun G hG =>
    ((full_equivalence_data.equiv_implies_probabilistic_independence_bounds (Q' := Q'') (fun i => h_intro_var_61 _) h_nonvanishing_8 (hK _ (hG.push E₁.ext_comp_swap))
      (quadratic_form_respects_equivalence (show Q''.bounded_pairwise_condition ((G.dual_rep.map_isometry_bounded_linear_combination_extremality_2 E₁.i).map_isometry_bounded_linear_combination_extremality_2 E₂.i.ext_comp_swap) by
          obtain ⟨k₀, k₁⟩ := hK' _ hG.dual_rep
          show _ ∧ _
          rw [h_pderiv_ne_zero, h_pderiv_ne_zero]
          exact ⟨(preserves_relation_matroid_filtration_valuation_3 _ _).2 k₀, (preserves_relation_matroid_filtration_valuation_3 _ _).2 k₁⟩)
        ⟨rfl, (h_eq_f_of_h ((G.map_isometry_bounded_linear_combination_extremality_2 E₁.ext_comp_swap.i).map_isometry_bounded_linear_combination_extremality_2 E₂.i) 0).trans
          (congrArg (fun x => E₂.i.to_module_map (E₁.i.to_module_map x)) (h_eq_f_of_h G 0)).symm⟩)).symm.congr
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
  have X₀ := compat σ.X σ.X_is_bounded
  have eval_shift_hom : T₂.d.perm_preserves_agreement_sets P ((σ.push (E₁.ext_comp_swap.trans E₂)).B.is_orthogonal_to_span_generalized (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3) := by
    show _ ∧ _
    rw [hilbert_space_like_structure.map_fiber_eq]
    refine ⟨?_, ?_⟩
    · exact ((congrArg T₂.d.to_module_map (h_intro_var_61 _)).trans up).symm
    · show _ = T₂.d.to_module_map (P.H (dual_eval_map p 0))
      rw [h_height_bound_23 _ (basis_vector_is_finite_support 0), inverse_of_pairing_basis, down _ (basis_ne_zero_x 0)]
      exact congrArg (fun x => E₂.i'.to_module_map (E₁.i'.to_module_map x)) (f_eq_h_of_f _ 0).symm
  exact ⟨T₂, _, P, ⟨X₀, eval_shift_hom⟩, extension_compatibility.relation_transfer_via_pushforward ((σ.push _).scalar_compat_const l) ⟨X₀, eval_shift_hom⟩
    (by simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] using X₀.smul l 1) (full_equivalence_data.energy_bound_implies_property T₂.src.one (by
      show (p ^ 2 + 1) * p_adic_norm_formula (P.F (e p 0)) ^ 2 ≤ norm_at_infty (fun s => P.F (one_point_to_finsupp s)) ^ 2
      simp only [h_intro_var_61]
      exact h_rs_bound))
    ((σ.push _).B.galois_weighted_step_pair_satisfies_good_p T₂.tgt.one _), compat⟩
omit [IsAlgClosed K] in
private theorem is_bounded_family.over {σ τ : full_setup_structure K p} {E : Ext σ.S τ.S} (o : extension_compatibility.Over σ τ E) {G}
    (h : σ.is_bounded_family G) : τ.is_bounded_family (G.map_isometry_bounded_linear_combination_extremality_2 E.i) := by
  obtain ⟨γ, C, hG, hC⟩ := h
  refine ⟨γ, C, o.over_preserves_membership hG, ?_⟩
  rw [o.X]
  exact map_isometry_smul E.i C σ.X ▸ hC.map_isometry_bounded_linear_combination_extremality_2 E.i
theorem exists_extension_with :
    ∃ (T : partial_rref_form K (eventually_basis_fixing_subgroup p)) (E : Ext σ.S T), Nonempty (dense_monotone_approx_structure (σ.X.map_isometry_bounded_linear_combination_extremality_2 E.i)) := by
  haveI := σ.B.fin
  obtain ⟨l, hd, hl⟩ := extension_compatibility.exists_dense_range_finite_measure (p := p) σ.B.m
  choose T E P hP using fun (τ : full_setup_structure K p) n (h : nonneg_measure_condition p τ.B.m (l n)) => τ.exists_extension_with_bounded_group h
  let s : ℕ → {τ : full_setup_structure K p // τ.B.m = σ.B.m} := fun n =>
    Nat.rec (motive := fun _ => {τ : full_setup_structure K p // τ.B.m = σ.B.m}) ⟨σ, rfl⟩
      (fun k τ => ⟨τ.1.push (E τ.1 k (by rw [τ.2]; exact hl k)),
        (hilbert_space_like_structure.map_base_eq _ τ.1.S.tgt.one _).trans τ.2⟩) n
  have hs : ∀ n, nonneg_measure_condition p (s n).1.B.m (l n) := fun n => by rw [(s n).2]; exact hl n
  obtain ⟨Ω, L, hL, is_unit_preserved_under_ring_map⟩ := extension_compatibility.tower_limit_existence (fun n => (s n).1) (fun n => E _ n (hs n))
    fun n => extension_compatibility.over_of_pushforward _ _
  let Q : ℕ → full_equivalence_data Ω.S.src.a := fun n => (P _ n (hs n)).map_isometry_bounded_linear_combination_extremality_2 (L (n + 1)).i
  have key : ∀ m n, m + 1 ≤ n → ∃ Y : full_equivalence_data (s n).1.S.src.a, (s n).1.is_bounded_family Y ∧
      Y.map_isometry_bounded_linear_combination_extremality_2 (L n).i = Q m := fun m n h => by
    induction n, h using Nat.le_induction with
    | base =>
      obtain ⟨hH, hI, -⟩ := hP _ m (hs m)
      exact ⟨_, ⟨_, p * l m, hH,
        by simpa only [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3] using (hI.le (T _ _ _).src.one).2⟩, rfl⟩
    | succ n _ ih =>
      obtain ⟨Y, hY, e⟩ := ih
      exact ⟨Y.map_isometry_bounded_linear_combination_extremality_2 (E _ n (hs n)).i, is_bounded_family.over (extension_compatibility.over_of_pushforward _ _) hY, (is_unit_preserved_under_ring_map n Y).trans e⟩
  have all : ∀ m n, all_four_evals_vanish (Q m) (Q n) := by
    suffices lt : ∀ m n, m + 1 ≤ n → all_four_evals_vanish (Q m) (Q n) from fun m n => by
      rcases lt_trichotomy m n with h | rfl | h
      exacts [lt m n h, reflexive_bounded_linear_combination_extremality _, (lt n m h).symm]
    intro m n h
    obtain ⟨Y, hY, e⟩ := key m n h
    have c := (equiv_iff_alt (L (n + 1)).i).2 ((hP _ n (hs n)).2.2 _ hY)
    rwa [is_unit_preserved_under_ring_map, e] at c
  have pick : ∀ t ∈ Set.range l, Ω.compatibility_condition_extension_data_boundedness (Q (Function.invFun l t)) (bounded_measurable_function.const t).nat_ceil_bound_bounded_arithmetic_instances_3 ∧
      good_pair_structure_bounded_linear_combination_extremality (t • Ω.X) (Q (Function.invFun l t)) := fun t ht => by
    have e := Function.invFun_eq ht
    generalize Function.invFun l t = k at e ⊢
    subst e
    have h := (hP _ k (hs k)).2.1.distance_pair_transfer (T _ _ _).src.one (isometry_map_preserves_relation (L (k + 1)).i _)
      (isometry_map_preserves_relation (L (k + 1)).i _)
    erw [map_isometry_smul, ← (hL (k + 1)).X] at h
    exact ⟨(hL _).over_preserves_membership (hP _ k (hs k)).1, h⟩
  refine ⟨Ω.S, L 0, ?_⟩
  erw [← (hL 0).X]
  exact ⟨⟨Set.range l, hd, fun t => Q (Function.invFun l t), fun t ht => (pick t ht).2,
    fun t ht => (pick t ht).1.compat, fun _ _ _ _ => all _ _,
    fun t ht t' ht' h₀ h₁ h₂ => (extension_compatibility.relation_transfer_via_pushforward (pick t ht).1 (pick t' ht').1 (all _ _)
      (pick t' ht').2.lift_to_non_T_sigma (Ω.B.const_pair_relation_strict Ω.S.tgt.one h₀ h₁ h₂)).le Ω.S.src.one⟩⟩
end full_setup_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
