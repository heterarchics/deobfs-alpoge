module

public import Proofs.finsupp_renaming_relations

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions (shifted_distance_comparison inner_op_left indep_add_left_cancels)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring (coloring_stabilizer_with_local_implies_exists_coloring_stabilizer)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (flow_shift_identity flow_commutes_with_group_action_probabilistic_independence_bounds_3 barycenter_equivariance_probabilistic_independence_bounds_3 zero_iff_projection_zero projection_ignores_independent_summand section_action_is_equiv_and_identity)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {η l : ℝ} {D : dense_data_structure W} {G : divisibility_structure W j}

theorem equiv_basis_exists {Γ : Type} [Fintype Γ] {E E' : saturation_set → Γ} (h : proper_analytic_action_data E) (h' : proper_analytic_action_data E') :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
theorem relation_invariant_under_sm (g : equiv_relabeling_as_monodromy_matrix) {Ξ x y : W.M.F} (h : witt_congruence_pair Ξ x y) : witt_congruence_pair (g • Ξ) (g • x) (g • y) := by
  unfold witt_congruence_pair shifted_distance_infimum at h ⊢
  simpa only [← smul_comm g _ Ξ, ← smul_add_distributive, _root_.dist_smul] using h
variable [W.IsDense] {O : valuation_lift_structure D η l G} (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {u Φ : W.M.F}
include h hG
theorem structure_good_function.split_step_identity (hΦ : structure_good_function O u Φ) : Φ ⊞₂ eigendecomposition_data η l • G.up (j + 1) (modular_function_lifted_from_index p j 2) =
    t_pow_r_eq _ even_embedding (swap_linear_equiv p j 1 2) • Φ ⊞₂ eigendecomposition_data η l • G.up (j + 1) (modular_function_lifted_from_index p j 1) := by
  have ub := (box_is_closed_and_compact h hG (1 : transfer_structure_congruence p j)).1
  have U : ∀ i, G.up (j + 1) (modular_function_lifted_from_index p j i) ∈ closure_approximable_set G 1 := up_image_in_range h hG O 1
  have R := fun i => ub.smul (eigendecomposition_data η l) _ (U i)
  have mv := hΦ.move h hG (swap_linear_equiv p j 1 2)
  have s₀ : apply_group_element_at_index (swap_linear_equiv p j 1 2) 0 = single_finsupp_probabilistic_independence_bounds 0 := swap_linear_equiv_on_basis 1 2 0
  have s₁ : apply_group_element_at_index (swap_linear_equiv p j 1 2) 1 = single_finsupp_probabilistic_independence_bounds 2 := swap_linear_equiv_on_basis 1 2 1
  have sU := closure_weighted_set.closure_subset_2 (closure_weighted_set.closure_transfer_across_spans h hG (span_pair_independent_of_indices (g' := 1) (a' := 0) (b' := 2) s₀ s₁) mv.1)
  have F := fun i => (group_up_property h hG).eqv.span_implies (coset_membership_single_index i).equiv_extension_preserves_injectivity
  have c := fun {a b : W.M.F} (ha : stabilizer_of_coloring (modular_pair_from_lifted_values p j 1 2) a) (hb : stabilizer_of_coloring (modular_pair_from_lifted_values p j 1 2) b) =>
    (dist_add_indep_eq ((coset_membership_single_index 0).indep_2 (distinct_cosets_dependence_pair (by norm_num)) (by simp [pair_index_finset, encoding_injective_modular_pair_constructions]))
      ((group_up_property h hG).valid_implies_well_formed _ (coset_membership_single_index 0).equiv_extension_preserves_injectivity) (F 0) ha hb).2
  refine dist_eq_zero.1 ((box_map_isometry_preserves_structure h hG O.T (ub.box _ (closure_weighted_set.closure_subset_2 hΦ.wronskian_growth_bound) _ (R 2))
    (ub.box _ sU _ (R 1))).1.symm.trans
    (dist_eq_zero.2 ?_))
  have k := fun a => O.Z.orthogonal_set_is_nonempty.cone.smul (eigendecomposition_data η l) _
    (O.Z_property_of_G_prime h hG (teichmuller_nonzero (j := j) a))
  have eventually_relation_at_top := fun a b => O.Z.orthogonal_set_is_nonempty.cone.smul (eigendecomposition_data η l) _
    (commutator_in_subgroup O h hG (teichmuller_nonzero (j := j) a) (teichmuller_nonzero (j := j) b))
  rw [(box_map_isometry_preserves_structure h hG O.T (closure_weighted_set.closure_subset_2 hΦ.wronskian_growth_bound) (R 2)).2.1, (box_map_isometry_preserves_structure h hG O.T sU (R 1)).2.1,
    finite_strict_complete_distance.chain_transfer_class.equivariant_map_smul, finite_strict_complete_distance.chain_transfer_class.equivariant_map_smul]
  change O.to_onnf_abbrev Φ ⊞₂ _ = O.to_onnf_abbrev (_ • Φ) ⊞₂ _
  rw [hΦ.to_onnf_abbrev, mv.2.1, s₀, s₁, operator_T_N_F_good_function_structure, operator_T_N_F_good_function_structure, F_gamma_d_commute_add (min_gap_measure_property η l) (eventually_relation_at_top 0 1) (k 2) (teichmuller_nonzero 0),
    F_gamma_d_commute_add (min_gap_measure_property η l) (eventually_relation_at_top 0 2) (k 1) (teichmuller_nonzero 0), ← box_equivariant, ← box_equivariant]
  simp only [valuation_lift_structure.G', valuation_lift_structure.to_onnf_abbrev]
  rw [← (box_map_isometry_preserves_structure h hG O.T (U 0) (U 1)).2.1, ← (box_map_isometry_preserves_structure h hG O.T (ub.box _ (U 0) _ (U 1)) (U 2)).2.1,
    ← (box_map_isometry_preserves_structure h hG O.T (U 0) (U 2)).2.1, ← (box_map_isometry_preserves_structure h hG O.T (ub.box _ (U 0) _ (U 2)) (U 1)).2.1,
    ← c ((F 1).mono (array_satisfies_property_with_shift _ _)) ((F 2).mono (Z_satisfies_property_with_shift _ _)), op_commutativity (G.up _ (modular_function_lifted_from_index p j 1)),
    c ((F 2).mono (Z_satisfies_property_with_shift _ _)) ((F 1).mono (array_satisfies_property_with_shift _ _))]
theorem structure_good_function.split (hΦ : structure_good_function O u Φ) : Φ = eigendecomposition_data η l • G.up (j + 1) (modular_function_lifted_from_index p j 1) ⊞₂ preserves_truncation (modular_function_lifted_from_index p j 0) Φ := by
  set g := t_pow_r_eq _ even_embedding (swap_linear_equiv p j 1 2)
  have n := scalar_mult_preserves_equidistribution (group_up_property h hG) (eigendecomposition_data η l)
  have A := fun i => n.valid_implies_well_formed _ (coset_membership_single_index i).equiv_extension_preserves_injectivity
  have B := fun i => n.eqv.span_implies (coset_membership_single_index i).equiv_extension_preserves_injectivity
  have e₀ : loc_action g (modular_function_lifted_from_index p j 0) = modular_function_lifted_from_index p j 0 := by rw [map_commutes_with_apply]; exact congrArg lift_to_zmod_p_pow (swap_linear_equiv_on_basis 1 2 0)
  have e₂ : loc_action g (modular_function_lifted_from_index p j 1) = modular_function_lifted_from_index p j 2 := by rw [map_commutes_with_apply]; exact congrArg lift_to_zmod_p_pow (swap_linear_equiv_on_basis 1 2 1)
  have element_of_S_j : stabilizer_of_coloring (modular_pair_from_lifted_values p j 0 2) (g • Φ) := by
    have := (hΦ.span_implies h hG).smul g
    rwa [show loc_action g (modular_pair_from_lifted_values p j 0 1) = pair_height_add (loc_action g (modular_function_lifted_from_index p j 0)) (loc_action g (modular_function_lifted_from_index p j 1)) from rfl, e₀, e₂]
      at this
  have h_fintype_8 : stabilizer_of_coloring (modular_pair_from_lifted_values p j 1 0) Φ :=
    (hΦ.span_implies h hG).mono fun _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  calc Φ = preserves_truncation (modular_pair_from_lifted_values p j 1 0) (eigendecomposition_data η l • G.up (j + 1) (modular_function_lifted_from_index p j 2) ⊞₂ Φ) := by
        rw [projection_ignores_independent_summand ((coset_membership_single_index 2).indep_2 (distinct_cosets_dependence_pair one_ne_zero) (by simp [pair_index_finset, encoding_injective_modular_pair_constructions]))
          (fun _ _ e => e)
          (A 2) (B 2) h_fintype_8, preserves_truncation, proj_of_mem_eq_self ((fixed_set_of_cocycle_nonempty_closed _).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed _).2) h_fintype_8]
    _ = preserves_truncation (modular_pair_from_lifted_values p j 1 0) (eigendecomposition_data η l • G.up (j + 1) (modular_function_lifted_from_index p j 1) ⊞₂ g • Φ) := by
        rw [op_commutativity, hΦ.split_step_identity h hG, op_commutativity]
    _ = _ := by
        rw [projection_commutes_with_addition ((coset_membership_single_index 1).indep_2 (distinct_cosets_dependence_pair (by norm_num)) (by simp [pair_index_finset, encoding_injective_modular_pair_constructions]))
          (array_satisfies_property_with_shift _ _) (A 1) (B 1) element_of_S_j, ← e₀, ← barycenter_equivariance_probabilistic_independence_bounds_3, e₀,
          (show stabilizer_of_coloring (modular_function_lifted_from_index p j 0) (preserves_truncation (modular_function_lifted_from_index p j 0) Φ) from
            (projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed _).1 (fixed_set_of_cocycle_nonempty_closed _).2 Φ).1) g e₀]
theorem structure_good_function.lift (hΦ : structure_good_function O u Φ) {a a' : ℝ → ℝ≥0} (hu : step_function_structure_matrix_step_filtration_foundations O (scaled_cardinality p l) a a' u) :
    O.Lift (eigendecomposition_data η l) (min_gap_nnreal η l) (transport_y_along_coloring (modular_function_lifted_from_index p j 0) (preserves_truncation (modular_function_lifted_from_index p j 0) Φ)) := by
  have sp := hΦ.split h hG
  set y := preserves_truncation (modular_function_lifted_from_index p j 0) Φ
  have hψ := min_gap_measure_property (p := p) η l
  obtain ⟨u₀, u₁, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (distinct_cosets_dependence_pair (p := p) (j := j) zero_ne_one).equiv_extension_preserves_injectivity
  have successor_x : stabilizer_of_coloring (modular_function_lifted_from_index p j 0) y := (projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed _).1 (fixed_set_of_cocycle_nonempty_closed _).2 Φ).1
  obtain ⟨eqv, h_equiv_4⟩ := section_action_is_equiv_and_identity u₀ successor_x
  set q := transport_y_along_coloring (modular_function_lifted_from_index p j 0) y
  have norm_squared_bound := scalar_mult_preserves_equidistribution (group_up_property h hG) (eigendecomposition_data η l)
  have a₁ := norm_squared_bound.valid_implies_well_formed _ u₁
  have b₁ := norm_squared_bound.eqv.span_implies u₁
  have gb_result := (group_up_property h hG).eqv
  have cf := fun {Γ : Type} (Z : saturation_set → Γ) => (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) Z).1
  have ny : is_nonpositive_on_special_set y := by
    rw [zero_iff_projection_zero, ← (indep_box_projection_eq ind.symm a₁ b₁ successor_x).1, ← sp, ← zero_iff_projection_zero]
    exact hΦ.valid_implies_well_formed
  have Z_is_equivalence : eqv_and_measurable_structure q := ⟨eqv, fun L hL => by
    obtain ⟨g, rfl⟩ := equiv_basis_exists u₀ hL
    rw [← eqv g _ u₀, h_equiv_4]
    exact ny.g g⟩
  have U : ∀ i, G.up (j + 1) (modular_function_lifted_from_index p j i) ∈ closure_approximable_set G 1 := up_image_in_range h hG O 1
  have ideal_restriction := fun a => O.Z.orthogonal_set_is_nonempty.cone.smul (eigendecomposition_data η l) _
    (O.Z_property_of_G_prime h hG (teichmuller_nonzero (j := j) a))
  have h_inner_prod_form : ∀ L, proper_analytic_action_data L → fin_sum_inclusion (q L) (G.up (j + 1) L) = eigendecomposition_data η l * (j * log_ratio_expr η) := fun L hL => by
    obtain ⟨g, rfl⟩ := equiv_basis_exists u₀ hL
    rw [← eqv g _ u₀, ← gb_result g _ u₀, smul_preserves_distance, h_equiv_4,
      ← indep_add_left_cancels ind.symm a₁ b₁ successor_x (gb_result.span_implies u₀), ← sp,
      ← (box_map_isometry_preserves_structure h hG O.T (closure_weighted_set.closure_subset_2 hΦ.wronskian_growth_bound) (U 0)).2.2]
    have weight_inverse_exists := O.Z.weight_inverse_exists hψ (lapply_is_additive 0) (d := reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p j)) (by simp [coeff_of_single])
    have k := O.Z_property_of_G_prime h hG (teichmuller_nonzero (p := p) (j := j) 0)
    change fin_sum_inclusion (O.to_onnf_abbrev Φ) (O.G' (single_finsupp_probabilistic_independence_bounds 0)) = _
    rw [hΦ.to_onnf_abbrev, operator_T_N_F_good_function_structure, hermitian_trace_form_symmetric, normed_smul_metric_space.valid_params_probabilistic_independence_bounds.additive_pairing weight_inverse_exists (F_gamma_d_H_lapply_relation hψ (O.Z.orthogonal_set_is_nonempty.cone.smul _ _
        (commutator_in_subgroup O h hG (teichmuller_nonzero 0) (teichmuller_nonzero 1))) (by simp [coeff_of_single]))
        (F_gamma_d_H_lapply_relation hψ k (by simp [coeff_of_single])), (k.is_orthogonal_to_span_generalized hψ).1 _ (teichmuller_nonzero 0), inner_smul_right_normed_cone_structure,
      op_commutativity,
      inner_op_left, quadratic_form_invariant_under_O, up_embedded_norm_squared h hG u₀,
      show fin_sum_inclusion (O.G' (single_finsupp_probabilistic_independence_bounds 0)) (O.G' (single_finsupp_probabilistic_independence_bounds 1)) = _ from (box_map_isometry_preserves_structure h hG O.T (U 0) (U 1)).2.2]
    simp [show fin_sum_inclusion (G.up (j + 1) (modular_function_lifted_from_index p j 0)) (G.up (j + 1) (modular_function_lifted_from_index p j 1)) = 0 from
      orthogonality_of_lifted_group_elements h hG (distinct_cosets_dependence_pair zero_ne_one).equiv_extension_preserves_injectivity]
  have le : Le q fun E => eigendecomposition_data η l • gamma_condition W E := by
    obtain ⟨τ, t₀, t₁, t₂, fixed⟩ := hu.shift
    obtain ⟨-, sum_problem_instance_parameters, i₂⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (triple_independence (p := p) (j := j))
    have pl : exists_coloring_stabilizer_probabilistic_independence_bounds_3 (scaled_cardinality p l • gamma_condition W (modular_function_lifted_from_index p j 2) ⊞₂ u) :=
      stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer (Z := pair_height_add (modular_pair_from_lifted_values p j 0 1) (modular_function_lifted_from_index p j 2)) ((cf _).box _
        (((cf _).smul _ _ (W_Z_satisfies_predicate sum_problem_instance_parameters.1)).mono (Z_satisfies_property_with_shift _ _)) _ (hu.fix.mono (array_satisfies_property_with_shift _ _)))
      triple_independence.1
    have e := flow_commutes_with_group_action_probabilistic_independence_bounds_3 τ pl (scaled_length η l)
    rw [fixed, flow_shift_identity sum_problem_instance_parameters i₂.symm hu.fix (scaled_card_decomposition h ▸ le_add_self), scaled_card_decomposition h,
      add_tsub_cancel_right, hΦ.cut (hΦ.span_implies h hG), sp, ← h_equiv_4, smul_add_distributive, smul_add_distributive, smul_comm, smul_comm τ,
      W_equivariance τ sum_problem_instance_parameters.1, eqv τ _ u₀,
      gb_result τ _ u₁, t₀, t₁, t₂, op_commutativity, op_commutativity (_ • gamma_condition W _)] at e
    have u₃ : proper_analytic_action_data (pair_height_add (pair_height_add (modular_function_lifted_from_index p j 1) fun ω => modular_function_lifted_from_index p j 0 ω + modular_function_lifted_from_index p j 2 ω) (modular_function_lifted_from_index p j 2)) :=
      bijective_map_preserves_independent triple_independence (f := fun x => ((x.1.2, x.1.1 + x.2), x.2))
        (Function.bijective_iff_has_inverse.2
        ⟨fun x => ((x.1.2 - x.2, x.1.1), x.2), fun _ => by simp, fun _ => by simp⟩)
    have relation_B_unique := (indep_pair_iff_probabilistic_independence_bounds_3.1 (indep_pair_iff_probabilistic_independence_bounds_3.1 u₃).1).2.1
    obtain ⟨-, h_prob_indep_8, i₁⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (assoc_triple_swap (triple_independence (p := p) (j := j)))
    have c := fun {a b : W.M.F} (ha : stabilizer_of_coloring (modular_pair_from_lifted_values p j 0 2) a) (hb : stabilizer_of_coloring (modular_pair_from_lifted_values p j 0 2) b) =>
      dist_add_indep_eq i₁ a₁ b₁ ha hb
    have f₂ := ((cf _).smul (eigendecomposition_data η l) _ (W_Z_satisfies_predicate sum_problem_instance_parameters.1)).mono (Z_satisfies_property_with_shift (modular_function_lifted_from_index p j 0) _)
    have f₀ := (eqv.span_implies u₀).mono (array_satisfies_property_with_shift _ (modular_function_lifted_from_index p j 2))
    have f₁ := (eqv.span_implies relation_B_unique).mono (measurable_function_is_renaming (modular_pair_from_lifted_values p j 0 2) fun x => x.1 + x.2)
    have base : (q fun ω => modular_function_lifted_from_index p j 0 ω + modular_function_lifted_from_index p j 2 ω) ⊞₂ eigendecomposition_data η l • gamma_condition W (modular_function_lifted_from_index p j 2) =
        q (modular_function_lifted_from_index p j 0) ⊞₂ eigendecomposition_data η l • gamma_condition W (modular_function_lifted_from_index p j 2) := by
      rw [← dist_eq_zero, ← (c ((cf _).box _ f₁ _ f₂) ((cf _).box _ f₀ _ f₂)).1, (c f₁ f₂).2,
        (c f₀ f₂).2,
        ← e, dist_eq_zero, op_commutativity _ (q _), op_commutativity _ (q _)]
      exact (convolution_shift_lemma norm_squared_bound.eqv ((hG.G_up_properties h j.le_succ).2.2.1.smul (eigendecomposition_data η l)) u₃ (Z_is_equivalence.valid_implies_well_formed _ relation_B_unique)
        (eqv.span_implies relation_B_unique)).symm
    intro E E' hE
    obtain ⟨g, hg⟩ := equiv_basis_exists h_prob_indep_8 hE
    obtain rfl : loc_action g (modular_function_lifted_from_index p j 0) = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
    obtain rfl : loc_action g (modular_function_lifted_from_index p j 2) = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
    have := congrArg (g • ·) base
    simp only [smul_add_distributive] at this
    rwa [eqv g _ relation_B_unique, eqv g _ u₀, smul_comm, W_equivariance g sum_problem_instance_parameters.1] at this
  refine ⟨hψ, Z_is_equivalence, le, h_inner_prod_form, ?_, fun L hL => ?_⟩
  · have e : O.to_onnf_abbrev Φ = eigendecomposition_data η l • O.G' (single_finsupp_probabilistic_independence_bounds 1) ⊞₂ O.to_onnf_abbrev y := by
      rw [← O.T.O_map_smul, sp]
      exact (box_map_isometry_preserves_structure h hG O.T ((box_is_closed_and_compact h hG 1).1.smul _ _ (U 1))
        (h_equiv_4 ▸ relation_implies_membership_modular_pair_constructions (single_weight_in_box h hG 1 0 eqv le h_inner_prod_form))).2.1
    obtain ⟨weight_inverse_exists, transitive_via⟩ := O.relation_and_orthogonality_of_G_prime h hG 1 1
    have off : ∀ {x : W.M.F}, stabilizer_of_coloring (modular_function_lifted_from_index p j 0) x → (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) 1).bounded_prime_predicate W x := fun hx => by
      rw [mk_pair_via_embedding, map_one]
      exact second_membership_iff.2 (((coset_membership_single_index 0).indep_implies_determined hx).identity_lift_in_equivalence_class (by simp [encoding_injective_modular_pair_constructions]))
    have par := fun {x} hx => (relation_composition_modular_pair_constructions (x := x) weight_inverse_exists hx).relation_smul_left (eigendecomposition_data η l)
    rw [hΦ.to_onnf_abbrev, operator_T_N_F_good_function_structure, box_equivariant, ← F_gamma_d_commute_add hψ (ideal_restriction 0) (ideal_restriction 1) (teichmuller_nonzero 0), op_commutativity _ (O.to_onnf_abbrev y)] at e
    rw [h_equiv_4, ← coeff_of_single (j := j), ← dist_eq_zero, ← normed_smul_metric_space.valid_params_probabilistic_independence_bounds.shift_preserves_distance_orthogonal_shift_algebra (antipodal_smul weight_inverse_exists (eigendecomposition_data η l))
      (par (transitive_via _ (off successor_x)).1) (par ((relation_set_nonempty weight_inverse_exists).box _
        ((relation_set_nonempty weight_inverse_exists).smul _ _ (transitive_via _ (off (gb_result.span_implies u₀))).1) _
        (O.valuation_zero_on_filtration h hG hψ 1 1 (teichmuller_nonzero 0)).1)), dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := equiv_basis_exists u₀ hL
    have p₁ := weight_family_is_admissible (D := D) (j := j + 1)
      (weighted_function_satisfies_condition (η := η) (l := l) (j := j) (ϱ := eigendecomposition_data η l) hψ)
    have p₂ := weighted_function_satisfies_condition (η := η) (l := l) (j := j) (ϱ := eigendecomposition_data η l) (measurable_bdd_above_on_Ico.const (p := p) 0)
    rw [← eqv g _ u₀, ← weighted_sum_is_equidistributed _ g _ u₀, digit_weighted_with_piecewise_gamma, ← p₁.eqv g _ u₀, h_equiv_4]
    refine relation_invariant_under_sm g (le_antisymm (le_trans (shifted_distance_comparison fun t => ?_) hΦ.Z_satisfies_relation.le) (busemann_nonneg _ _ _))
    have hp : 3 ≤ p := by linarith [h.prime_bound_3]
    have x₀ := (cf _).smul t _ (dense_set_properties (W := W) u₀).2
    have x₁ := (cf _).smul t _ (dense_set_properties (W := W) u₁).2
    have pr : ∀ {a b : W.M.F}, is_nonpositive_on_special_set a → stabilizer_of_coloring (modular_function_lifted_from_index p j 1) a → is_nonpositive_on_special_set (a ⊞₂ t • weighted_sum_construction_probabilistic_independence_bounds W (j + 1) (modular_function_lifted_from_index p j 1)) →
        stabilizer_of_coloring (modular_function_lifted_from_index p j 0) b →
          preserves_truncation (modular_function_lifted_from_index p j 0) ((a ⊞₂ b) ⊞₂ t • binary_split_indicator W j) = b ⊞₂ t • weighted_sum_construction_probabilistic_independence_bounds W (j + 1) (modular_function_lifted_from_index p j 0) :=
      fun le_add_dup fa na' fb => by
        have h_eq_8 := (cf _).box _ fb _ x₀
        rw [binary_split_indicator, op_commutativity (weighted_sum_construction_probabilistic_independence_bounds W _ _), box_equivariant,
          (pythagorean_indep_families ind.symm le_add_dup ((dense_set_properties u₁).1.smul t) na' fa x₁ fb x₀).2.2,
          projection_ignores_independent_summand ind.symm (fun _ _ e => e) na' ((cf _).box _ fa _ x₁) h_eq_8, preserves_truncation,
          proj_of_mem_eq_self ((cf _).closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed _).2) h_eq_8]
    rw [← pr a₁ b₁ (((((O.lift_one_zero_up_succ h hG).smul h hG (eigendecomposition_data η l)).Z_satisfies_relation _ u₁).distribution_concentration_property u₁ hp
        (weighted_function_satisfies_condition ((measurable_bdd_above_on_Ico.const 0).smul _))).1 t) successor_x,
      ← pr ((weight_family_is_admissible p₂).valid_implies_well_formed _ u₁) ((weight_family_is_admissible (D := D) p₂).eqv.span_implies u₁)
        (((relation_reflexivity_modular_pair_constructions _ _).distribution_concentration_property u₁ hp p₂).1 t) (p₁.eqv.span_implies u₀), ← sp,
      op_commutativity (digit_weighted_sum D _ _ (modular_function_lifted_from_index p j 1))]
    exact ((proj_is_lipschitz_one ((cf _).closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed _).2)).dist_le_mul _ _).trans_eq (one_mul _)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
