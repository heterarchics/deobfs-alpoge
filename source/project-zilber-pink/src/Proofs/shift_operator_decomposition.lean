module

public import Proofs.flat_object_stabilizer_coloring

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.scaled_convolution_norm
open _root_.entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space probabilistic_independence_bounds probabilistic_independence_bounds.modular_pair_constructions
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {η l η' l' : ℝ} {D : dense_data_structure W} {G : divisibility_structure W j}

variable [W.IsDense] {O : valuation_lift_structure D η l G} (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {u Φ : W.M.F}
include h hG
theorem structure_good_function.split_step_identity (hΦ : structure_good_function O η' l' u Φ) : Φ ⊞₂ eigendecomposition_data η' l' • G.up (j + 1) (modular_function_lifted_from_index p j 2) =
    t_pow_r_eq _ even_embedding (swap_linear_equiv p j 1 2) • Φ ⊞₂ eigendecomposition_data η' l' • G.up (j + 1) (modular_function_lifted_from_index p j 1) := by
  have K := (box_is_closed_and_compact h hG (1 : transfer_structure_congruence p j)).1
  have mem := up_image_in_range h hG O 1
  have sc_from_growth := fun a => K.smul (eigendecomposition_data η' l') _ (mem a)
  have polynomial_growth_bound_bounded_type_annihilators_3 := fun {x y : W.M.F} (hx : x ∈ closure_approximable_set G 1) (hy : y ∈ closure_approximable_set G 1) => box_map_isometry_preserves_structure h hG O.T hx hy
  have e₀ : apply_group_element_at_index (swap_linear_equiv p j 1 2) 0 = single_finsupp_probabilistic_independence_bounds 0 := swap_linear_equiv_on_basis 1 2 0
  have e₁ : apply_group_element_at_index (swap_linear_equiv p j 1 2) 1 = single_finsupp_probabilistic_independence_bounds 2 := swap_linear_equiv_on_basis 1 2 1
  obtain ⟨hm, hgr, -⟩ := hΦ.move h hG (swap_linear_equiv p j 1 2)
  have hm' := closure_weighted_set.closure_subset_2 (closure_weighted_set.closure_transfer_across_spans h hG (span_pair_independent_of_indices (g' := 1) e₀ e₁) hm)
  have diagonalize_cover_result := closure_weighted_set.closure_subset_2 hΦ.wronskian_growth_bound
  have ideal_restriction := fun a => O.Z.orthogonal_set_is_nonempty.cone.smul (eigendecomposition_data η' l') _ (O.Z_property_of_G_prime h hG (teichmuller_nonzero a))
  have eventually_relation_at_top := fun a b =>
    O.Z.orthogonal_set_is_nonempty.cone.smul (eigendecomposition_data η' l') _ (commutator_in_subgroup O h hG (teichmuller_nonzero a) (teichmuller_nonzero b))
  obtain ⟨u₀, -, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1
    (triple_independence.comp (equiv_is_measurable (Equiv.prodAssoc _ _ _)) : proper_analytic_action_data (pair_height_add (modular_function_lifted_from_index p j 0) (modular_pair_from_lifted_values p j 1 2)))
  have f := fun a => (group_up_property h hG).eqv.span_implies (coset_membership_single_index a).equiv_extension_preserves_injectivity
  have cast_to_complex := fun {y y'} (hy : stabilizer_of_coloring (modular_pair_from_lifted_values p j 1 2) y) (hy' : stabilizer_of_coloring (modular_pair_from_lifted_values p j 1 2) y') =>
    (dist_add_indep_eq ind ((group_up_property h hG).valid_implies_well_formed _ u₀) (f 0) hy hy').2
  have f₁ := (f 1).mono (array_satisfies_property_with_shift _ (modular_function_lifted_from_index p j 2))
  have f₂ := (f 2).mono (Z_satisfies_property_with_shift (modular_function_lifted_from_index p j 1) _)
  have three_way_shifted_sum : ∀ a b c, (O.G' (single_finsupp_probabilistic_independence_bounds a) ⊞₂ O.G' (single_finsupp_probabilistic_independence_bounds b)) ⊞₂ O.G' (single_finsupp_probabilistic_independence_bounds c) =
      O.to_onnf_abbrev ((G.up (j + 1) (modular_function_lifted_from_index p j a) ⊞₂ G.up (j + 1) (modular_function_lifted_from_index p j b)) ⊞₂ G.up (j + 1) (modular_function_lifted_from_index p j c)) :=
    fun a b c => ((polynomial_growth_bound_bounded_type_annihilators_3 (K.box _ (mem a) _ (mem b)) (mem c)).2.1.trans
      (congrArg (· ⊞₂ _) (polynomial_growth_bound_bounded_type_annihilators_3 (mem a) (mem b)).2.1)).symm
  refine dist_eq_zero.1 ((polynomial_growth_bound_bounded_type_annihilators_3 (K.box _ diagonalize_cover_result _ (sc_from_growth 2)) (K.box _ hm' _ (sc_from_growth 1))).1.symm.trans ?_)
  rw [(polynomial_growth_bound_bounded_type_annihilators_3 diagonalize_cover_result (sc_from_growth 2)).2.1, (polynomial_growth_bound_bounded_type_annihilators_3 hm' (sc_from_growth 1)).2.1, O.T.O_map_smul, O.T.O_map_smul, dist_eq_zero]
  change O.to_onnf_abbrev _ ⊞₂ _ • O.G' (single_finsupp_probabilistic_independence_bounds 2) = O.to_onnf_abbrev _ ⊞₂ _ • O.G' (single_finsupp_probabilistic_independence_bounds 1)
  rw [hΦ.to_onnf_abbrev, hgr, e₀, e₁, operator_T_N_F_good_function_structure, operator_T_N_F_good_function_structure, F_gamma_d_commute_add (min_gap_measure_property η' l') (eventually_relation_at_top 0 1) (ideal_restriction 2) (teichmuller_nonzero 0),
    F_gamma_d_commute_add (min_gap_measure_property η' l') (eventually_relation_at_top 0 2) (ideal_restriction 1) (teichmuller_nonzero 0), ← box_equivariant, ← box_equivariant, three_way_shifted_sum, three_way_shifted_sum,
    ← cast_to_complex f₁ f₂, ← cast_to_complex f₂ f₁, op_commutativity (G.up _ (modular_function_lifted_from_index p j 1))]
theorem structure_good_function.split (hΦ : structure_good_function O η' l' u Φ) :
    Φ = eigendecomposition_data η' l' • G.up (j + 1) (modular_function_lifted_from_index p j 1) ⊞₂ preserves_truncation (modular_function_lifted_from_index p j 0) Φ := by
  have norm_squared_bound := scalar_mult_preserves_equidistribution (group_up_property h hG) (eigendecomposition_data η' l')
  have hfix := hΦ.span_implies h hG
  have σ₀ : loc_action (t_pow_r_eq _ even_embedding (swap_linear_equiv p j 1 2)) (modular_function_lifted_from_index p j 0) = modular_function_lifted_from_index p j 0 :=
    (map_commutes_with_apply _ _).trans (congrArg lift_to_zmod_p_pow (swap_linear_equiv_on_basis 1 2 0))
  have σ₁ : loc_action (t_pow_r_eq _ even_embedding (swap_linear_equiv p j 1 2)) (modular_function_lifted_from_index p j 1) = modular_function_lifted_from_index p j 2 :=
    (map_commutes_with_apply _ _).trans (congrArg lift_to_zmod_p_pow (swap_linear_equiv_on_basis 1 2 1))
  have numerator_block_neg : stabilizer_of_coloring (modular_pair_from_lifted_values p j 0 2) (t_pow_r_eq _ even_embedding (swap_linear_equiv p j 1 2) • Φ) := by
    rw [modular_pair_from_lifted_values, ← σ₀, ← σ₁]
    exact hfix.smul _
  have f₀ : stabilizer_of_coloring (modular_function_lifted_from_index p j 0) (preserves_truncation (modular_function_lifted_from_index p j 0) Φ) := (projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed _).1 (fixed_set_of_cocycle_nonempty_closed _).2 Φ).1
  have keep := barycenter_equivariance_probabilistic_independence_bounds_3 (t_pow_r_eq _ even_embedding (swap_linear_equiv p j 1 2)) (modular_function_lifted_from_index p j 0) Φ
  rw [σ₀, f₀ _ σ₀] at keep
  have e := congrArg (preserves_truncation (modular_pair_from_lifted_values p j 0 1)) (hΦ.split_step_identity h hG)
  rwa [op_commutativity, op_commutativity (_ • Φ),
    projection_ignores_independent_summand (indep_pair_iff_probabilistic_independence_bounds_3.1 triple_independence).2.2.symm (fun _ _ e => e)
      (norm_squared_bound.valid_implies_well_formed _ (coset_membership_single_index 2).equiv_extension_preserves_injectivity) (norm_squared_bound.eqv.span_implies (coset_membership_single_index 2).equiv_extension_preserves_injectivity) hfix, preserves_truncation,
    proj_of_mem_eq_self ((fixed_set_of_cocycle_nonempty_closed _).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed _).2) hfix,
    barycenter_eq_of_equivalent (Z := modular_pair_from_lifted_values p j 0 1) (Z' := modular_pair_from_lifted_values p j 1 0) (measurable_function_is_renaming _ Prod.swap)
      (measurable_function_is_renaming _ Prod.swap),
    projection_commutes_with_addition (indep_pair_iff_probabilistic_independence_bounds_3.1 (assoc_triple_swap triple_independence)).2.2 (array_satisfies_property_with_shift _ _)
      (norm_squared_bound.valid_implies_well_formed _ (coset_membership_single_index 1).equiv_extension_preserves_injectivity) (norm_squared_bound.eqv.span_implies (coset_membership_single_index 1).equiv_extension_preserves_injectivity) numerator_block_neg, ← keep] at e
theorem structure_good_function.lift (hΦ : structure_good_function O η' l' u Φ) (h' : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η' l') {a a' : ℝ → ℝ≥0}
    (hu : step_function_structure_matrix_step_filtration_foundations O (scaled_cardinality p l') a a' u) :
    O.Lift (eigendecomposition_data η' l') (min_gap_nnreal η' l') (transport_y_along_coloring (modular_function_lifted_from_index p j 0) (preserves_truncation (modular_function_lifted_from_index p j 0) Φ)) := by
  have hψ := min_gap_measure_property (p := p) η' l'
  have norm_squared_bound := scalar_mult_preserves_equidistribution (group_up_property h hG) (eigendecomposition_data η' l')
  have split := hΦ.split h hG
  obtain ⟨u₀, u₁, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (distinct_cosets_dependence_pair (p := p) (j := j) zero_ne_one).equiv_extension_preserves_injectivity
  have f₀ : stabilizer_of_coloring (modular_function_lifted_from_index p j 0) (preserves_truncation (modular_function_lifted_from_index p j 0) Φ) := (projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed _).1 (fixed_set_of_cocycle_nonempty_closed _).2 Φ).1
  obtain ⟨eqv, h_equiv_4⟩ := section_action_is_equiv_and_identity u₀ f₀
  set q₀ := preserves_truncation (modular_function_lifted_from_index p j 0) Φ
  set q := transport_y_along_coloring (modular_function_lifted_from_index p j 0) q₀
  have n₀ : is_nonpositive_on_special_set q₀ := (zero_iff_projection_zero _).2 (by
    rw [← (indep_box_projection_eq ind.symm (norm_squared_bound.valid_implies_well_formed _ u₁) (norm_squared_bound.eqv.span_implies u₁) f₀).1, ← split]
    exact (zero_iff_projection_zero _).1 hΦ.valid_implies_well_formed)
  have Z_is_equivalence : eqv_and_measurable_structure q := ⟨eqv, fun L hL => by
    obtain ⟨g, rfl⟩ := modular_pair_constructions.equiv_basis_exists u₀ hL
    rw [← eqv g _ u₀, h_equiv_4]
    exact n₀.g g⟩
  have phi_from_scaled := O.Z_property_of_G_prime h hG (teichmuller_nonzero (p := p) (j := j) 0)
  have h_inner_prod_form : ∀ L, proper_analytic_action_data L → fin_sum_inclusion (q L) (G.up (j + 1) L) = eigendecomposition_data η' l' * (j * log_ratio_expr η) := fun L hL => by
    obtain ⟨g, rfl⟩ := modular_pair_constructions.equiv_basis_exists u₀ hL
    rw [← eqv g _ u₀, ← (group_up_property h hG).eqv g _ u₀, smul_preserves_distance, h_equiv_4,
      ← indep_add_left_cancels ind.symm (norm_squared_bound.valid_implies_well_formed _ u₁) (norm_squared_bound.eqv.span_implies u₁) f₀ ((group_up_property h hG).eqv.span_implies u₀), ← split]
    refine (box_map_isometry_preserves_structure h hG O.T (closure_weighted_set.closure_subset_2 hΦ.wronskian_growth_bound) (up_image_in_range h hG O 1 0)).2.2.symm.trans ?_
    have weight_inverse_exists := O.Z.weight_inverse_exists hψ (lapply_is_additive 0) (d := reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p j)) (by simp [coeff_of_single])
    have eventually_relation_at_top := O.Z.orthogonal_set_is_nonempty.cone.smul (eigendecomposition_data η' l') _
      (commutator_in_subgroup O h hG (teichmuller_nonzero 0) (teichmuller_nonzero 1))
    change fin_sum_inclusion (O.to_onnf_abbrev Φ) (O.G' (single_finsupp_probabilistic_independence_bounds 0)) = _
    rw [hΦ.to_onnf_abbrev, operator_T_N_F_good_function_structure, hermitian_trace_form_symmetric, normed_smul_metric_space.valid_params_probabilistic_independence_bounds.additive_pairing weight_inverse_exists (F_gamma_d_H_lapply_relation hψ eventually_relation_at_top (by simp [coeff_of_single]))
        (F_gamma_d_H_lapply_relation hψ phi_from_scaled (by simp [coeff_of_single])), (phi_from_scaled.is_orthogonal_to_span_generalized hψ).1 _ (teichmuller_nonzero 0), inner_smul_right_normed_cone_structure,
      op_commutativity, inner_op_left, quadratic_form_invariant_under_O, up_embedded_norm_squared h hG u₀,
      show fin_sum_inclusion (O.G' (single_finsupp_probabilistic_independence_bounds 0)) (O.G' (single_finsupp_probabilistic_independence_bounds 1)) = _ from
        (box_map_isometry_preserves_structure h hG O.T (up_image_in_range h hG O 1 0) (up_image_in_range h hG O 1 1)).2.2]
    simp [show fin_sum_inclusion (G.up (j + 1) (lift_to_zmod_p_pow (apply_group_element_at_index 1 0))) (G.up (j + 1) (lift_to_zmod_p_pow (apply_group_element_at_index 1 1))) = 0 from
      orthogonality_of_lifted_group_elements h hG (distinct_cosets_dependence_pair zero_ne_one).equiv_extension_preserves_injectivity]
  have le : Le q fun E => eigendecomposition_data η' l' • gamma_condition W E := by
    obtain ⟨τ, t₀, t₁, t₂, fixed⟩ := hu.shift
    obtain ⟨-, sum_problem_instance_parameters, i₂⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (triple_independence (p := p) (j := j))
    have plus := stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer (Z := pair_height_add (modular_pair_from_lifted_values p j 0 1) (modular_function_lifted_from_index p j 2))
        ((fixed_set_of_cocycle_nonempty_closed _).1.box _
          (((fixed_set_of_cocycle_nonempty_closed _).1.smul (scaled_cardinality p l') _ (W_Z_satisfies_predicate sum_problem_instance_parameters.1)).mono (Z_satisfies_property_with_shift _ _)) _
          (hu.fix.mono (array_satisfies_property_with_shift _ _))) triple_independence.1
    have e := flow_commutes_with_group_action_probabilistic_independence_bounds_3 τ plus (scaled_length η' l')
    rw [fixed, flow_shift_identity sum_problem_instance_parameters i₂.symm hu.fix (scaled_card_decomposition h' ▸ le_add_self), scaled_card_decomposition h',
      add_tsub_cancel_right, hΦ.cut (hΦ.span_implies h hG), split, ← h_equiv_4, smul_add_distributive, smul_add_distributive, smul_comm,
      smul_comm τ, W_equivariance τ sum_problem_instance_parameters.1, eqv τ _ u₀, (group_up_property h hG).eqv τ _ u₁, t₀, t₁, t₂, op_commutativity,
      op_commutativity (_ • gamma_condition W _)] at e
    have u₃ : proper_analytic_action_data (pair_height_add (pair_height_add (modular_function_lifted_from_index p j 1) fun ω => modular_function_lifted_from_index p j 0 ω + modular_function_lifted_from_index p j 2 ω) (modular_function_lifted_from_index p j 2)) :=
      bijective_map_preserves_independent triple_independence (f := fun x => ((x.1.2, x.1.1 + x.2), x.2))
        (Function.bijective_iff_has_inverse.2
          ⟨fun x => ((x.1.2 - x.2, x.1.1), x.2), fun _ => by simp, fun _ => by simp⟩)
    have relation_B_unique := (indep_pair_iff_probabilistic_independence_bounds_3.1 (indep_pair_iff_probabilistic_independence_bounds_3.1 u₃).1).2.1
    have sh := convolution_shift_lemma norm_squared_bound.eqv ((hG.G_up_properties h j.le_succ).2.2.1.smul (eigendecomposition_data η' l')) u₃
      (Z_is_equivalence.valid_implies_well_formed _ relation_B_unique) (eqv.span_implies relation_B_unique)
    obtain ⟨-, h_prob_indep_8, i₁⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (assoc_triple_swap (triple_independence (p := p) (j := j)))
    have main_upper_bound_expression : stabilizer_of_coloring (modular_pair_from_lifted_values p j 0 2) (eigendecomposition_data η' l' • gamma_condition W (modular_function_lifted_from_index p j 2)) :=
      ((fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ (W_Z_satisfies_predicate sum_problem_instance_parameters.1)).mono (Z_satisfies_property_with_shift _ _)
    have scale_integer_matrix := (eqv.span_implies u₀).mono (array_satisfies_property_with_shift _ (modular_function_lifted_from_index p j 2))
    have h_stabilizer_fixed_pt_7 := (eqv.span_implies relation_B_unique).mono (measurable_function_is_renaming (modular_pair_from_lifted_values p j 0 2) fun x => x.1 + x.2)
    have cancel := fun {y y'} => fun hy hy' =>
      dist_add_indep_eq i₁ (y := y) (y' := y') (norm_squared_bound.valid_implies_well_formed _ u₁) (norm_squared_bound.eqv.span_implies u₁) hy hy'
    have base : (q fun ω => modular_function_lifted_from_index p j 0 ω + modular_function_lifted_from_index p j 2 ω) ⊞₂ eigendecomposition_data η' l' • gamma_condition W (modular_function_lifted_from_index p j 2) =
        q (modular_function_lifted_from_index p j 0) ⊞₂ eigendecomposition_data η' l' • gamma_condition W (modular_function_lifted_from_index p j 2) := by
      rw [← dist_eq_zero,
        ← (cancel ((fixed_set_of_cocycle_nonempty_closed _).1.box _ h_stabilizer_fixed_pt_7 _ main_upper_bound_expression) ((fixed_set_of_cocycle_nonempty_closed _).1.box _ scale_integer_matrix _ main_upper_bound_expression)).1,
        (cancel h_stabilizer_fixed_pt_7 main_upper_bound_expression).2, (cancel scale_integer_matrix main_upper_bound_expression).2, ← e, dist_eq_zero, op_commutativity _ (q _), op_commutativity _ (q _)]
      exact sh.symm
    intro E E' hE
    obtain ⟨g, hg⟩ := modular_pair_constructions.equiv_basis_exists h_prob_indep_8 hE
    obtain rfl : loc_action g (modular_function_lifted_from_index p j 0) = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
    obtain rfl : loc_action g (modular_function_lifted_from_index p j 2) = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
    have := congrArg (g • ·) base
    simp only [smul_add_distributive] at this
    rwa [eqv g _ relation_B_unique, eqv g _ u₀, smul_comm, W_equivariance g sum_problem_instance_parameters.1] at this
  refine ⟨hψ, Z_is_equivalence, le, h_inner_prod_form, ?_, fun L hL => ?_⟩
  · have map_int_poly_to_rat : q₀ ∈ closure_approximable_set G 1 := h_equiv_4 ▸ relation_implies_membership_modular_pair_constructions (single_weight_in_box h hG 1 0 eqv le h_inner_prod_form)
    have mG := (box_is_closed_and_compact h hG (1 : transfer_structure_congruence p j)).1.smul (eigendecomposition_data η' l') _ (up_image_in_range h hG O 1 1)
    have e : O.to_onnf_abbrev Φ = eigendecomposition_data η' l' • O.G' (single_finsupp_probabilistic_independence_bounds 1) ⊞₂ O.to_onnf_abbrev q₀ := by
      rw [← O.T.O_map_smul, split]
      exact (box_map_isometry_preserves_structure h hG O.T mG map_int_poly_to_rat).2.1
    obtain ⟨weight_inverse_exists, transitive_via⟩ := O.relation_and_orthogonality_of_G_prime h hG 1 1
    have off : ∀ {y : W.M.F}, stabilizer_of_coloring (modular_function_lifted_from_index p j 0) y → (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) 1).bounded_prime_predicate W y := fun hy => by
      rw [mk_pair_via_embedding, map_one]
      exact second_membership_iff.2 (((coset_membership_single_index 0).indep_implies_determined hy).identity_lift_in_equivalence_class (by simp [encoding_injective_modular_pair_constructions]))
    have par := fun {y} hy => (relation_composition_modular_pair_constructions (x := y) weight_inverse_exists hy).relation_smul_left (eigendecomposition_data η' l')
    have k₀ := (relation_set_nonempty weight_inverse_exists).smul (eigendecomposition_data η' l') _ (transitive_via _ (off ((group_up_property h hG).eqv.span_implies u₀))).1
    have k₁ := (O.valuation_zero_on_filtration h hG hψ 1 1 (teichmuller_nonzero (j := j) 0)).1
    have ideal_restriction := fun a => O.Z.orthogonal_set_is_nonempty.cone.smul (eigendecomposition_data η' l') _ (O.Z_property_of_G_prime h hG (teichmuller_nonzero a))
    rw [hΦ.to_onnf_abbrev, operator_T_N_F_good_function_structure, box_equivariant, ← F_gamma_d_commute_add hψ (ideal_restriction 0) (ideal_restriction 1) (teichmuller_nonzero 0),
      op_commutativity _ (O.to_onnf_abbrev q₀)] at e
    rw [h_equiv_4, ← coeff_of_single (j := j), ← dist_eq_zero, ← normed_smul_metric_space.valid_params_probabilistic_independence_bounds.shift_preserves_distance_orthogonal_shift_algebra (antipodal_smul weight_inverse_exists (eigendecomposition_data η' l'))
      (par (transitive_via _ (off f₀)).1) (par ((relation_set_nonempty weight_inverse_exists).box _ k₀ _ k₁)), dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := modular_pair_constructions.equiv_basis_exists u₀ hL
    have p₁ := weight_family_is_admissible (D := D) (j := j + 1)
      (weighted_function_satisfies_condition (η := η) (l := l) (j := j) (ϱ := eigendecomposition_data η' l') hψ)
    have p₂ := weighted_function_satisfies_condition (η := η) (l := l) (j := j) (ϱ := eigendecomposition_data η' l') (measurable_bdd_above_on_Ico.const (p := p) 0)
    rw [← eqv g _ u₀, ← weighted_sum_is_equidistributed _ g _ u₀, digit_weighted_with_piecewise_gamma, ← p₁.eqv g _ u₀, h_equiv_4]
    refine modular_pair_constructions.relation_invariant_under_sm g
      (le_antisymm (le_trans (shifted_distance_comparison fun t => ?_) hΦ.Z_satisfies_relation.le) (busemann_nonneg _ _ _))
    have hp : 3 ≤ p := by linarith [h.prime_bound_3]
    have x₀ := (fixed_set_of_cocycle_nonempty_closed _).1.smul t _ (dense_set_properties (W := W) u₀).2
    have x₁ := (fixed_set_of_cocycle_nonempty_closed _).1.smul t _ (dense_set_properties (W := W) u₁).2
    have pr : ∀ {x y : W.M.F}, is_nonpositive_on_special_set x → stabilizer_of_coloring (modular_function_lifted_from_index p j 1) x → is_nonpositive_on_special_set (x ⊞₂ t • weighted_sum_construction_probabilistic_independence_bounds W (j + 1) (modular_function_lifted_from_index p j 1)) →
        stabilizer_of_coloring (modular_function_lifted_from_index p j 0) y →
          preserves_truncation (modular_function_lifted_from_index p j 0) ((x ⊞₂ y) ⊞₂ t • binary_split_indicator W j) = y ⊞₂ t • weighted_sum_construction_probabilistic_independence_bounds W (j + 1) (modular_function_lifted_from_index p j 0) :=
      fun iterate_99 fx proj_onto_config_range_eq successor_x => by
        have h_exists_3 := (fixed_set_of_cocycle_nonempty_closed _).1.box _ successor_x _ x₀
        rw [binary_split_indicator, op_commutativity (weighted_sum_construction_probabilistic_independence_bounds W _ _), box_equivariant,
          (pythagorean_indep_families ind.symm iterate_99 ((dense_set_properties u₁).1.smul t) proj_onto_config_range_eq fx x₁ successor_x x₀).2.2,
          projection_ignores_independent_summand ind.symm (fun _ _ e => e) proj_onto_config_range_eq ((fixed_set_of_cocycle_nonempty_closed _).1.box _ fx _ x₁) h_exists_3, preserves_truncation,
          proj_of_mem_eq_self ((fixed_set_of_cocycle_nonempty_closed _).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed _).2) h_exists_3]
    have l_sq_le_g := ((O.lift_one_zero_up_succ h hG).smul h hG (eigendecomposition_data η' l')).Z_satisfies_relation _ u₁
    rw [← pr (norm_squared_bound.valid_implies_well_formed _ u₁) (norm_squared_bound.eqv.span_implies u₁)
        ((l_sq_le_g.distribution_concentration_property u₁ hp (weighted_function_satisfies_condition ((measurable_bdd_above_on_Ico.const 0).smul _))).1 t) f₀,
      ← pr ((weight_family_is_admissible p₂).valid_implies_well_formed _ u₁) ((weight_family_is_admissible (D := D) p₂).eqv.span_implies u₁)
        (((relation_reflexivity_modular_pair_constructions _ _).distribution_concentration_property u₁ hp p₂).1 t) (p₁.eqv.span_implies u₀), ← split,
      op_commutativity (digit_weighted_sum D _ _ (modular_function_lifted_from_index p j 1))]
    exact ((proj_is_lipschitz_one ((fixed_set_of_cocycle_nonempty_closed (modular_function_lifted_from_index p j 0)).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed _).2)).dist_le_mul _ _).trans_eq
      (one_mul _)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.scaled_convolution_norm
