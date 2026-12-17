module

public import Proofs.modular_pair_constructions_2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {η l : ℝ} {D : dense_data_structure W} {G : modular_function_space W j}

theorem derivation_conjugation_existence {Γ : Type} [Fintype Γ] {E E' : product_finite_type → Γ} (h : uniform_random_variable E) (h' : uniform_random_variable E') : ∃ g : equiv_relabeling_as_monodromy_matrix, loc_rename g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm

theorem relation_preserved_under_group_action_modular_pair_constructions (g : equiv_relabeling_as_monodromy_matrix) {Ξ x y : W.M.F} (h : witt_congruence_pair Ξ x y) : witt_congruence_pair (g • Ξ) (g • x) (g • y) :=
  le_antisymm ((distance_monotone_inequality fun t => by rw [← smul_comm, ← smul_add_2, ← smul_add_2, _root_.dist_smul]).trans_eq h)
    (seminorm_nonneg_probabilistic_independence_bounds _ _ _)

variable [W.IsDense] {O : valuation_lift_structure D η l G} (h : sieve_parameter_conditions p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {u Φ : W.M.F}
include h hG
theorem structure_good_function.up_succ_decomposition_operator_norm_indicator_properties (hΦ : structure_good_function O u Φ) : Φ ⊞₂ upper_endpoint_nnreal η l • G.up (j + 1) (modular_function_lifted_from_index p j 2) =
    valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding (swap_indices p j 1 2) • Φ ⊞₂ upper_endpoint_nnreal η l • G.up (j + 1) (modular_function_lifted_from_index p j 1) := by
  have s₀ : step_update (swap_indices p j 1 2) 0 = single_finsupp_probabilistic_independence_bounds 0 := swap_indices_single 1 2 0
  have s₁ : step_update (swap_indices p j 1 2) 1 = single_finsupp_probabilistic_independence_bounds 2 := swap_indices_single 1 2 1
  obtain ⟨m, full_step_window_sub, -⟩ := hΦ.move h hG (swap_indices p j 1 2)
  have m' := closure_of_finsupp_set.closure_subset_range (closure_of_finsupp_set.span_scaled_image h hG (span_pair_equality (g' := 1) s₀ s₁) m)
  have cone := (range_is_closed_set h hG (1 : transfer_structure_congruence p j)).1
  have mG := fun a => cone.smul (upper_endpoint_nnreal η l) _ (up_maps_into_set h hG O 1 a)
  have ideal_restriction := fun a => O.Z.invariant_set_is_open.cone.smul (upper_endpoint_nnreal η l) _ (O.nonzero_elem_has_nonzero_measure h hG (nonzero_on_basis a))
  have eventually_relation_at_top := fun a b => O.Z.invariant_set_is_open.cone.smul (upper_endpoint_nnreal η l) _ (Z_of_G_prime_sum O h hG (nonzero_on_basis a) (nonzero_on_basis b))
  have V : ∀ a b c, (O.G' (single_finsupp_probabilistic_independence_bounds a) ⊞₂ O.G' (single_finsupp_probabilistic_independence_bounds b)) ⊞₂ O.G' (single_finsupp_probabilistic_independence_bounds c) =
      O.full_step_window_sub ((G.up (j + 1) (modular_function_lifted_from_index p j a) ⊞₂ G.up (j + 1) (modular_function_lifted_from_index p j b)) ⊞₂ G.up (j + 1) (modular_function_lifted_from_index p j c)) := fun a b c => by
    have mem := up_maps_into_set h hG O 1
    exact ((map_preserves_dist_and_structure h hG O.T (cone.box _ (mem a) _ (mem b)) (mem c)).2.1.trans
      (congrArg (· ⊞₂ _) (map_preserves_dist_and_structure h hG O.T (mem a) (mem b)).2.1)).symm
  obtain ⟨u₀, u₁₂, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (ternary_relation_holds.comp (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.prodAssoc _ _ _)) :
    uniform_random_variable (prod_mk_2 (modular_function_lifted_from_index p j 0) (pair_zmod_lift p j 1 2)))
  have assoc := fun {y y'} => fun hy hy' =>
    (isometry_and_assoc_independent ind (y := y) (y' := y') ((G_up_j_plus_1_property h hG).phi_satisfies_property _ u₀) ((G_up_j_plus_1_property h hG).eqv.holds_operator_norm_indicator_properties u₀) hy hy').2
  have f₁ := ((G_up_j_plus_1_property h hG).eqv.holds_operator_norm_indicator_properties (singleton_relation 1).pair_AD_satisfies).mono (relation_left_projection _ (modular_function_lifted_from_index p j 2))
  have f₂ := ((G_up_j_plus_1_property h hG).eqv.holds_operator_norm_indicator_properties (singleton_relation 2).pair_AD_satisfies).mono (relation_right_projection (modular_function_lifted_from_index p j 1) _)
  refine dist_eq_zero.1 ((map_preserves_dist_and_structure h hG O.T (cone.box _ (closure_of_finsupp_set.closure_subset_range hΦ.curry_pair) _ (mG 2))
    (cone.box _ m' _ (mG 1))).1.symm.trans ?_)
  rw [(map_preserves_dist_and_structure h hG O.T (closure_of_finsupp_set.closure_subset_range hΦ.curry_pair) (mG 2)).2.1, (map_preserves_dist_and_structure h hG O.T m' (mG 1)).2.1, O.T.limit_map_preserves_smul, O.T.limit_map_preserves_smul,
    dist_eq_zero]
  change O.full_step_window_sub _ ⊞₂ _ • O.G' (single_finsupp_probabilistic_independence_bounds 2) = O.full_step_window_sub _ ⊞₂ _ • O.G' (single_finsupp_probabilistic_independence_bounds 1)
  rw [hΦ.full_step_window_sub, full_step_window_sub, s₀, s₁, operator_T_N_F_good_function_structure, operator_T_N_F_good_function_structure, filter_add_commute_two (indicator_identity η l) (eventually_relation_at_top 0 1) (ideal_restriction 2) (nonzero_on_basis 0),
    filter_add_commute_two (indicator_identity η l) (eventually_relation_at_top 0 2) (ideal_restriction 1) (nonzero_on_basis 0), ← smul_sup_x, ← smul_sup_x, V, V, ← assoc f₁ f₂,
    ← assoc f₂ f₁, add2_comm (G.up _ (modular_function_lifted_from_index p j 1))]

theorem structure_good_function.split (hΦ : structure_good_function O u Φ) : Φ = upper_endpoint_nnreal η l • G.up (j + 1) (modular_function_lifted_from_index p j 1) ⊞₂ proj_onto_config_range (modular_function_lifted_from_index p j 0) Φ := by
  have fix := hΦ.holds_operator_norm_indicator_properties h hG
  have norm_squared_bound := equiv_smul_nonneg (G_up_j_plus_1_property h hG) (upper_endpoint_nnreal η l)
  have t₀ : loc_rename (valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding (swap_indices p j 1 2)) (modular_function_lifted_from_index p j 0) = modular_function_lifted_from_index p j 0 := (module_equiv_commutes _ _).trans (congrArg lift_to_zmod_p_pow (swap_indices_single 1 2 0))
  have t₁ : loc_rename (valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding (swap_indices p j 1 2)) (modular_function_lifted_from_index p j 1) = modular_function_lifted_from_index p j 2 := (module_equiv_commutes _ _).trans (congrArg lift_to_zmod_p_pow (swap_indices_single 1 2 1))
  have fix' : stabilizer_of_fixed_point (pair_zmod_lift p j 0 2) (valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding (swap_indices p j 1 2) • Φ) := by
    rw [pair_zmod_lift, ← t₀, ← t₁]
    exact fix.smul _
  have e := congrArg (proj_onto_config_range (pair_zmod_lift p j 0 1)) (hΦ.up_succ_decomposition_operator_norm_indicator_properties h hG)
  have cone := config_range_nonempty_closed (X := W.M.F) (pair_zmod_lift p j 0 1)
  rw [add2_comm, add2_comm (_ • Φ), proj_add_independent_right (indep_pair_iff_probabilistic_independence_bounds_2.1 ternary_relation_holds).2.2.symm (fun _ _ e => e)
      (norm_squared_bound.phi_satisfies_property _ (singleton_relation 2).pair_AD_satisfies) (norm_squared_bound.eqv.holds_operator_norm_indicator_properties (singleton_relation 2).pair_AD_satisfies) fix, proj_onto_config_range, proj_of_mem_eq_self (cone.1.cone_is_star_convex cone.2) fix,
    barycenter_well_defined (Z := pair_zmod_lift p j 0 1) (Z' := pair_zmod_lift p j 1 0) (relation_composition_right _ Prod.swap) (relation_composition_right _ Prod.swap),
    proj_add_independent_left (indep_pair_iff_probabilistic_independence_bounds_2.1 (assoc_reorder_triple ternary_relation_holds)).2.2 (relation_left_projection _ _) (norm_squared_bound.phi_satisfies_property _ (singleton_relation 1).pair_AD_satisfies)
      (norm_squared_bound.eqv.holds_operator_norm_indicator_properties (singleton_relation 1).pair_AD_satisfies) fix'] at e
  have keep := barycenter_equivariance_probabilistic_independence_bounds_2 (valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding (swap_indices p j 1 2)) (modular_function_lifted_from_index p j 0) Φ
  have f₀ : stabilizer_of_fixed_point (modular_function_lifted_from_index p j 0) (proj_onto_config_range (modular_function_lifted_from_index p j 0) Φ) := (projection_properties_probabilistic_independence_bounds_2 (config_range_nonempty_closed _).1 (config_range_nonempty_closed _).2 Φ).1
  rw [t₀, f₀ _ t₀] at keep
  rwa [← keep] at e

theorem structure_good_function.lift (hΦ : structure_good_function O u Φ) {a a' : ℝ → ℝ≥0} (hu : step_function_structure_matrix_step_filtration_foundations O (main_comparison p l) a a' u) :
    O.Lift (upper_endpoint_nnreal η l) (eval_at_gen_hom η l) (transport_point_along_coloring (modular_function_lifted_from_index p j 0) (proj_onto_config_range (modular_function_lifted_from_index p j 0) Φ)) := by
  have split := hΦ.split h hG
  set q₀ := proj_onto_config_range (modular_function_lifted_from_index p j 0) Φ
  have hψ := indicator_identity (p := p) η l
  have g₀ := pair_relation_modular_pair_constructions (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 g₀.pair_AD_satisfies
  have f₀ : stabilizer_of_fixed_point (modular_function_lifted_from_index p j 0) q₀ := (projection_properties_probabilistic_independence_bounds_2 (config_range_nonempty_closed _).1 (config_range_nonempty_closed _).2 Φ).1
  obtain ⟨eqv, h_equiv_4⟩ := equiv_and_proj_fixed_point u₀ f₀
  set q := transport_point_along_coloring (modular_function_lifted_from_index p j 0) q₀
  have norm_squared_bound := equiv_smul_nonneg (G_up_j_plus_1_property h hG) (upper_endpoint_nnreal η l)
  have n₀ : is_nonpositive_on_special_set q₀ := by
    rw [zero_canonical_projection_iff, ← (norm_and_null_independent_shift ind.symm (norm_squared_bound.phi_satisfies_property _ u₁) (norm_squared_bound.eqv.holds_operator_norm_indicator_properties u₁) f₀).1, ← split, ← zero_canonical_projection_iff]
    exact hΦ.phi_satisfies_property
  have Z_equiv : eqv_and_measurable_structure q := ⟨eqv, fun L hL => by
    obtain ⟨g, rfl⟩ := derivation_conjugation_existence u₀ hL
    rw [← eqv g _ u₀, h_equiv_4]
    exact n₀.g g⟩
  have eval_with_bound := O.nonzero_elem_has_nonzero_measure h hG (nonzero_on_basis (p := p) (j := j) 0)
  have h_inner_prod_form : ∀ L, uniform_random_variable L → inner_product_form (q L) (G.up (j + 1) L) = upper_endpoint_nnreal η l * (j * kernel_weight η) := fun L hL => by
    obtain ⟨g, rfl⟩ := derivation_conjugation_existence u₀ hL
    rw [← eqv g _ u₀, ← (G_up_j_plus_1_property h hG).eqv g _ u₀, smul_invariant_pairing, h_equiv_4,
      ← indep_component_cancellation ind.symm (norm_squared_bound.phi_satisfies_property _ u₁) (norm_squared_bound.eqv.holds_operator_norm_indicator_properties u₁) f₀ ((G_up_j_plus_1_property h hG).eqv.holds_operator_norm_indicator_properties u₀), ← split]
    refine (map_preserves_dist_and_structure h hG O.T (closure_of_finsupp_set.closure_subset_range hΦ.curry_pair) (up_maps_into_set h hG O 1 0)).2.2.symm.trans ?_
    have H_dominates_image := O.Z.H_dominates_image hψ (finsupp_lapply_property 0) (d := reduce_mod_p_probabilistic_independence_bounds_2 (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p j)) (by simp [single_image])
    change inner_product_form (O.full_step_window_sub Φ) (O.G' (single_finsupp_probabilistic_independence_bounds 0)) = _
    rw [hΦ.full_step_window_sub, operator_T_N_F_good_function_structure, dist_symm_normed_cone_structure, normed_smul_metric_space.sieve_parameter_conditions.inner_add_le_right H_dominates_image
        (filter_add_commute_single hψ (O.Z.invariant_set_is_open.cone.smul _ _ (Z_of_G_prime_sum O h hG (nonzero_on_basis 0) (nonzero_on_basis 1)))
          (by simp [single_image])) (filter_add_commute_single hψ eval_with_bound (by simp [single_image])), (eval_with_bound.invariant_extends_to_all_levels hψ).1 _ (nonzero_on_basis 0),
      bregman_smul_right, add2_comm, inner_infop_first_arg, operator_preserves_norm, G_up_norm_squared h hG u₀,
      show inner_product_form (O.G' (single_finsupp_probabilistic_independence_bounds 0)) (O.G' (single_finsupp_probabilistic_independence_bounds 1)) = _ from (map_preserves_dist_and_structure h hG O.T (up_maps_into_set h hG O 1 0) (up_maps_into_set h hG O 1 1)).2.2]
    simp [show inner_product_form (G.up (j + 1) (lift_to_zmod_p_pow (step_update 1 0))) (G.up (j + 1) (lift_to_zmod_p_pow (step_update 1 1))) = 0 from G_up_orthogonality h hG g₀.pair_AD_satisfies]
  have le : Le q fun E => upper_endpoint_nnreal η l • kernel_quotient_path_construction W E := by
    obtain ⟨τ, t₀, t₁, t₂, fixed⟩ := hu.shift
    obtain ⟨-, sum_problem_instance_parameters, i₂⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (ternary_relation_holds (p := p) (j := j))
    have plus : exists_coloring_stabilizer_probabilistic_independence_bounds_2 (main_comparison p l • kernel_quotient_path_construction W (modular_function_lifted_from_index p j 2) ⊞₂ u) := stabilizer_of_fixed_point.satisfies_loc_implies_periodic (Z := prod_mk_2 (pair_zmod_lift p j 0 1) (modular_function_lifted_from_index p j 2))
      ((config_range_nonempty_closed _).1.box _ (((config_range_nonempty_closed _).1.smul _ _ (satisfies_probabilistic_independence_bounds_2 sum_problem_instance_parameters.1)).mono (relation_right_projection _ _)) _
        (hu.fix.mono (relation_left_projection _ _))) ternary_relation_holds.1
    have e := flow_commutes_with_group_action_probabilistic_independence_bounds_2 τ plus (root_element η l)
    rw [fixed, flow_shift_decomposition_probabilistic_independence_bounds sum_problem_instance_parameters i₂.symm hu.fix (transforms_valuation_uniqueness h ▸ le_add_self), transforms_valuation_uniqueness h, add_tsub_cancel_right,
      hΦ.cut (hΦ.holds_operator_norm_indicator_properties h hG), split, ← h_equiv_4, smul_add_2, smul_add_2, smul_comm, smul_comm τ, group_action_on τ sum_problem_instance_parameters.1, eqv τ _ u₀,
      (G_up_j_plus_1_property h hG).eqv τ _ u₁, t₀, t₁, t₂, add2_comm, add2_comm (_ • kernel_quotient_path_construction W _)] at e
    have u₃ : uniform_random_variable (prod_mk_2 (prod_mk_2 (modular_function_lifted_from_index p j 1) fun ω => modular_function_lifted_from_index p j 0 ω + modular_function_lifted_from_index p j 2 ω) (modular_function_lifted_from_index p j 2)) :=
      bijective_image_preserves_property ternary_relation_holds (f := fun x => ((x.1.2, x.1.1 + x.2), x.2)) (Function.bijective_iff_has_inverse.2
        ⟨fun x => ((x.1.2 - x.2, x.1.1), x.2), fun _ => by simp, fun _ => by simp⟩)
    have valuation_subalgebra_well_defined := (indep_pair_iff_probabilistic_independence_bounds_2.1 (indep_pair_iff_probabilistic_independence_bounds_2.1 u₃).1).2.1
    have sh := boxproduct_shift_lemma norm_squared_bound.eqv ((hG.G_up_n_properties h j.le_succ).2.2.1.smul (upper_endpoint_nnreal η l)) u₃ (Z_equiv.phi_satisfies_property _ valuation_subalgebra_well_defined) (eqv.holds_operator_norm_indicator_properties valuation_subalgebra_well_defined)
    obtain ⟨-, h_prob_indep, i₁⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (assoc_reorder_triple (ternary_relation_holds (p := p) (j := j)))
    have main_upper_bound_expression : stabilizer_of_fixed_point (pair_zmod_lift p j 0 2) (upper_endpoint_nnreal η l • kernel_quotient_path_construction W (modular_function_lifted_from_index p j 2)) :=
      ((config_range_nonempty_closed _).1.smul _ _ (satisfies_probabilistic_independence_bounds_2 sum_problem_instance_parameters.1)).mono (relation_right_projection _ _)
    have scale_integer_matrix : stabilizer_of_fixed_point (pair_zmod_lift p j 0 2) (q (modular_function_lifted_from_index p j 0)) := (eqv.holds_operator_norm_indicator_properties u₀).mono (relation_left_projection _ _)
    have h_stabilizer_fixed_pt_3 : stabilizer_of_fixed_point (pair_zmod_lift p j 0 2) (q fun ω => modular_function_lifted_from_index p j 0 ω + modular_function_lifted_from_index p j 2 ω) :=
      (eqv.holds_operator_norm_indicator_properties valuation_subalgebra_well_defined).mono (relation_composition_right (pair_zmod_lift p j 0 2) fun x => x.1 + x.2)
    have cancel := fun {y y'} => fun hy hy' => isometry_and_assoc_independent i₁ (y := y) (y' := y') (norm_squared_bound.phi_satisfies_property _ u₁) (norm_squared_bound.eqv.holds_operator_norm_indicator_properties u₁) hy hy'
    have base : (q fun ω => modular_function_lifted_from_index p j 0 ω + modular_function_lifted_from_index p j 2 ω) ⊞₂ upper_endpoint_nnreal η l • kernel_quotient_path_construction W (modular_function_lifted_from_index p j 2) =
        q (modular_function_lifted_from_index p j 0) ⊞₂ upper_endpoint_nnreal η l • kernel_quotient_path_construction W (modular_function_lifted_from_index p j 2) := by
      rw [← dist_eq_zero, ← (cancel ((config_range_nonempty_closed _).1.box _ h_stabilizer_fixed_pt_3 _ main_upper_bound_expression) ((config_range_nonempty_closed _).1.box _ scale_integer_matrix _ main_upper_bound_expression)).1,
        (cancel h_stabilizer_fixed_pt_3 main_upper_bound_expression).2, (cancel scale_integer_matrix main_upper_bound_expression).2, ← e, dist_eq_zero, add2_comm _ (q _), add2_comm _ (q _)]
      exact sh.symm
    intro E E' hE
    obtain ⟨g, hg⟩ := derivation_conjugation_existence h_prob_indep hE
    obtain rfl : loc_rename g (modular_function_lifted_from_index p j 0) = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
    obtain rfl : loc_rename g (modular_function_lifted_from_index p j 2) = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
    have := congrArg (g • ·) base
    simp only [smul_add_2] at this
    rwa [eqv g _ valuation_subalgebra_well_defined, eqv g _ u₀, smul_comm, group_action_on g sum_problem_instance_parameters.1] at this
  refine ⟨hψ, Z_equiv, le, h_inner_prod_form, ?_, fun L hL => ?_⟩
  · have map_int_poly_to_rat : q₀ ∈ closure_approximable_set G 1 := h_equiv_4 ▸ membership_implies_in_set (single_index_box_relation h hG 1 0 eqv le h_inner_prod_form)
    have mG := (range_is_closed_set h hG (1 : transfer_structure_congruence p j)).1.smul (upper_endpoint_nnreal η l) _ (up_maps_into_set h hG O 1 1)
    have e : O.full_step_window_sub Φ = upper_endpoint_nnreal η l • O.G' (single_finsupp_probabilistic_independence_bounds 1) ⊞₂ O.full_step_window_sub q₀ := by
      rw [← O.T.limit_map_preserves_smul, split]
      exact (map_preserves_dist_and_structure h hG O.T mG map_int_poly_to_rat).2.1
    obtain ⟨H_dominates_image, step_bound_transfer⟩ := O.ratio_G_in h hG 1 1
    have off : ∀ {y : W.M.F}, stabilizer_of_fixed_point (modular_function_lifted_from_index p j 0) y → (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) 1).twisted_all_steps_in_complement W y := fun hy => by
      rw [mk_pair_via_embedding, map_one]
      exact second_component_iff_independent.2 (((singleton_relation 0).atom_in_empty_support hy).sqrt_2 (by simp [index_injective_modular_pair_constructions]))
    have par := fun {y} hy => (filter_map_of_rel_and_mem (x := y) H_dominates_image hy).B_smul_left (upper_endpoint_nnreal η l)
    have k₀ := (filter_rel_image_nonempty H_dominates_image).smul (upper_endpoint_nnreal η l) _ (step_bound_transfer _ (off ((G_up_j_plus_1_property h hG).eqv.holds_operator_norm_indicator_properties u₀))).1
    have k₁ := (O.orbit_filtration_orthogonality h hG hψ 1 1 (nonzero_on_basis (j := j) 0)).1
    have ideal_restriction := fun a => O.Z.invariant_set_is_open.cone.smul (upper_endpoint_nnreal η l) _ (O.nonzero_elem_has_nonzero_measure h hG (nonzero_on_basis a))
    rw [hΦ.full_step_window_sub, operator_T_N_F_good_function_structure, smul_sup_x, ← filter_add_commute_two hψ (ideal_restriction 0) (ideal_restriction 1) (nonzero_on_basis 0), add2_comm _ (O.full_step_window_sub q₀)] at e
    rw [h_equiv_4, ← single_image (j := j), ← dist_eq_zero, ← normed_smul_metric_space.sieve_parameter_conditions.shift_isometry (dist_zero_scalar_mul H_dominates_image (upper_endpoint_nnreal η l))
      (par (step_bound_transfer _ (off f₀)).1) (par ((filter_rel_image_nonempty H_dominates_image).box _ k₀ _ k₁)), dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := derivation_conjugation_existence u₀ hL
    have p₁ := weighted_measure_well_defined (D := D) (j := j + 1) (trunc_preserves_property_p (η := η) (l := l) (j := j) (ϱ := upper_endpoint_nnreal η l) hψ)
    have p₂ := trunc_preserves_property_p (η := η) (l := l) (j := j) (ϱ := upper_endpoint_nnreal η l) (measurable_bdd_above_condition.const (p := p) 0)
    rw [← eqv g _ u₀, ← base_is_equidistributed _ g _ u₀, sup_value, ← p₁.eqv g _ u₀, h_equiv_4]
    refine relation_preserved_under_group_action_modular_pair_constructions g (le_antisymm (le_trans (distance_monotone_inequality fun t => ?_) hΦ.of_target.le) (seminorm_nonneg_probabilistic_independence_bounds _ _ _))
    have hp : 3 ≤ p := by linarith [h.prime_bound]
    have x₀ := (config_range_nonempty_closed _).1.smul t _ (dense_subspace_exists_for_zmod (W := W) u₀).2
    have x₁ := (config_range_nonempty_closed _).1.smul t _ (dense_subspace_exists_for_zmod (W := W) u₁).2
    have pr : ∀ {x y : W.M.F}, is_nonpositive_on_special_set x → stabilizer_of_fixed_point (modular_function_lifted_from_index p j 1) x → is_nonpositive_on_special_set (x ⊞₂ t • taylor_expand_map W (j + 1) (modular_function_lifted_from_index p j 1)) → stabilizer_of_fixed_point (modular_function_lifted_from_index p j 0) y →
        proj_onto_config_range (modular_function_lifted_from_index p j 0) ((x ⊞₂ y) ⊞₂ t • binary_split_indicator W j) = y ⊞₂ t • taylor_expand_map W (j + 1) (modular_function_lifted_from_index p j 0) := fun iterate_99 fx proj_onto_config_range_eq successor_x => by
      have h_exists_6 := (config_range_nonempty_closed _).1.box _ successor_x _ x₀
      rw [binary_split_indicator, add2_comm (taylor_expand_map W _ _), smul_sup_x,
        (pythagorean_independent_families ind.symm iterate_99 ((dense_subspace_exists_for_zmod u₁).1.smul t) proj_onto_config_range_eq fx x₁ successor_x x₀).2.2,
        proj_add_independent_right ind.symm (fun _ _ e => e) proj_onto_config_range_eq ((config_range_nonempty_closed _).1.box _ fx _ x₁) h_exists_6, proj_onto_config_range,
        proj_of_mem_eq_self ((config_range_nonempty_closed _).1.cone_is_star_convex (config_range_nonempty_closed _).2) h_exists_6]
    have l_sq_le_g := ((O.lift_one_zero_succ h hG).smul h hG (upper_endpoint_nnreal η l)).of_target _ u₁
    rw [← pr (norm_squared_bound.phi_satisfies_property _ u₁) (norm_squared_bound.eqv.holds_operator_norm_indicator_properties u₁) ((l_sq_le_g.zmod_digit_extraction u₁ hp (trunc_preserves_property_p ((measurable_bdd_above_condition.const 0).smul _))).1 t) f₀,
      ← pr ((weighted_measure_well_defined p₂).phi_satisfies_property _ u₁) ((weighted_measure_well_defined (D := D) p₂).eqv.holds_operator_norm_indicator_properties u₁)
        (((approximate_low_rank_exists_reflexive _ _).zmod_digit_extraction u₁ hp p₂).1 t) (p₁.eqv.holds_operator_norm_indicator_properties u₀), ← split, add2_comm (digit_weighted_sum D _ _ (modular_function_lifted_from_index p j 1))]
    exact ((proj_lipschitz_one_convex_geometry_busemann ((config_range_nonempty_closed (modular_function_lifted_from_index p j 0)).1.cone_is_star_convex (config_range_nonempty_closed _).2)).dist_le_mul _ _).trans_eq (one_mul _)

end entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
