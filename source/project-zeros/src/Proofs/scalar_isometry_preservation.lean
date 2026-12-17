module

public import Proofs.bounded_admissible_set
public import Proofs.step_membership_equivariance

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {p : place_type_measure_minkowski_constructions L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace mirror_pair_structure

private theorem scalar_preserves (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (x : h.W.M.F) : (g • x).step_mean = x.step_mean := by
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_2]

private theorem scalar_acts_trivially_on_zero (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : g • (0 : h.W.M.F) = 0 := by
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.action_fixes_zero]

private theorem scalar_preserves_norm (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (x : h.W.M.F) : norm_from_origin (g • x) = norm_from_origin x := by
  show dist (g • x) 0 = dist x 0
  conv_lhs => rw [← scalar_acts_trivially_on_zero (h := h) g]
  exact _root_.dist_smul g x 0

private theorem scalar_distributes_over_addition (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (x x' : h.W.M.F) : g • (x ⊞₂ x') = g • x ⊞₂ g • x' := by
  simp only [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action]

private theorem phi_decomposition (x : h.W.M.F) : (construct_from_ext h.toExt).φ x =
    finite_strict_complete_distance.lift_filter_from_submodule (chosen_homomorphism (ext_implies_approximation_and_galois_module_lifting h.toExt)) (fun B => chosen_hom_is_special (ext_implies_approximation_and_galois_module_lifting h.toExt) Unit B) x := rfl

private theorem phi_preserves_norm_group_action_properties_2 (x : h.W.M.F) : ((construct_from_ext h.toExt).φ x).step_mean = x.step_mean := by
  rw [phi_decomposition]
  exact probabilistic_independence_bounds.preserves_valuation _ _ x

private theorem phi_isometry (x x' : h.W.M.F) :
    dist ((construct_from_ext h.toExt).φ x) ((construct_from_ext h.toExt).φ x') = dist x x' := by
  rw [phi_decomposition, phi_decomposition]
  exact (finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation _ _).dist_eq x x'

private theorem phi_preserves_norm_group_action_properties_3 (x : h.W.M.F) : norm_from_origin ((construct_from_ext h.toExt).φ x) = norm_from_origin x := by
  rw [phi_decomposition]
  exact probabilistic_independence_bounds.isometry_preserves_norm_probabilistic_independence_bounds_4 _ _ x

private theorem phi_additive_norm_group_action_properties (x x' : h.W.M.F) :
    (construct_from_ext h.toExt).φ (x ⊞₂ x') = (construct_from_ext h.toExt).φ x ⊞₂ (construct_from_ext h.toExt).φ x' := by
  rw [phi_decomposition, phi_decomposition, phi_decomposition]
  exact finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation _ _ x x'

private theorem phi_preserves_smul (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (x : h.W.M.F) :
    (construct_from_ext h.toExt).φ (g • x) = pair_shift g • (construct_from_ext h.toExt).φ x :=
  equivariant_map_commutes_with_smul_approximation_and_galois_module_lifting (ext_implies_approximation_and_galois_module_lifting h.toExt) g x

private theorem pairing_group_action_invariant_isometry_and_bilinear_estimates (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {Λ : (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hΛ : (h.universal_parametrization_main p).map_X_group_action_on_points g Λ = Λ)
    (x : h.W.M.F) (n : (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) :
    (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).defect_term Λ (g • x) ((h.universal_parametrization_main p).map_X_group_action_on_points g n) =
      (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).defect_term Λ x n := by
  have e1 := equivariant_group_action_distance.S_b_invariant h p g x n
  have e2 := equivariant_group_action_distance.S_b_invariant h p g x Λ
  rw [hΛ] at e2
  show (h.pair_equiv_fin_mul p).b (g • x) ((h.universal_parametrization_main p).map_X_group_action_on_points g n) - (h.pair_equiv_fin_mul p).b (g • x) Λ =
    (h.pair_equiv_fin_mul p).b x n - (h.pair_equiv_fin_mul p).b x Λ
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, e1, e2]

private theorem evaluation_group_action_invariant_isometry_and_bilinear_estimates (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (n : (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) :
    (h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.lub_value ((h.universal_parametrization_main p).map_X_group_action_on_points g n) = (h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.lub_value n :=
  (h.universal_parametrization_main p).lub_value g n.pt.2

private theorem group_action_fixes_component (s : galois_descent_data_galois_descent_heights h p) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : (h.universal_parametrization_main p).map_X_group_action_on_points (pair_shift g) s.def_height_bounds_and_constructions_3 = s.def_height_bounds_and_constructions_3 :=
  filtration_data_field_galois_approximation.ext (Subtype.ext (s.span_implies g))

private theorem retraction_of_origin (s : galois_descent_data_galois_descent_heights h p) : application s.grid_endpoint_in_set.2 filtration_data_field_galois_approximation.o = s.def_height_bounds_and_constructions_3 :=
  filtration_data_field_galois_approximation.ext (Subtype.ext (localization_map_base_fst s.grid_endpoint_in_set.2))

private theorem kernel_element_maps_to_kernel (s : galois_descent_data_galois_descent_heights h p) {m : s.constructed_extension_data.X} (hm : s.constructed_extension_data.lub_value m = 0) :
    (h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.lub_value (application s.grid_endpoint_in_set.2 m) = 0 := by
  have h0 : (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value s.def_height_bounds_and_constructions_3.pt.1 = 0 := s.grid_endpoint_in_set.1
  have hm' : ((h.block_diagonal_matrix_house_bound_infrastructure p).T.make_from_power s.def_height_bounds_and_constructions_3.pt.1 s.grid_endpoint_in_set.2).toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value m.pt.1 = 0 := hm
  rw [measure_L_subtracts_power s.grid_endpoint_in_set.2 m.pt.2, h0] at hm'
  have e : (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (application s.grid_endpoint_in_set.2 m).pt.1 = (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value m.pt.1 :=
    congrArg (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (localization_map_fst s.grid_endpoint_in_set.2 m)
  exact e.trans (by simpa using hm')

private theorem pairing_lipschitz_in_first_arg {𝔏 X : Type*} [valued_complete_lattice 𝔏] [MetricSpace X] (S : retraction_structure 𝔏 X) {Λ M : X}
    (hΛ : Λ ∈ S.Z) (hM : M ∈ S.Z) {a a' : step_function_structure_entropy_decomposition_determinant 𝔏} (ha : is_zero_element a) (ha' : is_zero_element a') :
    |S.defect_term Λ a M - S.defect_term Λ a' M| ≤ dist a a' * dist M Λ := by
  have e := S.b_lipschitz M hM Λ hΛ a a' ha ha'
  unfold retraction_structure.defect_term
  convert e using 2
  ring

private theorem finite_set_union_of_list (l : List h.W.M.F) (hl : ∀ x ∈ l, ∃ I : Finset pair_index_type_entropy_decomposition_determinant, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x) :
    ∃ J₀ : Finset pair_index_type_entropy_decomposition_determinant, ∀ x ∈ l, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J₀ x := by
  classical
  induction l with
  | nil => exact ⟨∅, by simp⟩
  | cons a l ih =>
    obtain ⟨I, hI⟩ := hl a (by simp)
    obtain ⟨J, left_kernel_of_one_minus_eps⟩ := ih (fun x hx => hl x (by simp [hx]))
    refine ⟨I ∪ J, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hI.mono Finset.subset_union_left
    · exact (left_kernel_of_one_minus_eps x hx).mono Finset.subset_union_right

theorem sup_2 (U : mirror_pair_structure h p ℓ A ρ o) {γ : ℝ}
    (hγ : (A * ρ) ^ 2 / (2 * U.t) + (U.e + U.κ) + 8 * A * ρ * U.θ ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ perturbed_pair_set h.toExt ℓ o → ∀ z : h.W.M.F, choice_admissibility h.toExt ρ z →
      approximable_by_cones h.toExt {y} {z} → ∀ m : U.s.constructed_extension_data.X, U.s.constructed_extension_data.lub_value m = 0 → dist m filtration_data_field_galois_approximation.o ≤ A * ρ →
        U.s.constructed_extension_data.b y m + U.s.constructed_extension_data.b z m - A * γ ≤ U.s.constructed_extension_data.b (y ⊞₂ z) m := by
  intro y u h_y_le_u_sq z hz hyz m hm hmo
  obtain ⟨hy0, -, i, g, hyg, -⟩ := h_y_le_u_sq
  set S := field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p) with hS
  set φ := (construct_from_ext h.toExt).φ with hφ
  obtain ⟨k, I, J, h_disjoint_surj_2, -, h_mul_le_mul_21, h_orthogonal_8⟩ := exists_power_r_divisors h.toExt hyz g⁻¹ U.I₀
  have aeval_eqns_zero : k • y = g⁻¹ • y := (h_mul_le_mul_21 y rfl).1
  have h_k_lt_z : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J (k • z) := h_orthogonal_8 z rfl
  obtain ⟨J₀, hJ₀⟩ := finite_set_union_of_list U.s.node_field_element
    (fun x hx => let ⟨I', _, hI'⟩ := U.s.tail_span x hx; ⟨I', hI'⟩)
  obtain ⟨σ, h_sigma_fixes, h_cov_result, h_approx_field, h_sigma_maps, -, half_kj_le_sig⟩ := sigma_fixes_and_maps U.s J₀ hJ₀ h_disjoint_surj_2.symm
  set Λ := U.s.def_height_bounds_and_constructions_3 with h_lambda_def
  set M := (h.universal_parametrization_main p).map_X_group_action_on_points σ ((h.universal_parametrization_main p).map_X_group_action_on_points (pair_shift k) (application U.s.grid_endpoint_in_set.2 m)) with hM
  have hb : ∀ x : h.W.M.F, U.s.constructed_extension_data.b x m = S.defect_term Λ (σ • φ (k • x)) M := by
    intro x
    rw [U.s.extension_bilinear_form_formula x hm, hM, pairing_group_action_invariant_isometry_and_bilinear_estimates σ h_sigma_fixes, hφ, phi_preserves_smul, pairing_group_action_invariant_isometry_and_bilinear_estimates (pair_shift k) (group_action_fixes_component U.s k)]
  have h_m_le_z_3 : M ∈ S.Z := by
    show (h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.lub_value M = 0
    rw [hM, evaluation_group_action_invariant_isometry_and_bilinear_estimates, evaluation_group_action_invariant_isometry_and_bilinear_estimates]
    exact kernel_element_maps_to_kernel U.s hm
  have h_k_lt_vol : Λ ∈ S.term_index_type := U.s.grid_endpoint_in_set
  have h_lambda_in_set : Λ ∈ S.Z := S.cartan_matrix_subset h_k_lt_vol
  have hD : dist M Λ ≤ A * ρ := by
    have e1 : dist M Λ = dist (application U.s.grid_endpoint_in_set.2 m) Λ := by
      calc dist M Λ = dist ((h.universal_parametrization_main p).map_X_group_action_on_points σ ((h.universal_parametrization_main p).map_X_group_action_on_points (pair_shift k) (application U.s.grid_endpoint_in_set.2 m)))
            ((h.universal_parametrization_main p).map_X_group_action_on_points σ ((h.universal_parametrization_main p).map_X_group_action_on_points (pair_shift k) Λ)) := by rw [group_action_fixes_component U.s k, h_sigma_fixes]
        _ = dist (application U.s.grid_endpoint_in_set.2 m) Λ := by
          rw [((h.universal_parametrization_main p).action_is_isometry_group_action_on_points σ).dist_eq, ((h.universal_parametrization_main p).action_is_isometry_group_action_on_points (pair_shift k)).dist_eq]
    have e2 : dist (application U.s.grid_endpoint_in_set.2 m) Λ = dist m filtration_data_field_galois_approximation.o := by
      calc dist (application U.s.grid_endpoint_in_set.2 m) Λ = dist (application U.s.grid_endpoint_in_set.2 m) (application U.s.grid_endpoint_in_set.2 filtration_data_field_galois_approximation.o) := by
            rw [retraction_of_origin U.s]
        _ = dist m filtration_data_field_galois_approximation.o := (application U.s.grid_endpoint_in_set.2).dist_eq m filtration_data_field_galois_approximation.o
    rw [e1, e2]
    exact hmo
  have hD0 : 0 ≤ dist M Λ := dist_nonneg
  set y₁ := φ (U.mirror_pair_fn i).1 with hy₁
  have h_y1_in_u : y₁ ∈ U.Y := (U.mem i).1
  have h_subset_cond : is_zero_element y₁ := (U.tree_weight_function.1 y₁ h_y1_in_u).1
  set covering_property_fast_growing_bounds_algebraic := σ • φ (k • y) with log_height_nonneg
  set edge_valuation_dichotomy := σ • φ (k • z) with h_z_nonneg
  have good_subset_condition : is_zero_element covering_property_fast_growing_bounds_algebraic := by
    show covering_property_fast_growing_bounds_algebraic.step_mean = 0
    rw [log_height_nonneg, scalar_preserves, phi_preserves_norm_group_action_properties_2, scalar_preserves]
    exact hy0
  have h_step_mean_zero_20 : edge_valuation_dichotomy.step_mean = 0 := by
    rw [h_z_nonneg, scalar_preserves, phi_preserves_norm_group_action_properties_2, scalar_preserves]
    exact hz.1
  have h_norm_bound_32 : norm_from_origin edge_valuation_dichotomy ≤ ρ := by
    rw [h_z_nonneg, scalar_preserves_norm, phi_preserves_norm_group_action_properties_3, scalar_preserves_norm]
    exact hz.2
  have h_independence_bound_2 : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 h_approx_field edge_valuation_dichotomy := half_kj_le_sig (k • z) h_k_lt_z
  obtain ⟨h_inductive_2, scaled_projection_result, h_scaled_projection, h_scaled_projection_2, h_approx_10⟩ := approximation_within_epsilon h.toExt h_step_mean_zero_20 h_independence_bound_2 U.h_theta_pos
  have norm_bound_14 : norm_from_origin h_inductive_2 ≤ ρ + U.θ := by
    have := dist_triangle h_inductive_2 edge_valuation_dichotomy 0
    have e : norm_from_origin h_inductive_2 = dist h_inductive_2 0 := rfl
    have e' : norm_from_origin edge_valuation_dichotomy = dist edge_valuation_dichotomy 0 := rfl
    rw [dist_comm] at h_approx_10
    linarith
  have h_height_pair_u_one : U.t • h_inductive_2 ∈ bounded_admissible_set h.toExt U.r' := by
    refine ⟨retraction_structure.scalar_mul_preserves_regular scaled_projection_result U.t, ?_, ?_, h_approx_field, h_sigma_maps, ?_⟩
    · obtain ⟨a, ha⟩ := h_scaled_projection
      exact ⟨U.t * a, ha.smul U.t⟩
    · rw [normed_smul_metric_space.norm_smul_nnreal]
      calc (U.t : ℝ) * norm_from_origin h_inductive_2 ≤ U.t * (ρ + U.θ) := mul_le_mul_of_nonneg_left norm_bound_14 U.t.2
        _ ≤ U.r' := U.neighborhood_ordering_transitivity
    · intro g' I' hg' hd
      have e := h_scaled_projection_2 g' I' hg' hd
      rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def] at e ⊢
      rw [admissible_structure_entropy_decomposition_determinant.action_commutes_with_smul, e]
  have hsup := retraction_structure.descent_target_property.sup_2 S h_k_lt_vol U.u_range_countable U.tree_weight_function U.adm h_y1_in_u scaled_projection_result h_scaled_projection U.good_regime_t_positive h_height_pair_u_one h_m_le_z_3
  have hdy : dist covering_property_fast_growing_bounds_algebraic y₁ ≤ U.θ := by
    have hfix : σ • y₁ = y₁ := h_cov_result (U.mirror_pair_fn i).1 (U.line_condition i).1
    rw [log_height_nonneg, ← hfix, _root_.dist_smul, hy₁, phi_isometry, aeval_eqns_zero]
    have e1 : dist (g⁻¹ • y) (ℓ i).1 = dist y (g • (ℓ i).1) := by
      rw [← _root_.dist_smul g, smul_inv_smul]
    have e2 := dist_triangle (g⁻¹ • y) (ℓ i).1 (U.mirror_pair_fn i).1
    have eval_rename_sum_inr_eq_aeval_map := (U.Z_satisfies_relation i).1
    rw [dist_comm (U.mirror_pair_fn i).1] at eval_rename_sum_inr_eq_aeval_map
    linarith
  have det_nonzero : dist edge_valuation_dichotomy h_inductive_2 ≤ U.θ := h_approx_10
  have hdb : dist (covering_property_fast_growing_bounds_algebraic ⊞₂ edge_valuation_dichotomy) (y₁ ⊞₂ h_inductive_2) ≤ 2 * U.θ := by
    have := op_lipschitz covering_property_fast_growing_bounds_algebraic edge_valuation_dichotomy y₁ h_inductive_2
    linarith
  have height_product_bound_height_invariance_and_dependence : σ • φ (k • (y ⊞₂ z)) = covering_property_fast_growing_bounds_algebraic ⊞₂ edge_valuation_dichotomy := by
    rw [scalar_distributes_over_addition, hφ, phi_additive_norm_group_action_properties, scalar_distributes_over_addition]
  have good_subset_cond : is_zero_element (covering_property_fast_growing_bounds_algebraic ⊞₂ edge_valuation_dichotomy) := by
    show (covering_property_fast_growing_bounds_algebraic ⊞₂ edge_valuation_dichotomy).step_mean = 0
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, good_subset_condition, h_step_mean_zero_20, add_zero]
  have h_good_subset : is_zero_element (y₁ ⊞₂ h_inductive_2) := by
    show (y₁ ⊞₂ h_inductive_2).step_mean = 0
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, h_subset_cond, scaled_projection_result, add_zero]
  have l1 := pairing_lipschitz_in_first_arg S h_lambda_in_set h_m_le_z_3 good_subset_condition h_subset_cond
  have choice_q_H_pi_bound := pairing_lipschitz_in_first_arg S h_lambda_in_set h_m_le_z_3 h_step_mean_zero_20 scaled_projection_result
  have choice_H_pi_plus_terms_le_2T := pairing_lipschitz_in_first_arg S h_lambda_in_set h_m_le_z_3 h_good_subset good_subset_cond
  rw [dist_comm] at choice_H_pi_plus_terms_le_2T
  rw [hb y, hb z, hb (y ⊞₂ z), height_product_bound_height_invariance_and_dependence]
  have hθ := U.h_theta_pos
  have h_choice_8 : 0 ≤ (A : ℝ) * ρ := hD0.trans hD
  have m1 : dist covering_property_fast_growing_bounds_algebraic y₁ * dist M Λ ≤ U.θ * (A * ρ) :=
    mul_le_mul hdy hD hD0 hθ.le
  have double_poly_map : dist edge_valuation_dichotomy h_inductive_2 * dist M Λ ≤ U.θ * (A * ρ) :=
    mul_le_mul det_nonzero hD hD0 hθ.le
  have implication_chain_3 : dist (covering_property_fast_growing_bounds_algebraic ⊞₂ edge_valuation_dichotomy) (y₁ ⊞₂ h_inductive_2) * dist M Λ ≤ 2 * U.θ * (A * ρ) :=
    mul_le_mul hdb hD hD0 (by linarith)
  have hq : dist Λ M ^ 2 / (2 * U.t) ≤ (A * ρ) ^ 2 / (2 * U.t) := by
    have ht : (0 : ℝ) < 2 * U.t := by have := U.good_regime_t_positive; positivity
    apply div_le_div_of_nonneg_right _ ht.le
    rw [dist_comm]
    exact pow_le_pow_left₀ hD0 hD 2
  have a1 := (abs_le.1 l1).2
  have a2 := (abs_le.1 choice_q_H_pi_bound).2
  have a3 := (abs_le.1 choice_H_pi_plus_terms_le_2T).2
  nlinarith [mul_nonneg hθ.le h_choice_8]

end mirror_pair_structure

end spectral_character_approximation.matroid_extension
