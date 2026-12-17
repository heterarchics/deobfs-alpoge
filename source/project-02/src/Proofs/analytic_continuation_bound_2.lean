import Proofs.dual_matrix_existence

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open Module reduced_basis_valuation IntermediateField special_subvariety_dynamical_conjectures scheme_height_bounds scheme_height_bounds.matrix_step_function_data_structure scheme_height_bounds.ultraproduct_transfer_framework interp_poly_box_grid scheme_height_bounds.main_arithmetic_geometry_results.pairing_pattern_structure
open scheme_height_bounds.binary_tree (valuation_to_absolute_value_valuation_norm_height_bounds)
open scoped Classical

namespace combined_volume_place_bound

def analytic_continuation_condition_dual_matrix_and_continuation (π : sieve_parameter_conditions) (y : tree_node_tree_pullback_submodule π → ℂ) : Prop :=
  ∃ C : two_generator_field_structure, C.filtered_ring_structure_witt_verschiebung_filtration (2 * π.n) ∧ auxiliary_polynomial_system_height_bound_transcendence (fun t => y (.inl (.inl t))) C.z ∧ lift_chain_structure π y C

theorem three_component_witness_decomposition (cartan_element_bracket_action : binary_tree.entropy_admissibility) {g s M : ℕ} (z : matrix_system_data dual_algebraic_closure_Q g s M) : (∃ Z V, adelic_volume_condition Z (fun v => z.neg_log_V1_weight v) V) ∧
    (∃ Z V, adelic_volume_condition Z (fun v => z.neg_log_V2_weight v) V) ∧ ∃ Z V, adelic_volume_condition Z (fun v => z.top_index v) V := by
  obtain ⟨t₁, t₂, t₃⟩ := z.map_filter_convergence cartan_element_bracket_action (prop_a1_main_theorem cartan_element_bracket_action (master_properties_imply_boundedness_under_galois cartan_element_bracket_action))
  have h {f} (hf : binary_tree.is_log_ratio_of_suprema ⊤ f) := (adelic_volume_exists_uf cartan_element_bracket_action (U := pure ()) (φ := fun _ => RingHom.id dual_algebraic_closure_Q) (a := Empty.elim)
    (almost_everywhere_ring_hom_scheme_height_bounds.ring_hom_implies_ae_ring_hom _ (B := fun _ => dual_algebraic_closure_Q) fun _ => RingHom.id dual_algebraic_closure_Q)
    (have := AlgebraicClosure.isAlgebraic ℚ; Algebra.IsAlgebraic.tower_top (K := ℚ) _) hf).exists.choose_spec
  exact ⟨h t₁, h t₂, h t₃⟩

theorem le (valuation_int_part : valuation_frame_bundle) (perturbation_weight : main_hypotheses_bundle_transcendence_main_implications) (wl : main_transfer_properties) (reflection_fixes_v : countability_condition) (tt : triple_mapped_vector_sum_property) (proj_omega_action : injective_nonzero_galois_stable) (n₁ n₂ n₃ : ℕ → ℤ)
    (t₁ : admissible_growth fun g => (n₁ g : ℝ)) (t₂ : admissible_growth fun g => (n₂ g : ℝ)) (t₃ : admissible_growth fun g => (n₃ g : ℝ))
    (h : ∀ (L : Subfield ℂ) (t : ℂ), transcendental_extension_setup L t → ∀ (g s M N : ℕ) (C : two_generator_field_structure) (D : frame_data_structure_frame_volume_and_valuation_bounds ℂ C.K g s M), D.frame_data_conditions N →
      finite_dg_structure (fun β : ring_hom_data L t => D.local_factor_poly.top_index (valuation_to_absolute_value_valuation_norm_height_bounds β.1)) → 0 ≤ n₁ g * step_mean (fun β : ring_hom_data L t => D.local_factor_poly.neg_log_V1_weight (valuation_to_absolute_value_valuation_norm_height_bounds β.1)) +
        n₂ g * step_mean (fun β : ring_hom_data L t => D.local_factor_poly.neg_log_V2_weight (valuation_to_absolute_value_valuation_norm_height_bounds β.1)) + n₃ g * step_mean fun β : ring_hom_data L t => D.local_factor_poly.top_index (valuation_to_absolute_value_valuation_norm_height_bounds β.1)) :
    ∃ C : sieve_parameter_conditions → ℝ, admissible_growth C ∧ ∀ π, 0 < π.ε → ∀ (σ : dual_algebraic_closure_Q →+* ℂ) (y : tree_node_tree_pullback_submodule π → dual_algebraic_closure_Q), analytic_continuation_condition_dual_matrix_and_continuation π (σ ∘ y) →
      ∀ Z₁ Z₂ Z₃ V₁ V₂ V₃, adelic_volume_condition Z₁ (fun v => ((identity_basis π).map y).neg_log_V1_weight v) V₁ →
        adelic_volume_condition Z₂ (fun v => ((identity_basis π).map y).neg_log_V2_weight v) V₂ → adelic_volume_condition Z₃ (fun v => ((identity_basis π).map y).top_index v) V₃ →
          -(π.ε * ht (y ∘ .inl) + C π) ≤ n₁ π.g * V₁ + n₂ π.g * V₂ + n₃ π.g * V₃ := by
  obtain ⟨k, -, twisted_sum_map, hp, cartan_element_bracket_action, -⟩ := valuation_int_part
  obtain ⟨tg, pairwise_sup_bound, -, s_component, M_component, cross_term_hyp⟩ := chain_from_atTop_convergence (P := sieve_parameter_conditions) .id'
  obtain ⟨d, coefficient_true_branch⟩ := exists_frame_bound perturbation_weight wl (V := tree_node_tree_pullback_submodule) pairwise_sup_bound (fun _ => .inl) (fun _ => .inl) lift_chain_structure (global_solution_from_local perturbation_weight wl) (local_solution_implies_global proj_omega_action reflection_fixes_v)
  obtain ⟨u₁, sum_problem_instance_parameters, u₃⟩ := tt sieve_parameter_conditions tree_node_tree_pullback_submodule _ _ _ identity_basis tg s_component M_component
  have smul_2 {f} (hf : is_log_ratio_of_suprema tree_node_tree_pullback_submodule f) {n : ℕ → ℤ} (t : admissible_growth fun g => (n g : ℝ)) : is_log_ratio_of_suprema tree_node_tree_pullback_submodule fun π τ => n π.g * f π τ :=
    perturbation_weight.trop.smul (fun _ => 1) hf (t.comp tg) (.const 1) fun π => ⟨one_ne_zero, n π.g, by simp⟩
  obtain ⟨C, theta_diff_in_valuation_subring, hC⟩ := perturbation_weight.transfer sieve_parameter_conditions tree_node_tree_pullback_submodule _ _ _ ((finite_pair_type_is_bounded pairwise_sup_bound).growth_bound_finset_sum (.fin s_component)) d coefficient_true_branch _ sieve_parameter_conditions.ε
    (perturbation_weight.trop.add (perturbation_weight.trop.add (smul_2 u₁ t₁) (smul_2 sum_problem_instance_parameters t₂)) (smul_2 u₃ t₃)) cross_term_hyp
  refine ⟨C, theta_diff_in_valuation_subring, fun π hε σ y hy Z₁ Z₂ Z₃ V₁ V₂ V₃ a₁ a₂ a₃ => ?_⟩
  obtain ⟨E, _, _, _, T, hE, morphism_evaluation_at_points⟩ := number_field_finite_subset_range hp (Finset.univ.image y ∪ (Z₁ ∪ Z₂ ∪ Z₃))
  obtain ⟨-, s1, s2, -⟩ := valuation_lift_implies_adelic_height twisted_sum_map.entropy_admissibility_2 hp E T
  obtain ⟨b₁, c₁⟩ := a₁ E T fun x hx => morphism_evaluation_at_points x (by simp [hx])
  obtain ⟨b₂, c₂⟩ := a₂ E T fun x hx => morphism_evaluation_at_points x (by simp [hx])
  obtain ⟨b₃, c₃⟩ := a₃ E T fun x hx => morphism_evaluation_at_points x (by simp [hx])
  have h1 := (hC π hε (fun L t hB x ⟨C, _, _, X, e, hf, Q, hQ⟩ => by
    obtain ⟨D, ok, e, -⟩ := hQ.quotient_dist_eq_when_additive hf
    obtain ⟨h₁, h₂, h₃⟩ := D.local_factor_poly.map_filter_convergence cartan_element_bracket_action (prop_a1_main_theorem cartan_element_bracket_action (master_properties_imply_boundedness_under_galois cartan_element_bracket_action))
    have tr := cartan_element_bracket_action.trop ℂ ⊤
    have m := (k.combined_axioms.mean L ℂ t hB).integral_axioms_2
    have pointwise_sum_lift := (cartan_element_bracket_action.local_existence_main ℂ L ℂ t hB (RingHom.id ℂ)).1 ⊤
    have e1 := m.add _ _ (pointwise_sum_lift _ (tr.add _ _ (tr.int _ (n₁ π.g) h₁) (tr.int _ (n₂ π.g) h₂))) (pointwise_sum_lift _ (tr.int _ (n₃ π.g) h₃))
    have e2 := m.add _ _ (pointwise_sum_lift _ (tr.int _ (n₁ π.g) h₁)) (pointwise_sum_lift _ (tr.int _ (n₂ π.g) h₂))
    simp only [e]
    exact (h L t hB _ _ _ _ C D ok (pointwise_sum_lift _ h₃)).trans_eq (e1.trans (congrArg₂ _ (e2.trans (congrArg₂ _
      (m.smul (n₁ π.g) _ (pointwise_sum_lift _ h₁)) (m.smul (n₂ π.g) _ (pointwise_sum_lift _ h₂)))) (m.smul (n₃ π.g) _ (pointwise_sum_lift _ h₃)))).symm) σ y hy E T
    fun c => morphism_evaluation_at_points _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ c)))).2
  obtain ⟨d1, d2, -⟩ := s1 _ _ (s2 _ (n₁ π.g) b₁).1 (s2 _ (n₂ π.g) b₂).1
  rw [(s1 _ _ d1 (s2 _ (n₃ π.g) b₃).1).2.1, d2, (s2 _ (n₁ π.g) b₁).2, (s2 _ (n₂ π.g) b₂).2, (s2 _ (n₃ π.g) b₃).2,
    c₁, c₂, c₃] at h1
  exact le_of_mul_le_mul_left (by linarith) hE

theorem preimage_2 (valuation_int_part : valuation_frame_bundle) (perturbation_weight : main_hypotheses_bundle_transcendence_main_implications) (h_proj_omega : norm_compatibility_property) (frobenius_twist_def : main_arithmetic_geometry_results.height_degree_inequality) (torsion_implies_linear_action : main_arithmetic_geometry_results.frame_span_condition) (scaled_chain_ratio_function : main_arithmetic_geometry_results.index_type_resolution_approximation_system) (wl : main_transfer_properties)
    (reflection_fixes_v : countability_condition) (en : range_finiteness_condition) (li : Lift) (tt : triple_mapped_vector_sum_property) : ∃ B : ℕ → ℕ, admissible_growth B ∧ ∀ (g n N s : ℕ) (A₀ ε : ℝ), 0 < ε →
      ∀ c : data_bundle_height_bound_main_theorems g n N s A₀, main_conjunction_structure g (33 * N ^ 2) c.X c.b
        (ε * ht c.a + B (g + n + N + N + N * N * (33 * N ^ 2 + 1) * N + sz ε⁻¹)) := by
  have ⟨k, no, twisted_sum_map, hp, cartan_element_bracket_action, sp⟩ := valuation_int_part
  have re := final_result_implies_prop_h k.def_X twisted_sum_map.index_indicator
  have proj_omega_action := lattice_axioms_imply_valuation_lift k.def_X twisted_sum_map.entropy_admissibility_2 re (lattice_reduction_implies_frame_valuation_bound k.def_X twisted_sum_map re)
    (implies_to_holds k.def_X twisted_sum_map twisted_sum_map.poly_eval_formula (valuation_extension_implies_schmidt_subspace twisted_sum_map.poly) re)
  have value_group_s := valuation_lift_implies_adelic_height twisted_sum_map.entropy_admissibility_2 hp
  have scaled_lift_vector_extended_scheme_cofinal_bounds := prop_a11_holds k.def_X twisted_sum_map.index_indicator cartan_element_bracket_action.row_at_label
  obtain ⟨C₁, t₁, h₁⟩ := le valuation_int_part perturbation_weight wl reflection_fixes_v tt proj_omega_action (fun g => 4 - 5 * g) (fun g => g) (fun _ => 0)
    (by push_cast; fun_prop) (by push_cast; fun_prop) (.const _) fun L t hB g s M N C D ok pointwise_sum_lift =>
      (linear_combination_nonnegativity k h_proj_omega cartan_element_bracket_action sp re proj_omega_action scaled_chain_ratio_function hB ok no (main_theorem_inter_prop_a k.combined_axioms h_proj_omega cartan_element_bracket_action proj_omega_action) frobenius_twist_def pointwise_sum_lift).1
  obtain ⟨C₂, t₂, h₂⟩ := le valuation_int_part perturbation_weight wl reflection_fixes_v tt proj_omega_action (fun g => -(2 * g + 1)) (fun g => 2 * g + 1) (fun g => 1 - g)
    (by push_cast; fun_prop) (by push_cast; fun_prop) (by push_cast; fun_prop) fun L t hB g s M N C D ok pointwise_sum_lift =>
      (linear_combination_nonnegativity k h_proj_omega cartan_element_bracket_action sp re proj_omega_action scaled_chain_ratio_function hB ok no (main_theorem_inter_prop_a k.combined_axioms h_proj_omega cartan_element_bracket_action proj_omega_action) frobenius_twist_def pointwise_sum_lift).2
  obtain ⟨B, auxiliary_expr_a23, power_bound_formula, hB⟩ := (t₁.max_of_two t₂).bound
  refine ⟨B, auxiliary_expr_a23, fun g n N s A₀ ε hε c => ?_⟩
  have hf := c.fixed
  have proper_subgroup_existence := submodule_family_from_aux hf.card
  obtain ⟨M, hM, Q, hQ⟩ := en dual_algebraic_closure_Q c.K c.X s c.b hf.branch (33 * N ^ 2)
  obtain ⟨⟨_, b₁⟩, hw⟩ := exists_power_basis sp c.X hf.genus_2 hf.low.1
  have nm := main_result_module_statement cartan_element_bracket_action.row_at_label proj_omega_action
  obtain ⟨σ₁, A₁, f₁, d₁⟩ := exists_map_global hf.branch one_pos (proper_subgroup_existence.mono (by omega)) hQ nm b₁
  obtain ⟨σ₂, A₂, f₂, d₂⟩ := exists_map_global hf.branch two_pos (proper_subgroup_existence.mono (by omega)) hQ nm (hw 2 le_rfl).choose_spec
  obtain ⟨σ₃, A₃, f₃, d₃⟩ := exists_map_global hf.branch (by omega) (proper_subgroup_existence.mono (by omega)) hQ nm (hw 7 (by omega)).choose_spec
  obtain ⟨σ₄, A₄, f₄, h_dvd_trans⟩ := exists_map_global hf.branch (by omega) (proper_subgroup_existence.mono (by omega)) hQ nm (hw 17 (by omega)).choose_spec
  let π : sieve_parameter_conditions := ⟨g, n, N, s, M, ε, σ₁, σ₂, σ₃, σ₄⟩
  let y : tree_node_tree_pullback_submodule π → dual_algebraic_closure_Q :=
    Sum.elim c.a (Sum.elim (fun j => (Q j).val c.X.x) (Sum.elim (Sum.elim A₁ A₂) (Sum.elim A₃ A₄)))
  obtain ⟨σ, C', j, X', derivation_expansion, hz, hx, hl, hσ, hm, -⟩ := li c.K c.C.z c.X c.C.half_module.1
  have hX : ∀ᶠ _ : Unit in (pure () : Ultrafilter Unit), X'.x = j c.X.x := .of_forall fun _ => hx
  obtain ⟨_, e1, e2, eval_one_neg_three_sum_twelve⟩ := ((hypothesis_implies_opaque_result2_holds sp _ _ _ _ _ _ _ _ hl c.X (fun _ => X') _ hX hσ g 2 2 N N c.C.z s c.b c.e hf).and
    ((eventually_range_preserved sp hl hσ (X := fun _ => X') hX hQ).and (eventually_eval_commutes_with_sigma hσ (X := fun _ => X') hX Q))).exists
  have hg : 2 ≤ genus_2 dual_algebraic_closure_Q c.K := hf.low.1.trans_eq hf.genus_2.symm
  have hR : analytic_continuation_condition_dual_matrix_and_continuation π (σ ∘ y) := ⟨C', (hm n _ (make_instance c.C.half_module)).2, (hm n _ (make_instance c.C.half_module)).1, X',
    fun w i => j (c.e w i), hz ▸ e1, fun i => derivation_expansion (Q i), ⟨e2, fun i => (congrFun eval_one_neg_three_sum_twelve i).symm⟩,
    ⟨_, d₁.lift one_pos sp hx hl hσ hg⟩, ⟨_, d₂.lift two_pos sp hx hl hσ hg⟩, ⟨_, d₃.lift (by omega) sp hx hl hσ hg⟩,
    _, h_dvd_trans.lift (by omega) sp hx hl hσ hg⟩
  obtain ⟨D, ok, e, teichmuller_lift_zero_teichmuller_lift_aggregation⟩ := decays_at_infinity_with_integrable_weight.quotient_dist_eq_when_additive (π := π) (y := y) hf ⟨⟨hQ, fun _ => rfl⟩, ⟨_, d₁⟩, ⟨_, d₂⟩, ⟨_, d₃⟩, _, h_dvd_trans⟩
  obtain ⟨⟨Z₁, V₁, a₁⟩, ⟨Z₂, V₂, a₂⟩, Z₃, V₃, a₃⟩ := three_component_witness_decomposition cartan_element_bracket_action ((identity_basis π).map y)
  have c1 : -(ε * ht c.a + C₁ π) ≤ (4 - 5 * g : ℤ) * V₁ + (g : ℤ) * V₂ + (0 : ℤ) * V₃ :=
    h₁ π hε σ y hR _ _ _ _ _ _ a₁ a₂ a₃
  have c2 : -(ε * ht c.a + C₂ π) ≤ (-(2 * g + 1) : ℤ) * V₁ + (2 * g + 1 : ℤ) * V₂ + (1 - g : ℤ) * V₃ :=
    h₂ π hε σ y hR _ _ _ _ _ _ a₁ a₂ a₃
  push_cast at c1 c2
  have hA : max (C₁ π) (C₂ π) ≤ B (g + n + N + N + N * N * (33 * N ^ 2 + 1) * N + sz ε⁻¹) := by
    refine (le_abs_self _).trans ((hB π).trans (Nat.cast_le.2 (power_bound_formula ?_)))
    have hc := hf.card
    have : s * s * (33 * N ^ 2 + 1) * degree_2 c.X ≤ N * N * (33 * N ^ 2 + 1) * N := by gcongr <;> omega
    show g + n + N + s + M + sz ε⁻¹ ≤ _
    omega
  rw [e] at a₁ a₂ a₃
  rw [← teichmuller_lift_zero_teichmuller_lift_aggregation, show c.b = D.b from congrArg matrix_system_data.b e]
  refine ⟨V₁, V₂, V₃, Z₃, ⟨_, _, Z₁, ok.one.1, ok.one.2, fun E _ _ _ T morphism_evaluation_at_points => ?_⟩,
    ⟨_, _, Z₂, ok.quadratic_poly_def.1, ok.quadratic_poly_def.2, fun E _ _ _ T morphism_evaluation_at_points => ?_⟩, by linarith [le_max_left (C₁ π) (C₂ π)],
    by linarith [le_max_right (C₁ π) (C₂ π)], fun E _ _ _ T S y morphism_evaluation_at_points hy => ?_⟩
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (scaled_lift_vector_extended_scheme_cofinal_bounds dual_algebraic_closure_Q _ _ s _ ok.branch _ 1 M _ _ _
      one_pos (ok.submodule_family_from_aux.mono (by omega)) ok.clamped_quantized_step (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 ok.one) v))) (a₁ E T morphism_evaluation_at_points).2
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (scaled_lift_vector_extended_scheme_cofinal_bounds dual_algebraic_closure_Q _ _ s _ ok.branch _ 2 M _ _ _
      two_pos (ok.submodule_family_from_aux.mono (by omega)) ok.clamped_quantized_step (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 ok.quadratic_poly_def) v))) (a₂ E T morphism_evaluation_at_points).2
  · exact (Finset.sum_le_sum fun v frame_derivative_formula => nonarchimedean_valuation_bound_frame_volume_and_valuation_bounds k.def_X re proj_omega_action cartan_element_bracket_action.row_at_label scaled_lift_vector_extended_scheme_cofinal_bounds sp torsion_implies_linear_action ok _ ((value_group_s E T).1 v) (hy v frame_derivative_formula)).trans
      ((finite_place_sum_le_degree T (a₃ E T morphism_evaluation_at_points).1 (fun _ => le_max_left _ _) S).trans_eq (a₃ E T morphism_evaluation_at_points).2)

end combined_volume_place_bound

theorem type_instance_transcendence_main_implications : main_implication_to_combined_volume_place_bound := by
  intro valuation_int_part perturbation_weight h_proj_omega frobenius_twist_def torsion_implies_linear_action scaled_chain_ratio_function wl reflection_fixes_v en li tt ⟨c, c₀, matrix_product_identity_implication, t₀, hS⟩
  obtain ⟨B, auxiliary_expr_a23, hB⟩ := combined_volume_place_bound.preimage_2 valuation_int_part perturbation_weight h_proj_omega frobenius_twist_def torsion_implies_linear_action scaled_chain_ratio_function wl reflection_fixes_v en li tt
  have hp := valuation_int_part.place
  have sc_inv_lam_pow_c : admissible_growth fun p : ℕ × ℕ × positive_real => p.2.2.val⁻¹ := .measurable_inv_val_of_positive_real (by fun_prop)
  refine ⟨fun p => c (p.1, p.2, 2, 2), fun p => c₀ (p.1, p.2, 2, 2), fun p => p.2.2.val + B (p.1 + p.2.1 +
    c (p.1, p.2.1, 2, 2) + c (p.1, p.2.1, 2, 2) + c (p.1, p.2.1, 2, 2) * c (p.1, p.2.1, 2, 2) *
      (33 * c (p.1, p.2.1, 2, 2) ^ 2 + 1) * c (p.1, p.2.1, 2, 2) + sz (((((p.2.1 + 1) * (p.2.1 + 1) +
        c (p.1, p.2.1, 2, 2) : ℕ) : ℝ) * (c₀ (p.1, p.2.1, 2, 2) + 1) + 1) * p.2.2.val⁻¹)), by fun_prop, by fun_prop,
    admissible_growth.real_add (by fun_prop) (auxiliary_expr_a23.comp (admissible_growth.add (by fun_prop) (admissible_growth.real_mul (by fun_prop) sc_inv_lam_pow_c).size)).nat_coe_real,
    fun g n hg => ?_⟩
  obtain ⟨N, A₀, hN, h₀, hA, hS⟩ := hS g n 2 2 hg le_rfl le_rfl
  refine ⟨N, A₀, hN, h₀, fun ε hε => ⟨_, rfl, fun F K _ _ _ _ _ _ C hK => ?_⟩⟩
  simp only [← hN, ← h₀]
  obtain ⟨L, X, s, b, e, hf, smul_2⟩ := hS F K C hK
  set κ : ℝ := (((n + 1) * (n + 1) + N : ℕ) : ℝ) * (A₀ + 1) with hκ
  have h_nonneg_expression : 0 ≤ κ := by positivity
  let z : data_bundle_height_bound_main_theorems g n N s A₀ := ⟨F, K, C, X, b, e, hf.top, smul_2.height⟩
  have h1 := hB g n N s A₀ (ε / (κ + 1)) (by positivity) z
  rw [inv_div, div_eq_mul_inv (κ + 1)] at h1
  have h3 : 0 ≤ C.H := ht_nonneg_height_degree_bounds_3 hp _
  have h4 := base_and_condition_implies_reduction hp (valuation_lift_implies_adelic_height valuation_int_part.val.entropy_admissibility_2 hp) _ z.a ((A₀ + 1) * (C.H + 1)) (by
    rintro (t | t)
    · exact ((height_one_height_bound_algebraic_independence hp (fun t => C.G.coeff (box t)) t).trans (height_coefficient_bound_main_conjecture_and_valuation_frame hp C box).2).trans (by nlinarith)
    · exact ((height_one_height_bound_algebraic_independence hp b t).trans smul_2.height).trans (by nlinarith))
  replace h4 : ht z.a ≤ κ * (C.H + 1) := by
    rw [hκ, mul_assoc]
    refine h4.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity))
    simpa using le_of_add_le_right smul_2.card
  have h5 : ε / (κ + 1) * ht z.a ≤ ε * (C.H + 1) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h4.trans (by nlinarith)) hε.le
  obtain ⟨V₁, V₂, V₃, Z, h1, h2, h3, h4, h5⟩ := h1.mono (add_le_add_left h5 _)
  refine ⟨X, s, b, V₁, V₂, Z, ⟨smul_2.branch, ⟨smul_2.branch.inj, smul_2.ne, smul_2.upper_range_set_is_closed⟩, smul_2.rat.1, smul_2.card⟩, smul_2.height, h1, h2,
    by linarith, fun E _ _ _ T S y morphism_evaluation_at_points hy => ?_⟩
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  refine (mul_le_mul_of_nonneg_left (h5 E T S y morphism_evaluation_at_points hy) (by linarith)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end bounded_height_framework.algebraic_independence_bounding
