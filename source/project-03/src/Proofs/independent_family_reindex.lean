import Proofs.lattice_approximation_construction_2

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

private theorem bijective_reindex_preserves_independence {α β : Type} [Fintype α] [Fintype β] {V : product_finite_type → α} (h : uniform_random_variable V) (f : α → β) (g : β → α)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) : uniform_random_variable fun ω => f (V ω) :=
  convex_finset_sum_and_digit_independence.bijective_image_preserves_property h (Function.bijective_iff_has_inverse.2 ⟨g, hl, hr⟩)

private theorem independent_translation_commute {Γ Δ : Type} {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ}
    (h : Indep Z Z') {x y y' : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : stabilizer_of_fixed_point Z x) (hy : stabilizer_of_fixed_point Z' y) (hy' : stabilizer_of_fixed_point Z' y') :
    y' ⊞₂ (x ⊞₂ y) = x ⊞₂ (y ⊞₂ y') := by
  rw [add2_comm y' (x ⊞₂ y), (isometry_and_assoc_independent h hN hx hy hy').2]

theorem scaling_commutes_with_projection_lattice_approximation_construction_2 : scaling_commutes_with_projection_lattice_approximation_construction_3 := by
  intro p _ _ W _ j l R ρ q hl hq E hE
  obtain ⟨E', h_k_exists_2, ind⟩ := exists_independent_surjective (ZMod (p ^ (j + 1))) hE.1
  have u : uniform_random_variable (computable_pair_computable_function_closure_5_2 E E') := indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hE, h_k_exists_2, ind.symm⟩
  obtain ⟨κ, hκ⟩ := carry_addition_cocycle (p := p) j
  have four : uniform_random_variable fun ω => ((zmod_digit_extraction p 0 (E ω), zmod_digit_extraction p 0 (E' ω)), (zmod_divide_by_p p j (E ω), zmod_divide_by_p p j (E' ω))) :=
    (convex_finset_sum_and_digit_independence.bijective_image_preserves_property u ((digit_carry_pair_bijective j).prodMap (digit_carry_pair_bijective j))).comp
      (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.prodProdProdComm _ _ _ _))
  let N : product_finite_type → ZMod p := zmod_digit_extraction p 0 ∘ E
  let N' : product_finite_type → ZMod p := zmod_digit_extraction p 0 ∘ E'
  let L : product_finite_type → ZMod (p ^ j) := zmod_divide_by_p p j ∘ E
  let L' : product_finite_type → ZMod (p ^ j) := zmod_divide_by_p p j ∘ E'
  let S : product_finite_type → ZMod (p ^ j) := fun ω => L ω + L' ω
  have hA : uniform_random_variable (computable_pair_computable_function_closure_5_2 N (computable_pair_computable_function_closure_5_2 N' (computable_pair_computable_function_closure_5_2 L' S))) := bijective_reindex_preserves_independence four (fun x => (x.1.1, (x.1.2, (x.2.2, x.2.1 + x.2.2))))
    (fun y => ((y.1, y.2.1), (y.2.2.2 - y.2.2.1, y.2.2.1))) (fun x => by simp) (fun y => by simp)
  have hB : uniform_random_variable (computable_pair_computable_function_closure_5_2 N' (computable_pair_computable_function_closure_5_2 N (computable_pair_computable_function_closure_5_2 S L'))) := bijective_reindex_preserves_independence four (fun x => (x.1.2, (x.1.1, (x.2.1 + x.2.2, x.2.2))))
    (fun y => ((y.2.1, y.1), (y.2.2.1 - y.2.2.2, y.2.2.2))) (fun x => by simp) (fun y => by simp)
  have hC : uniform_random_variable (computable_pair_computable_function_closure_5_2 N (computable_pair_computable_function_closure_5_2 N' (computable_pair_computable_function_closure_5_2 L L'))) := bijective_reindex_preserves_independence four (fun x => (x.1.1, (x.1.2, x.2)))
    (fun y => ((y.1, y.2.1), y.2.2)) (fun x => by simp) (fun y => by simp)
  obtain ⟨h_indep_pair_8, hA₁, iA⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hA
  obtain ⟨h_indep_pair_6, hA₂, indep_pair_bound⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hA₁
  obtain ⟨h_proper_analytic_action, uS, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hA₂
  obtain ⟨-, hB₁, identity_in_set⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hB
  obtain ⟨-, -, iB'⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hB₁
  obtain ⟨-, hC₁, iC⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hC
  obtain ⟨-, h_action_3, h_alg_c⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hC₁
  obtain ⟨indep_pair, -, h_prob_indep_bound_2⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (convex_finset_sum_and_digit_independence.pointwise_sum_is_sum_free u)
  have h_measurable_wrt : measurable_wrt (computable_pair_computable_function_closure_5_2 N' fun ω => E ω + E' ω) (computable_pair_computable_function_closure_5_2 N' (computable_pair_computable_function_closure_5_2 N S)) := fun ω ω' e => by
    simp only [computable_pair_computable_function_closure_5_2, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    refine ⟨e.1, (digit_carry_pair_bijective j).1 ?_⟩
    simp only [Prod.mk.injEq, digit_zero_additive_probabilistic_independence_bounds_2, hκ]
    rw [e.2.2, e.1, e.2.1]
    exact ⟨rfl, rfl⟩
  have h_measurable_6 : measurable_wrt (computable_pair_computable_function_closure_5_2 N' (computable_pair_computable_function_closure_5_2 N S)) (computable_pair_computable_function_closure_5_2 N' fun ω => E ω + E' ω) := fun ω ω' e => by
    simp only [computable_pair_computable_function_closure_5_2, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    have d := congrArg (zmod_digit_extraction p 0) e.2
    have h := congrArg (zmod_divide_by_p p j) e.2
    rw [digit_zero_additive_probabilistic_independence_bounds_2, digit_zero_additive_probabilistic_independence_bounds_2, e.1] at d
    have denominator_bound_bound_expression_positivity := add_right_cancel d
    rw [hκ, hκ, e.1, denominator_bound_bound_expression_positivity] at h
    exact ⟨e.1, denominator_bound_bound_expression_positivity, add_right_cancel h⟩

  have eqv : Eqv fun E => ρ • q E := fun g E hE => by
    show g • ρ • q E = ρ • q (loc_rename g E)
    rw [smul_comm, hq.eqv g E hE]
  have h_equiv_action : Eqv fun E => ρ • pre R q E := fun g E hE => by
    obtain ⟨e, L₁, -⟩ := (indep_pair_iff_probabilistic_independence_bounds_2 (E := zmod_digit_extraction p 0 ∘ E) (E' := zmod_divide_by_p p j ∘ E)).1
      (convex_finset_sum_and_digit_independence.bijective_image_preserves_property hE (digit_carry_pair_bijective j))
    show g • ρ • pre R q E = ρ • pre R q (loc_rename g E)
    rw [smul_comm, pre, pre, smul_add_2, smul_comm g R, group_action_on g e.1, hq.eqv g _ L₁]
    rfl
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, s + l = ρ * R := ⟨ρ * R - l, tsub_add_cancel_of_le hl⟩
  set a := kernel_quotient_path_construction W N'
  set Q := ρ • q L'
  set F' := l • kernel_quotient_path_construction W fun ω => E ω + E' ω with hF'
  have le_add_dup : is_nonpositive_on_special_set a := loc_implies_of_map h_indep_pair_6.1
  have fa : stabilizer_of_fixed_point N' a := satisfies_probabilistic_independence_bounds_2 h_indep_pair_6.1
  have nb : is_nonpositive_on_special_set (l • kernel_quotient_path_construction W N) := (loc_implies_of_map h_indep_pair_8.1).smul l
  have fb : stabilizer_of_fixed_point N (l • kernel_quotient_path_construction W N) := (config_range_nonempty_closed N).1.smul l _ (satisfies_probabilistic_independence_bounds_2 h_indep_pair_8.1)
  have lattice_relation_polynomial_family : stabilizer_of_fixed_point S (l • kernel_quotient_path_construction W S) := (config_range_nonempty_closed S).1.smul l _ (satisfies_probabilistic_independence_bounds_2 uS.1)
  have eval_mv_poly_times_discriminant_power : stabilizer_of_fixed_point L' Q := (config_range_nonempty_closed L').1.smul ρ _ (hq.eqv.holds_operator_norm_indicator_properties h_proper_analytic_action)
  have h_finite_place_log : is_nonpositive_on_special_set F' := (loc_implies_of_map indep_pair.1).smul l
  have main_upper_bound_expression : stabilizer_of_fixed_point (fun ω => E ω + E' ω) F' := (config_range_nonempty_closed _).1.smul l _ (satisfies_probabilistic_independence_bounds_2 indep_pair.1)
  have h_gamma_bound_6 : measurable_wrt N' E' := fun _ _ e => congrArg (zmod_digit_extraction p 0) e
  have measurable_wrt_map : measurable_wrt L' E' := fun _ _ e => congrArg (zmod_divide_by_p p j) e
  have h_stabilizer_smul : ∀ c : ℝ≥0, stabilizer_of_fixed_point N' (c • a) := fun c => (config_range_nonempty_closed N').1.smul c _ fa
  have threshold_bound_height_bound_thue_siegel : stabilizer_of_fixed_point E' (Q ⊞₂ s • a) := (config_range_nonempty_closed E').1.box _ (eval_mv_poly_times_discriminant_power.mono measurable_wrt_map) _ ((h_stabilizer_smul s).mono h_gamma_bound_6)
  have key : ρ • pre R q E' ⊞₂ F' = l • kernel_quotient_path_construction W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • kernel_quotient_path_construction W S)) := by
    have h_indep_shifted_2 : Indep N' (computable_pair_computable_function_closure_5_2 N S) := identity_in_set.mono (renaming_stabilizer_and_projections.measurable_self _) fun _ _ e => by
      simp only [computable_pair_computable_function_closure_5_2, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, e.2.1⟩
    have split : l • a ⊞₂ F' = l • a ⊞₂ (l • kernel_quotient_path_construction W N ⊞₂ l • kernel_quotient_path_construction W S) := by
      rw [hF', ← smul_sup_x, ← smul_sup_x, ← smul_sup_x, ← (independent_gaussian_additivity (h_prob_indep_bound_2.symm.mono h_gamma_bound_6 (renaming_stabilizer_and_projections.measurable_self _))).1,
        invariant_under_mutual_refinement h_measurable_wrt h_measurable_6, (independent_gaussian_additivity h_indep_shifted_2).1, (independent_gaussian_additivity (iB'.mono (renaming_stabilizer_and_projections.measurable_self _) (renaming_stabilizer_and_projections.relation_left_projection _ _))).1]
    have o₁ : measurable_wrt S (computable_pair_computable_function_closure_5_2 N' (computable_pair_computable_function_closure_5_2 L' S)) := fun _ _ e => congrArg (fun x => x.2.2) e
    have o₂ : measurable_wrt N' (computable_pair_computable_function_closure_5_2 N' (computable_pair_computable_function_closure_5_2 L' S)) := fun _ _ e => congrArg (fun x => x.1) e
    have tolerance_epsilon : measurable_wrt L' (computable_pair_computable_function_closure_5_2 N' (computable_pair_computable_function_closure_5_2 L' S)) := fun _ _ e => congrArg (fun x => x.2.1) e
    have h_stabilizer : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 N' (computable_pair_computable_function_closure_5_2 L' S)) (l • kernel_quotient_path_construction W S ⊞₂ l • a) := (config_range_nonempty_closed _).1.box _ (lattice_relation_polynomial_family.mono o₁) _ ((h_stabilizer_smul l).mono o₂)
    have h_stabilizer_fixed_pt_2 : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 N' (computable_pair_computable_function_closure_5_2 L' S)) (Q ⊞₂ s • a) := (config_range_nonempty_closed _).1.box _ (eval_mv_poly_times_discriminant_power.mono tolerance_epsilon) _ ((h_stabilizer_smul s).mono o₂)
    have prod := (pythagorean_independent_families indep_pair_bound (le_add_dup.smul l) (le_add_dup.smul s) (by rw [midpoint_smul_add]; exact le_add_dup.smul _) (h_stabilizer_smul l) (h_stabilizer_smul s)
      (lattice_relation_polynomial_family.mono (renaming_stabilizer_and_projections.relation_right_projection _ _)) (eval_mv_poly_times_discriminant_power.mono (renaming_stabilizer_and_projections.relation_left_projection _ _))).2.2
    rw [pre, smul_sup_x, smul_smul, add2_comm _ Q, ← hs, ← inner_product_identities.smul_add_collapse,
      add2_comm (Q ⊞₂ s • a ⊞₂ l • a) F', add2_comm (Q ⊞₂ s • a) (l • a),
      ← independent_translation_commute h_prob_indep_bound_2 h_finite_place_log main_upper_bound_expression ((h_stabilizer_smul l).mono h_gamma_bound_6) threshold_bound_height_bound_thue_siegel, add2_comm F' (l • a), split,
      independent_translation_commute iA nb fb (lattice_relation_polynomial_family.mono o₁) ((h_stabilizer_smul l).mono o₂), independent_translation_commute iA nb fb h_stabilizer h_stabilizer_fixed_pt_2, add2_comm (l • kernel_quotient_path_construction W S) (l • a),
      add2_comm Q (s • a), prod, midpoint_smul_add, add_comm l s, add2_comm (l • kernel_quotient_path_construction W S) Q]

  have fU : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 L L') (Q ⊞₂ l • kernel_quotient_path_construction W S) := (config_range_nonempty_closed _).1.box _ (eval_mv_poly_times_discriminant_power.mono (renaming_stabilizer_and_projections.relation_right_projection _ _)) _
    (lattice_relation_polynomial_family.mono fun _ _ e => by simp only [computable_pair_computable_function_closure_5_2, Prod.mk.injEq] at e; simp only [S, e.1, e.2])
  have h_measurable_wrt_2 : measurable_wrt E (computable_pair_computable_function_closure_5_2 N L) := fun _ _ e => (digit_carry_pair_bijective j).1 e
  have measurable_shifted : measurable_wrt (computable_pair_computable_function_closure_5_2 N L) E := fun _ _ e => by simp only [computable_pair_computable_function_closure_5_2, N, L, Function.comp, e]
  calc closed_under W l (fun E => ρ • pre R q E) E = proj_onto_config_range E (ρ • pre R q E' ⊞₂ F') := equals_shift h_equiv_action l u
    _ = proj_onto_config_range (computable_pair_computable_function_closure_5_2 N L) (l • kernel_quotient_path_construction W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • kernel_quotient_path_construction W S))) := by rw [key, barycenter_well_defined h_measurable_wrt_2 measurable_shifted]
    _ = l • kernel_quotient_path_construction W N ⊞₂ proj_onto_config_range L (Q ⊞₂ l • kernel_quotient_path_construction W S) :=
      proj_add_two_independent iC h_alg_c (renaming_stabilizer_and_projections.relation_left_projection _ _) nb fb (le_add_dup.smul _) (h_stabilizer_smul _) fU
    _ = pre l (closed_under W l fun E => ρ • q E) E := by rw [pre, equals_shift eqv l h_action_3]

end bounded_height_framework.E.lattice_approximation_construction
