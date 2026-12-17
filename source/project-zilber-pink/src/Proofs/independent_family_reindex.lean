import Proofs.lattice_approximation_construction_2

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

private theorem bijective_reindex_preserves_independence {α β : Type} [Fintype α] [Fintype β] {V : saturation_set → α} (h : proper_analytic_action_data V) (f : α → β) (g : β → α)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) : proper_analytic_action_data fun ω => f (V ω) :=
  convex_finset_sum_and_digit_independence.bijective_map_preserves_independent h (Function.bijective_iff_has_inverse.2 ⟨g, hl, hr⟩)

private theorem independent_translation_commute {Γ Δ : Type} {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] {Z : saturation_set → Γ} {Z' : saturation_set → Δ}
    (h : Indep Z Z') {x y y' : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : stabilizer_of_coloring Z x) (hy : stabilizer_of_coloring Z' y) (hy' : stabilizer_of_coloring Z' y') :
    y' ⊞₂ (x ⊞₂ y) = x ⊞₂ (y ⊞₂ y') := by
  rw [op_commutativity y' (x ⊞₂ y), (dist_add_indep_eq h hN hx hy hy').2]

theorem scaling_commutes_with_projection_lattice_approximation_construction_2 : scaling_commutes_with_projection_lattice_approximation_construction_3 := by
  intro p _ _ W _ j l R ρ q hl hq E hE
  obtain ⟨E', h_k_exists_3, ind⟩ := integer_module_rank_bound (ZMod (p ^ (j + 1))) hE.1
  have u : proper_analytic_action_data (pair_height_add E E') := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hE, h_k_exists_3, ind.symm⟩
  obtain ⟨κ, hκ⟩ := trunc_additive_cocycle (p := p) j
  have four : proper_analytic_action_data fun ω => ((distribution_concentration_property p 0 (E ω), distribution_concentration_property p 0 (E' ω)), (divide_to_zmod_p_pow_j p j (E ω), divide_to_zmod_p_pow_j p j (E' ω))) :=
    (convex_finset_sum_and_digit_independence.bijective_map_preserves_independent u ((digit_trunc_bijective j).prodMap (digit_trunc_bijective j))).comp
      (equiv_is_measurable (Equiv.prodProdProdComm _ _ _ _))
  let N : saturation_set → ZMod p := distribution_concentration_property p 0 ∘ E
  let N' : saturation_set → ZMod p := distribution_concentration_property p 0 ∘ E'
  let L : saturation_set → ZMod (p ^ j) := divide_to_zmod_p_pow_j p j ∘ E
  let L' : saturation_set → ZMod (p ^ j) := divide_to_zmod_p_pow_j p j ∘ E'
  let S : saturation_set → ZMod (p ^ j) := fun ω => L ω + L' ω
  have hA : proper_analytic_action_data (pair_height_add N (pair_height_add N' (pair_height_add L' S))) := bijective_reindex_preserves_independence four (fun x => (x.1.1, (x.1.2, (x.2.2, x.2.1 + x.2.2))))
    (fun y => ((y.1, y.2.1), (y.2.2.2 - y.2.2.1, y.2.2.1))) (fun x => by simp) (fun y => by simp)
  have hB : proper_analytic_action_data (pair_height_add N' (pair_height_add N (pair_height_add S L'))) := bijective_reindex_preserves_independence four (fun x => (x.1.2, (x.1.1, (x.2.1 + x.2.2, x.2.2))))
    (fun y => ((y.2.1, y.1), (y.2.2.1 - y.2.2.2, y.2.2.2))) (fun x => by simp) (fun y => by simp)
  have hC : proper_analytic_action_data (pair_height_add N (pair_height_add N' (pair_height_add L L'))) := bijective_reindex_preserves_independence four (fun x => (x.1.1, (x.1.2, x.2)))
    (fun y => ((y.1, y.2.1), y.2.2)) (fun x => by simp) (fun y => by simp)
  obtain ⟨h_indep_pair_17, hA₁, iA⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hA
  obtain ⟨h_indep_pair_14, hA₂, indep_pair_bound_2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hA₁
  obtain ⟨h_proper_analytic_action, uS, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hA₂
  obtain ⟨-, hB₁, identity_in_set⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hB
  obtain ⟨-, -, iB'⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hB₁
  obtain ⟨-, hC₁, iC⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hC
  obtain ⟨-, h_action_3, h_alg_c⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hC₁
  obtain ⟨indep_pair_4, -, h_prob_indep_bound_4⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (convex_finset_sum_and_digit_independence.pairwise_indep_sum u)
  have h_measurable_wrt_4 : measurable_wrt (pair_height_add N' fun ω => E ω + E' ω) (pair_height_add N' (pair_height_add N S)) := fun ω ω' e => by
    simp only [pair_height_add, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    refine ⟨e.1, (digit_trunc_bijective j).1 ?_⟩
    simp only [Prod.mk.injEq, digit_zero_additive_probabilistic_independence_bounds_3, hκ]
    rw [e.2.2, e.1, e.2.1]
    exact ⟨rfl, rfl⟩
  have h_measurable_23 : measurable_wrt (pair_height_add N' (pair_height_add N S)) (pair_height_add N' fun ω => E ω + E' ω) := fun ω ω' e => by
    simp only [pair_height_add, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    have d := congrArg (distribution_concentration_property p 0) e.2
    have h := congrArg (divide_to_zmod_p_pow_j p j) e.2
    rw [digit_zero_additive_probabilistic_independence_bounds_3, digit_zero_additive_probabilistic_independence_bounds_3, e.1] at d
    have denominator_bound_bound_expression_positivity := add_right_cancel d
    rw [hκ, hκ, e.1, denominator_bound_bound_expression_positivity] at h
    exact ⟨e.1, denominator_bound_bound_expression_positivity, add_right_cancel h⟩

  have eqv : Eqv fun E => ρ • q E := fun g E hE => by
    show g • ρ • q E = ρ • q (loc_action g E)
    rw [smul_comm, hq.eqv g E hE]
  have h_equiv_action : Eqv fun E => ρ • pre R q E := fun g E hE => by
    obtain ⟨e, L₁, -⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := distribution_concentration_property p 0 ∘ E) (E' := divide_to_zmod_p_pow_j p j ∘ E)).1
      (convex_finset_sum_and_digit_independence.bijective_map_preserves_independent hE (digit_trunc_bijective j))
    show g • ρ • pre R q E = ρ • pre R q (loc_action g E)
    rw [smul_comm, pre, pre, smul_add_distributive, smul_comm g R, W_equivariance g e.1, hq.eqv g _ L₁]
    rfl
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, s + l = ρ * R := ⟨ρ * R - l, tsub_add_cancel_of_le hl⟩
  set a := gamma_condition W N'
  set Q := ρ • q L'
  set F' := l • gamma_condition W fun ω => E ω + E' ω with hF'
  have le_add_dup : is_nonpositive_on_special_set a := loc_implies_of_construction h_indep_pair_14.1
  have fa : stabilizer_of_coloring N' a := W_Z_satisfies_predicate h_indep_pair_14.1
  have nb : is_nonpositive_on_special_set (l • gamma_condition W N) := (loc_implies_of_construction h_indep_pair_17.1).smul l
  have fb : stabilizer_of_coloring N (l • gamma_condition W N) := (fixed_set_of_cocycle_nonempty_closed N).1.smul l _ (W_Z_satisfies_predicate h_indep_pair_17.1)
  have A_factorial_bound : stabilizer_of_coloring S (l • gamma_condition W S) := (fixed_set_of_cocycle_nonempty_closed S).1.smul l _ (W_Z_satisfies_predicate uS.1)
  have eval_mv_poly_times_discriminant_power : stabilizer_of_coloring L' Q := (fixed_set_of_cocycle_nonempty_closed L').1.smul ρ _ (hq.eqv.span_implies h_proper_analytic_action)
  have h_finite_place_log : is_nonpositive_on_special_set F' := (loc_implies_of_construction indep_pair_4.1).smul l
  have main_upper_bound_expression : stabilizer_of_coloring (fun ω => E ω + E' ω) F' := (fixed_set_of_cocycle_nonempty_closed _).1.smul l _ (W_Z_satisfies_predicate indep_pair_4.1)
  have h_gamma_bound_9 : measurable_wrt N' E' := fun _ _ e => congrArg (distribution_concentration_property p 0) e
  have measurable_wrt_map : measurable_wrt L' E' := fun _ _ e => congrArg (divide_to_zmod_p_pow_j p j) e
  have h_stabilizer_smul : ∀ c : ℝ≥0, stabilizer_of_coloring N' (c • a) := fun c => (fixed_set_of_cocycle_nonempty_closed N').1.smul c _ fa
  have threshold_bound_height_bound_thue_siegel : stabilizer_of_coloring E' (Q ⊞₂ s • a) := (fixed_set_of_cocycle_nonempty_closed E').1.box _ (eval_mv_poly_times_discriminant_power.mono measurable_wrt_map) _ ((h_stabilizer_smul s).mono h_gamma_bound_9)
  have key : ρ • pre R q E' ⊞₂ F' = l • gamma_condition W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • gamma_condition W S)) := by
    have h_indep_shifted_5 : Indep N' (pair_height_add N S) := identity_in_set.mono (renaming_stabilizer_and_projections.Z_independent_of_itself _) fun _ _ e => by
      simp only [pair_height_add, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, e.2.1⟩
    have split : l • a ⊞₂ F' = l • a ⊞₂ (l • gamma_condition W N ⊞₂ l • gamma_condition W S) := by
      rw [hF', ← box_equivariant, ← box_equivariant, ← box_equivariant, ← (indep_pair_map_add_and_orthogonal (h_prob_indep_bound_4.symm.mono h_gamma_bound_9 (renaming_stabilizer_and_projections.Z_independent_of_itself _))).1,
        W_eq_of_mutual_equiv h_measurable_wrt_4 h_measurable_23, (indep_pair_map_add_and_orthogonal h_indep_shifted_5).1, (indep_pair_map_add_and_orthogonal (iB'.mono (renaming_stabilizer_and_projections.Z_independent_of_itself _) (renaming_stabilizer_and_projections.array_satisfies_property_with_shift _ _))).1]
    have o₁ : measurable_wrt S (pair_height_add N' (pair_height_add L' S)) := fun _ _ e => congrArg (fun x => x.2.2) e
    have o₂ : measurable_wrt N' (pair_height_add N' (pair_height_add L' S)) := fun _ _ e => congrArg (fun x => x.1) e
    have tolerance_epsilon : measurable_wrt L' (pair_height_add N' (pair_height_add L' S)) := fun _ _ e => congrArg (fun x => x.2.1) e
    have h_stabilizer_7 : stabilizer_of_coloring (pair_height_add N' (pair_height_add L' S)) (l • gamma_condition W S ⊞₂ l • a) := (fixed_set_of_cocycle_nonempty_closed _).1.box _ (A_factorial_bound.mono o₁) _ ((h_stabilizer_smul l).mono o₂)
    have h_stabilizer_fixed_pt_4 : stabilizer_of_coloring (pair_height_add N' (pair_height_add L' S)) (Q ⊞₂ s • a) := (fixed_set_of_cocycle_nonempty_closed _).1.box _ (eval_mv_poly_times_discriminant_power.mono tolerance_epsilon) _ ((h_stabilizer_smul s).mono o₂)
    have prod := (pythagorean_indep_families indep_pair_bound_2 (le_add_dup.smul l) (le_add_dup.smul s) (by rw [op_smul_add]; exact le_add_dup.smul _) (h_stabilizer_smul l) (h_stabilizer_smul s)
      (A_factorial_bound.mono (renaming_stabilizer_and_projections.Z_satisfies_property_with_shift _ _)) (eval_mv_poly_times_discriminant_power.mono (renaming_stabilizer_and_projections.array_satisfies_property_with_shift _ _))).2.2
    rw [pre, box_equivariant, smul_smul, op_commutativity _ Q, ← hs, ← inner_product_identities.op_smul_same_add,
      op_commutativity (Q ⊞₂ s • a ⊞₂ l • a) F', op_commutativity (Q ⊞₂ s • a) (l • a),
      ← independent_translation_commute h_prob_indep_bound_4 h_finite_place_log main_upper_bound_expression ((h_stabilizer_smul l).mono h_gamma_bound_9) threshold_bound_height_bound_thue_siegel, op_commutativity F' (l • a), split,
      independent_translation_commute iA nb fb (A_factorial_bound.mono o₁) ((h_stabilizer_smul l).mono o₂), independent_translation_commute iA nb fb h_stabilizer_7 h_stabilizer_fixed_pt_4, op_commutativity (l • gamma_condition W S) (l • a),
      op_commutativity Q (s • a), prod, op_smul_add, add_comm l s, op_commutativity (l • gamma_condition W S) Q]

  have fU : stabilizer_of_coloring (pair_height_add L L') (Q ⊞₂ l • gamma_condition W S) := (fixed_set_of_cocycle_nonempty_closed _).1.box _ (eval_mv_poly_times_discriminant_power.mono (renaming_stabilizer_and_projections.Z_satisfies_property_with_shift _ _)) _
    (A_factorial_bound.mono fun _ _ e => by simp only [pair_height_add, Prod.mk.injEq] at e; simp only [S, e.1, e.2])
  have h_measurable_wrt_11 : measurable_wrt E (pair_height_add N L) := fun _ _ e => (digit_trunc_bijective j).1 e
  have measurable_shifted_3 : measurable_wrt (pair_height_add N L) E := fun _ _ e => by simp only [pair_height_add, N, L, Function.comp, e]
  calc meet_ladder W l (fun E => ρ • pre R q E) E = preserves_truncation E (ρ • pre R q E' ⊞₂ F') := equiv_map_expansion h_equiv_action l u
    _ = preserves_truncation (pair_height_add N L) (l • gamma_condition W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • gamma_condition W S))) := by rw [key, barycenter_eq_of_equivalent h_measurable_wrt_11 measurable_shifted_3]
    _ = l • gamma_condition W N ⊞₂ preserves_truncation L (Q ⊞₂ l • gamma_condition W S) :=
      double_projection_simplification iC h_alg_c (renaming_stabilizer_and_projections.array_satisfies_property_with_shift _ _) nb fb (le_add_dup.smul _) (h_stabilizer_smul _) fU
    _ = pre l (meet_ladder W l fun E => ρ • q E) E := by rw [pre, equiv_map_expansion eqv l h_action_3]

end bounded_height_framework.E.lattice_approximation_construction
