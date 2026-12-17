import Proofs.lattice_approximation_ladder

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

private theorem property_preserved_under_up {x : modular_function_space W j} (hx : eqv_and_measurable_structure x) : eqv_and_measurable_structure (x.up (j + 1)) :=
  ⟨hx.eqv.comp (lift_map_is_injective (Nat.le_succ j)), fun _ hE =>
      hx.top_and_satisfy _ (hE.comp (lift_map_is_injective (Nat.le_succ j)))⟩

private theorem map_equals_pre_one (x : modular_function_space W j) : lift_one_plus x = pre 1 x := funext fun L => by simp [lift_one_plus, pre]

private theorem up_compatibility_lattice_approximation_construction (x : modular_function_space W j) : (lift_one_plus x).up (j + 1 + 1) = lift_one_plus (x.up (j + 1)) :=
  funext fun L => by
  have low : zmod_digit_extraction p 0 ∘ subgroup_map p (j + 1) ∘ L = zmod_digit_extraction p 0 ∘ L :=
      funext fun ω => digit_invariant_under_lift (by omega) (by omega) _
  have high : zmod_divide_by_p p j ∘ subgroup_map p (j + 1) ∘ L = subgroup_map p j ∘ zmod_divide_by_p p (j + 1) ∘ L :=
    funext fun ω => (convex_finset_sum_and_digit_independence.truncation_compatibility_convex_finset_sum_and_digit_independence_2 (Nat.le_succ j) _).symm
  simp only [modular_function_space.up, lift_one_plus, low, high]

theorem pre_preserves_triple_approximation (pre_comp_identity : pre_composition_decomposition) (h_pre_image_preserves : pre_monotonicity) :
    pre_preserves := by
  intro p _ _ W _ j l θ R t x q x' hp hsum h
  obtain ⟨⟨iterate_99, proj_onto_config_range_eq, evaluation_norm_bound⟩, ⟨lx, h_lx_bound, lq⟩, split⟩ := h
  have one : ∀ {k} {y : modular_function_space W k}, Le y (kernel_quotient_path_construction W) → Le y fun E => (1 : ℝ≥0) • kernel_quotient_path_construction W E := fun hy => by
    simpa using hy
  have j_invariant_formula := h_pre_image_preserves iterate_99 (one lx)
  have h_applied_4 := h_pre_image_preserves proj_onto_config_range_eq (one h_lx_bound)
  have main_estimate_probabilistic_independence_bounds_2 := h_pre_image_preserves evaluation_norm_bound lq
  have nu := property_preserved_under_up proj_onto_config_range_eq
  refine ⟨⟨map_equals_pre_one x ▸ j_invariant_formula.1, map_equals_pre_one x' ▸ h_applied_4.1, main_estimate_probabilistic_independence_bounds_2.1⟩, ⟨?_, ?_, main_estimate_probabilistic_independence_bounds_2.2.1⟩, ?_⟩
  · rw [map_equals_pre_one]
    simpa using j_invariant_formula.2.1
  · rw [map_equals_pre_one]
    simpa using h_applied_4.2.1
  intro Δ A₁ A₂ Z c hA hi hc
  have all : uniform_random_variable (shifted_pair (shifted_pair (zmod_digit_extraction p 0 ∘ A₁) (zmod_digit_extraction p 0 ∘ A₂))
      (shifted_pair (zmod_divide_by_p p (j + 1) ∘ A₁) (zmod_divide_by_p p (j + 1) ∘ A₂))) :=
    (convex_finset_sum_and_digit_independence.bijective_image_preserves_property hA ((digit_carry_pair_bijective (j + 1)).prodMap
        (digit_carry_pair_bijective (j + 1)))).comp
      (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨hN, hB, hNB⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 all
  have h_indep_12 : Indep (shifted_pair (shifted_pair (zmod_digit_extraction p 0 ∘ A₁) (zmod_digit_extraction p 0 ∘ A₂))
      (shifted_pair (zmod_divide_by_p p (j + 1) ∘ A₁) (zmod_divide_by_p p (j + 1) ∘ A₂))) Z :=
    hi.mono (convex_finset_sum_and_digit_independence.relation_composition_right (fun a : ZMod (p ^ (j + 1 + 1)) × ZMod (p ^ (j + 1 + 1)) =>
      ((zmod_digit_extraction p 0 a.1, zmod_digit_extraction p 0 a.2), (zmod_divide_by_p p (j + 1) a.1, zmod_divide_by_p p (j + 1) a.2)))
          (shifted_pair A₁ A₂)) fun _ _ e => e
  have nonvanishing_period := indep_swap_pair hNB h_indep_12
  have h_omega_bound := sieve_projection_bounds.indep_trans_left h_indep_12 (sieve_projection_bounds.relation_right_projection _ _)
  have h_measurable_shifted_pair_2 : measurable_wrt (zmod_divide_by_p p (j + 1) ∘ A₁) (shifted_pair (shifted_pair (zmod_divide_by_p p (j + 1) ∘ A₁) (zmod_divide_by_p p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.fst (congrArg Prod.fst e)
  have h_measurable_5 : measurable_wrt (zmod_divide_by_p p (j + 1) ∘ A₂) (shifted_pair (shifted_pair (zmod_divide_by_p p (j + 1) ∘ A₁) (zmod_divide_by_p p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.snd (congrArg Prod.fst e)
  have h_eqv_measurable_2 : ∀ (y : modular_function_space W (j + 1)), eqv_and_measurable_structure y → ∀ s : ℤ,
      stabilizer_of_fixed_point (shifted_pair (shifted_pair (zmod_divide_by_p p (j + 1) ∘ A₁) (zmod_divide_by_p p (j + 1) ∘ A₂)) Z)
                                (y (span_scaled_element (zmod_divide_by_p p (j + 1) ∘ A₁) (zmod_divide_by_p p (j + 1) ∘ A₂) s)) :=
    fun y hy s => (hy.eqv.flat_implies (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hB s)).1).mono (shift_preserves_condition_weighted_triple_approximation h_measurable_shifted_pair_2 h_measurable_5 s)
  have h_mono := (nu.eqv.flat_implies (indep_pair_iff_probabilistic_independence_bounds_2.1 hB).2.1).mono h_measurable_5
  have fixes_extends_to_complex : ∀ v, stabilizer_of_fixed_point (shifted_pair (shifted_pair (zmod_divide_by_p p (j + 1) ∘ A₁) (zmod_divide_by_p p (j + 1) ∘ A₂)) Z) (c v) :=
    fun v => (hc v).mono (sieve_projection_bounds.relation_right_projection _ _)
  have h_stabilizer_fixed_pt : ∀ v : Fin 3, stabilizer_of_fixed_point (shifted_pair (shifted_pair (zmod_divide_by_p p (j + 1) ∘ A₁) (zmod_divide_by_p p (j + 1) ∘ A₂)) Z)
      ((l • x (span_scaled_element (zmod_divide_by_p p (j + 1) ∘ A₁) (zmod_divide_by_p p (j + 1) ∘ A₂) (degree_triple v)) ⊞₂ l • x'.up (j + 1)
          (zmod_divide_by_p p (j + 1) ∘ A₂)) ⊞₂ c v) :=
    fun v => cond_set_closed_add (cond_set_closed_add (cond_set_closed_smul (h_eqv_measurable_2 x iterate_99 _) l) (cond_set_closed_smul h_mono l)) (fixes_extends_to_complex v)
  have label : ∀ v : Fin 3, (l • lift_one_plus x (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ l • (lift_one_plus x').up (j + 1 + 1) A₂) ⊞₂ c v =
      l • kernel_quotient_path_construction W (shifted_pair (zmod_digit_extraction p 0 ∘ A₁) (zmod_digit_extraction p 0 ∘ A₂)) ⊞₂
        ((l • x (span_scaled_element (zmod_divide_by_p p (j + 1) ∘ A₁) (zmod_divide_by_p p (j + 1) ∘ A₂) (degree_triple v)) ⊞₂ l • x'.up (j + 1)
            (zmod_divide_by_p p (j + 1) ∘ A₂)) ⊞₂ c v) := by
    intro v
    rw [up_compatibility_lattice_approximation_construction, map_equals_pre_one, map_equals_pre_one, ← smul_sup_2, pre_comp_identity iterate_99 (one lx) nu A₁ A₂ hA,
        one_smul, smul_sup_2, smul_sup_2]
    exact (isometry_and_assoc_independent nonvanishing_period ((loc_implies_of_map hN.1).smul l) (cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 hN.1) l)
      (cond_set_closed_add (cond_set_closed_smul (h_eqv_measurable_2 x iterate_99 _) l) (cond_set_closed_smul h_mono l)) (fixes_extends_to_complex v)).2.symm
  have triple_map_eq : (weighted_triple_map_definition θ fun v => (l • lift_one_plus x (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ l • (lift_one_plus x').up (j + 1 + 1) A₂)
      ⊞₂ c v) =
      R • kernel_quotient_path_construction W (shifted_pair (zmod_digit_extraction p 0 ∘ A₁) (zmod_digit_extraction p 0 ∘ A₂)) ⊞₂ weighted_triple_map_definition θ fun v =>
        (l • x (span_scaled_element (zmod_divide_by_p p (j + 1) ∘ A₁) (zmod_divide_by_p p (j + 1) ∘ A₂) (degree_triple v)) ⊞₂ l • x'.up (j + 1)
            (zmod_divide_by_p p (j + 1) ∘ A₂)) ⊞₂ c v := by
    have weight : θ ≤ 3 * l := hsum ▸ le_self_add
    have epsilon_index : 3 * l - θ = R := by rw [← hsum, add_tsub_cancel_left]
    simp only [label]
    rw [weighted_triple_map_definition, scalar_extraction_from_sum (nat_injective_into_algebraic_closure hp) hN nonvanishing_period h_stabilizer_fixed_pt l 6, Nat.cast_ofNat,
      flow_shift_decomposition_probabilistic_independence_bounds hN nonvanishing_period (eval_preserves_valuation_condition (nat_injective_into_algebraic_closure hp) h_stabilizer_fixed_pt 6) weight, epsilon_index]
  have h_eq_5 : (pre R q (span_scaled_element A₁ A₂ 6) ⊞₂ R • (lift_one_plus x').up (j + 1 + 1) A₂) ⊞₂ weighted_triple_map_definition θ c =
      R • kernel_quotient_path_construction W (shifted_pair (zmod_digit_extraction p 0 ∘ A₁) (zmod_digit_extraction p 0 ∘ A₂)) ⊞₂
        ((q (span_scaled_element (zmod_divide_by_p p (j + 1) ∘ A₁) (zmod_divide_by_p p (j + 1) ∘ A₂) 6) ⊞₂ R • x'.up (j + 1)
            (zmod_divide_by_p p (j + 1) ∘ A₂)) ⊞₂ weighted_triple_map_definition θ c) := by
    have indexed_family_evaluation : R • lift_one_plus (x'.up (j + 1)) A₂ = pre R (fun E => R • x'.up (j + 1) E) A₂ := by
      simp only [lift_one_plus, pre, smul_sup_2]
    rw [up_compatibility_lattice_approximation_construction, indexed_family_evaluation, pre_comp_identity evaluation_norm_bound lq (modular_pair_constructions.equiv_smul_nonneg nu R) A₁ A₂ hA 6]
    exact (isometry_and_assoc_independent nonvanishing_period ((loc_implies_of_map hN.1).smul R) (cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 hN.1) R)
      (cond_set_closed_add (h_eqv_measurable_2 q evaluation_norm_bound 6) (cond_set_closed_smul h_mono R)) (weighted_triple_preserves_membership hp nonvanishing_period.2.1 fixes_extends_to_complex θ)).2.symm
  rw [triple_map_eq, h_eq_5]
  exact (pow_le_pow_left₀ dist_nonneg (weighted_triple_approximation.boxop_contractive_right _ _ _) 2).trans
      (split _ _ Z c hB h_omega_bound hc)

end bounded_height_framework.E.lattice_approximation_construction

end

end

section

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

private theorem bijection_preserves_property_lattice_approximation_construction {α β : Type} [Fintype α] [Fintype β] {V : product_finite_type → α} (h : uniform_random_variable V)
    (f : α → β) (g : β → α)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) : uniform_random_variable fun ω => f (V ω) :=
  convex_finset_sum_and_digit_independence.bijective_image_preserves_property h (Function.bijective_iff_has_inverse.2 ⟨g, hl, hr⟩)

private theorem independent_shift_identity {Γ Δ : Type} {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense]
    {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ}
    (h : Indep Z Z') {x y y' : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : stabilizer_of_fixed_point Z x) (hy : stabilizer_of_fixed_point Z' y)
    (hy' : stabilizer_of_fixed_point Z' y') :
    y' ⊞₂ (x ⊞₂ y) = x ⊞₂ (y ⊞₂ y') := by
  rw [add2_comm y' (x ⊞₂ y), (isometry_and_assoc_independent h hN hx hy hy').2]

theorem fintype_gauge_transform_commutes_with_pre : pre_commute := by
  intro p _ _ W _ j l R ρ q hl hq E hE
  obtain ⟨E', h_k_exists, ind⟩ := exists_independent_surjective (ZMod (p ^ (j + 1))) hE.1
  have u : uniform_random_variable (shifted_pair E E') := indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hE, h_k_exists, ind.symm⟩
  obtain ⟨κ, hκ⟩ := carry_addition_cocycle (p := p) j
  have four : uniform_random_variable fun ω => ((zmod_digit_extraction p 0 (E ω), zmod_digit_extraction p 0 (E' ω)), (zmod_divide_by_p p j (E ω), zmod_divide_by_p p j (E' ω))) :=
    (convex_finset_sum_and_digit_independence.bijective_image_preserves_property u ((digit_carry_pair_bijective j).prodMap (digit_carry_pair_bijective j))).comp
      (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.prodProdProdComm _ _ _ _))
  let N : product_finite_type → ZMod p := zmod_digit_extraction p 0 ∘ E
  let N' : product_finite_type → ZMod p := zmod_digit_extraction p 0 ∘ E'
  let L : product_finite_type → ZMod (p ^ j) := zmod_divide_by_p p j ∘ E
  let L' : product_finite_type → ZMod (p ^ j) := zmod_divide_by_p p j ∘ E'
  let S : product_finite_type → ZMod (p ^ j) := fun ω => L ω + L' ω
  have hA : uniform_random_variable (shifted_pair N (shifted_pair N' (shifted_pair L' S))) :=
      bijection_preserves_property_lattice_approximation_construction four (fun x => (x.1.1, (x.1.2, (x.2.2, x.2.1 + x.2.2))))
    (fun y => ((y.1, y.2.1), (y.2.2.2 - y.2.2.1, y.2.2.1))) (fun x => by simp) (fun y => by simp)
  have hB : uniform_random_variable (shifted_pair N' (shifted_pair N (shifted_pair S L'))) :=
      bijection_preserves_property_lattice_approximation_construction four (fun x => (x.1.2, (x.1.1, (x.2.1 + x.2.2, x.2.2))))
    (fun y => ((y.2.1, y.1), (y.2.2.1 - y.2.2.2, y.2.2.2))) (fun x => by simp) (fun y => by simp)
  have hC : uniform_random_variable (shifted_pair N (shifted_pair N' (shifted_pair L L'))) := bijection_preserves_property_lattice_approximation_construction four (fun x => (x.1.1, (x.1.2, x.2)))
    (fun y => ((y.1, y.2.1), y.2.2)) (fun x => by simp) (fun y => by simp)
  obtain ⟨h_indep_pair_6, hA₁, iA⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hA
  obtain ⟨h_indep_pair_5, hA₂, indep_pair_bound⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hA₁
  obtain ⟨h_proper_analytic_action, uS, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hA₂
  obtain ⟨-, hB₁, identity_in_set⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hB
  obtain ⟨-, -, iB'⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hB₁
  obtain ⟨-, hC₁, iC⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hC
  obtain ⟨-, h_action, h_alg_c⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hC₁
  obtain ⟨indep_pair_2, -, h_prob_indep_bound_2⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (convex_finset_sum_and_digit_independence.pointwise_sum_is_sum_free u)
  have h_measurable_wrt : measurable_wrt (shifted_pair N' fun ω => E ω + E' ω) (shifted_pair N' (shifted_pair N S)) := fun ω ω' e => by
    simp only [shifted_pair, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    refine ⟨e.1, (digit_carry_pair_bijective j).1 ?_⟩
    simp only [Prod.mk.injEq, digit_zero_additive_probabilistic_independence_bounds_2, hκ]
    rw [e.2.2, e.1, e.2.1]
    exact ⟨rfl, rfl⟩
  have h_measurable_4 : measurable_wrt (shifted_pair N' (shifted_pair N S)) (shifted_pair N' fun ω => E ω + E' ω) := fun ω ω' e => by
    simp only [shifted_pair, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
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
  have le_add_dup : is_nonpositive_on_special_set a := loc_implies_of_map h_indep_pair_5.1
  have fa : stabilizer_of_fixed_point N' a := satisfies_probabilistic_independence_bounds_2 h_indep_pair_5.1
  have nb : is_nonpositive_on_special_set (l • kernel_quotient_path_construction W N) := (loc_implies_of_map h_indep_pair_6.1).smul l
  have fb : stabilizer_of_fixed_point N (l • kernel_quotient_path_construction W N) := (config_range_nonempty_closed N).1.smul l _ (satisfies_probabilistic_independence_bounds_2 h_indep_pair_6.1)
  have lattice_relation_polynomial_family : stabilizer_of_fixed_point S (l • kernel_quotient_path_construction W S) := (config_range_nonempty_closed S).1.smul l _ (satisfies_probabilistic_independence_bounds_2 uS.1)
  have eval_mv_poly_times_discriminant_power : stabilizer_of_fixed_point L' Q := (config_range_nonempty_closed L').1.smul ρ _ (hq.eqv.flat_implies h_proper_analytic_action)
  have h_finite_place_log : is_nonpositive_on_special_set F' := (loc_implies_of_map indep_pair_2.1).smul l
  have main_upper_bound_expression : stabilizer_of_fixed_point (fun ω => E ω + E' ω) F' := (config_range_nonempty_closed _).1.smul l _ (satisfies_probabilistic_independence_bounds_2 indep_pair_2.1)
  have h_gamma_bound_4 : measurable_wrt N' E' := fun _ _ e => congrArg (zmod_digit_extraction p 0) e
  have measurable_wrt_map : measurable_wrt L' E' := fun _ _ e => congrArg (zmod_divide_by_p p j) e
  have h_stabilizer_smul : ∀ c : ℝ≥0, stabilizer_of_fixed_point N' (c • a) := fun c => (config_range_nonempty_closed N').1.smul c _ fa
  have threshold_bound_height_bound_thue_siegel : stabilizer_of_fixed_point E' (Q ⊞₂ s • a) := (config_range_nonempty_closed E').1.box _ (eval_mv_poly_times_discriminant_power.mono measurable_wrt_map) _ ((h_stabilizer_smul s).mono h_gamma_bound_4)
  have key : ρ • pre R q E' ⊞₂ F' = l • kernel_quotient_path_construction W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • kernel_quotient_path_construction W S)) := by
    have h_indep_shifted_2 : Indep N' (shifted_pair N S) := identity_in_set.mono (renaming_stabilizer_and_projections.measurable_self _) fun _ _ e => by
      simp only [shifted_pair, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, e.2.1⟩
    have split : l • a ⊞₂ F' = l • a ⊞₂ (l • kernel_quotient_path_construction W N ⊞₂ l • kernel_quotient_path_construction W S) := by
      rw [hF', ← smul_sup_2, ← smul_sup_2, ← smul_sup_2,
          ← (independent_gaussian_additivity (h_prob_indep_bound_2.symm.mono h_gamma_bound_4 (renaming_stabilizer_and_projections.measurable_self _))).1,
        invariant_under_mutual_refinement h_measurable_wrt h_measurable_4, (independent_gaussian_additivity h_indep_shifted_2).1,
            (independent_gaussian_additivity (iB'.mono (renaming_stabilizer_and_projections.measurable_self _) (renaming_stabilizer_and_projections.relation_left_projection _ _))).1]
    have o₁ : measurable_wrt S (shifted_pair N' (shifted_pair L' S)) := fun _ _ e => congrArg (fun x => x.2.2) e
    have o₂ : measurable_wrt N' (shifted_pair N' (shifted_pair L' S)) := fun _ _ e => congrArg (fun x => x.1) e
    have tolerance_epsilon : measurable_wrt L' (shifted_pair N' (shifted_pair L' S)) := fun _ _ e => congrArg (fun x => x.2.1) e
    have h_stabilizer : stabilizer_of_fixed_point (shifted_pair N' (shifted_pair L' S)) (l • kernel_quotient_path_construction W S ⊞₂ l • a) :=
        (config_range_nonempty_closed _).1.box _ (lattice_relation_polynomial_family.mono o₁) _ ((h_stabilizer_smul l).mono o₂)
    have h_stabilizer_fixed_pt_2 : stabilizer_of_fixed_point (shifted_pair N' (shifted_pair L' S)) (Q ⊞₂ s • a) :=
        (config_range_nonempty_closed _).1.box _ (eval_mv_poly_times_discriminant_power.mono tolerance_epsilon) _ ((h_stabilizer_smul s).mono o₂)
    have prod := (pythagorean_independent_families indep_pair_bound (le_add_dup.smul l) (le_add_dup.smul s) (by rw [midpoint_smul_add]; exact le_add_dup.smul _)
        (h_stabilizer_smul l) (h_stabilizer_smul s)
      (lattice_relation_polynomial_family.mono (renaming_stabilizer_and_projections.relation_right_projection _ _)) (eval_mv_poly_times_discriminant_power.mono (renaming_stabilizer_and_projections.relation_left_projection _ _))).2.2
    rw [pre, smul_sup_2, smul_smul, add2_comm _ Q, ← hs, ← inner_product_identities.smul_add_collapse,
      add2_comm (Q ⊞₂ s • a ⊞₂ l • a) F', add2_comm (Q ⊞₂ s • a) (l • a),
      ← independent_shift_identity h_prob_indep_bound_2 h_finite_place_log main_upper_bound_expression ((h_stabilizer_smul l).mono h_gamma_bound_4) threshold_bound_height_bound_thue_siegel, add2_comm F' (l • a), split,
      independent_shift_identity iA nb fb (lattice_relation_polynomial_family.mono o₁) ((h_stabilizer_smul l).mono o₂), independent_shift_identity iA nb fb h_stabilizer h_stabilizer_fixed_pt_2,
          add2_comm (l • kernel_quotient_path_construction W S) (l • a),
      add2_comm Q (s • a), prod, midpoint_smul_add, add_comm l s, add2_comm (l • kernel_quotient_path_construction W S) Q]

  have fU : stabilizer_of_fixed_point (shifted_pair L L') (Q ⊞₂ l • kernel_quotient_path_construction W S) :=
      (config_range_nonempty_closed _).1.box _ (eval_mv_poly_times_discriminant_power.mono (renaming_stabilizer_and_projections.relation_right_projection _ _)) _
    (lattice_relation_polynomial_family.mono fun _ _ e => by simp only [shifted_pair, Prod.mk.injEq] at e; simp only [S, e.1, e.2])
  have h_measurable_wrt_2 : measurable_wrt E (shifted_pair N L) := fun _ _ e => (digit_carry_pair_bijective j).1 e
  have measurable_shifted : measurable_wrt (shifted_pair N L) E := fun _ _ e => by simp only [shifted_pair, N, L, Function.comp, e]
  calc closed_under W l (fun E => ρ • pre R q E) E = proj_onto_config_range E (ρ • pre R q E' ⊞₂ F') := equals_shift h_equiv_action l u
    _ = proj_onto_config_range (shifted_pair N L) (l • kernel_quotient_path_construction W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • kernel_quotient_path_construction W S))) := by
      rw [key, barycenter_well_defined h_measurable_wrt_2 measurable_shifted]
    _ = l • kernel_quotient_path_construction W N ⊞₂ proj_onto_config_range L (Q ⊞₂ l • kernel_quotient_path_construction W S) :=
      proj_add_two_independent iC h_alg_c (renaming_stabilizer_and_projections.relation_left_projection _ _) nb fb (le_add_dup.smul _) (h_stabilizer_smul _) fU
    _ = pre l (closed_under W l fun E => ρ • q E) E := by rw [pre, equals_shift eqv l h_action]

end bounded_height_framework.E.lattice_approximation_construction

end

end

section

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}

private theorem digit_projections_independent {j : ℕ} {L : product_finite_type → ZMod (p ^ (j + 1))} (hL : uniform_random_variable L) :
    uniform_random_variable (zmod_digit_extraction p 0 ∘ L) ∧ uniform_random_variable (zmod_divide_by_p p j ∘ L) ∧ Indep (zmod_digit_extraction p 0 ∘ L) (zmod_divide_by_p p j ∘ L) :=
  indep_pair_iff_probabilistic_independence_bounds_2.1 (convex_finset_sum_and_digit_independence.bijective_image_preserves_property hL (digit_carry_pair_bijective j))

private theorem decomposition_zmod_lift {j : ℕ} {L : product_finite_type → ZMod (p ^ (j + 1))} (hL : uniform_random_variable L) :
    kernel_quotient_path_construction W L = kernel_quotient_path_construction W (zmod_digit_extraction p 0 ∘ L) ⊞₂ kernel_quotient_path_construction W (zmod_divide_by_p p j ∘ L) := by
  rw [← (independent_gaussian_additivity (digit_projections_independent hL).2.2).1]
  exact invariant_under_mutual_refinement (fun _ _ e => (digit_carry_pair_bijective j).1 e) fun _ _ e => by
    simp only [shifted_pair, Function.comp, e]

private theorem base_case_zmod_zero {D : dense_data_structure W} {η l : ℝ} (L : step_finite_decomposition D η l) :
    ∀ j (E : product_finite_type → ZMod (p ^ j)), uniform_random_variable E → zmod_truncate L j j E = kernel_quotient_path_construction W E
  | 0, E, _ => by
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    rw [show zmod_truncate L 0 0 = L.G 0 from rfl, L.zero]
    exact ((invariant_under_mutual_refinement (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans
        (gaussian_measure_constant_zero ())).symm
  | j + 1, E, hE => by
    rw [decomposition_zmod_lift hE, ← base_case_zmod_zero L j _ (digit_projections_independent hE).2.1]
    rfl

theorem ladder_top_level_identity_holds : diagonal_identity_lattice_approximation_construction := by
  intro p _ _ W _ j l η D L E hE
  exact base_case_zmod_zero L j E hE

end bounded_height_framework.E.lattice_approximation_construction

end

end

section

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

namespace inductive_step_multilevel
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Γ : Type} [Fintype Γ]

theorem equiv_respects_pointwise_eq {x y : (product_finite_type → Γ) → W.M.F} (h : ∀ E, uniform_random_variable E → x E = y E) (hy : eqv_and_measurable_structure y) : eqv_and_measurable_structure x where
  eqv g E hE := by rw [h E hE, h _ (hE.loc_rename g), hy.eqv g E hE]
  top_and_satisfy E hE := h E hE ▸ hy.top_and_satisfy E hE

theorem le_monotone_pointwise [AddCommGroup Γ] {x y z : (product_finite_type → Γ) → W.M.F} (h : ∀ E, uniform_random_variable E → x E = y E)
    (hy : Le y z) : Le x z :=
  fun E E' hE => by rw [h _ (show uniform_random_variable fun ω => E ω + E' ω from (hE.indep_pair_add_translation id).equivalence_pair_proj), h E hE.equivalence_pair_proj,
                      hy E E' hE]

theorem equiv_smul_nonneg {x : (product_finite_type → Γ) → W.M.F} (hx : eqv_and_measurable_structure x) (c : ℝ≥0) : eqv_and_measurable_structure fun E => c • x E where
  eqv g E hE := by rw [smul_comm, hx.eqv g E hE]
  top_and_satisfy E hE := (hx.top_and_satisfy E hE).smul c

theorem pre_one_eq {j : ℕ} (x : modular_function_space W j) : pre 1 x = lift_one_plus x :=
  funext fun L => by simp only [pre, lift_one_plus, one_smul]

theorem pre_smul_commutes {j : ℕ} (c : ℝ≥0) (x : modular_function_space W j) : pre c (fun E => c • x E) = fun E => c • lift_one_plus x E :=
  funext fun L => by simp only [pre, lift_one_plus, normed_smul_metric_space.smul_sup_2]

theorem successor_step_equals {D : dense_data_structure W} {η l : ℝ} (L : step_finite_decomposition D η l) (i j : ℕ) :
    zmod_truncate L (i + 1) (j + 1) = lift_one_plus (zmod_truncate L i j) := by
  simp only [zmod_truncate]

theorem good_bounds_inductive [NeZero p] [W.IsDense] (h_pre_image_preserves : pre_monotonicity) {D : dense_data_structure W} {η l : ℝ}
    (embed_extended_into_augmented : probabilistic_independence_bounds.sieve_parameter_conditions p η l)
    (L : step_finite_decomposition D η l) : ∀ i j, eqv_and_measurable_structure (zmod_truncate L i j) ∧ Le (zmod_truncate L i j) (kernel_quotient_path_construction W)
  | 0, j => ⟨(L.good j).Z_equiv, (L.good j).G_le_W embed_extended_into_augmented⟩
  | i + 1, 0 => ⟨(L.good 0).Z_equiv, (L.good 0).G_le_W embed_extended_into_augmented⟩
  | i + 1, j + 1 => by
    obtain ⟨hn, hle⟩ := good_bounds_inductive h_pre_image_preserves embed_extended_into_augmented L i j
    have h := h_pre_image_preserves (c := 1) hn (by simpa only [one_smul] using hle)
    simp only [pre_one_eq, one_smul] at h
    rw [successor_step_equals]
    exact ⟨h.1, h.2.1⟩

end inductive_step_multilevel

open inductive_step_multilevel in
theorem lattice_exists (h_split_bounds : split_component_bounds) (h_pre_image_preserves : pre_monotonicity)
    (h_preimage_transfer : pre_preserves) (scaling_projection_equivariance : pre_commute) : inductive_step_multilevel := by
  intro p _ _ W _ n i j l ρ t J η D L hN embed_extended_into_augmented hρ hij hjn
  induction i generalizing j with
  | zero => exact ⟨L.q j, h_split_bounds L hN embed_extended_into_augmented hjn hρ⟩
  | succ i ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨q, hq, hm, hle⟩ := ih (j := j) (by omega) (by omega)
    refine ⟨pre (epsilon_bound_v2 η l) q, h_preimage_transfer hN.valuation_bound_abs_norm_power hN.sum hq, ?_⟩
    have eq := scaling_projection_equivariance (hN.le.2.1.trans (le_mul_of_one_le_left (by positivity) hρ)) hq.Z_equiv.2.2
    have hu := good_bounds_inductive h_pre_image_preserves embed_extended_into_augmented L i (j + 1)
    have h := h_pre_image_preserves hm (leq_linear_bound (hq.Z_equiv.2.2.eqv.smul ρ) l)
    refine ⟨equiv_respects_pointwise_eq eq h.1, le_monotone_pointwise eq ?_⟩
    have := h.2.2 _ (equiv_smul_nonneg hu.1 l) hle
    rwa [pre_smul_commutes] at this

end bounded_height_framework.E.lattice_approximation_construction

end

end

section

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace equivariant_height_invariance

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Q : ℕ} {Δ : Type}

theorem equivariant_local_height_invariance {Z : product_finite_type → Δ} {x : Δ → ZMod Q} {a : W.M.F} (l : ℝ≥0) (morphism_evaluation_at_points : Loc Z) (ha : stabilizer_of_fixed_point Z a)
    {V : product_finite_type → ℤ} (hV : Loc V) {g : equiv_relabeling_as_monodromy_matrix} (hg : loc_rename g Z = Z) :
    g • construct_equivariant_map Z x a l V = construct_equivariant_map Z x a l (loc_rename g V) := by
  have loc : Loc (shift_label (x ∘ Z) V) := (morphism_evaluation_at_points.shifted_pair hV).pair_is_dependent fun ω ω' h => by
    simp only [shifted_pair, shift_label, Function.comp, Prod.mk.injEq] at h ⊢
    rw [h.1, h.2]
  rw [construct_equivariant_map, construct_equivariant_map, barycenter_equivariance_probabilistic_independence_bounds_2, smul_add_2, ha g hg, smul_comm, group_action_on g loc]
  have move : loc_rename g (shift_label (x ∘ Z) V) = shift_label (x ∘ loc_rename g Z) (loc_rename g V) := rfl
  rw [move, hg]

end equivariant_height_invariance

open equivariant_height_invariance in
theorem local_data_implies_modular_function_existence : equivariant_height_invariance := by
  intro p _ _ W _ j Q _ Δ l J m Z x a hs
  obtain ⟨E₀, h₀, i₀⟩ := exists_independent_surjective (ZMod (p ^ j)) hs.loc
  have stabilizer_fixed_point : stabilizer_of_fixed_point E₀ (construct_equivariant_map Z x a l (zmod_to_int_lift E₀)) :=
    (projection_is_fixed_point (zmod_to_int_lift E₀) _).mono fun ω ω' h => by simp only [zmod_to_int_lift, h]
  obtain ⟨eqv, -⟩ := equiv_and_proj_fixed_point h₀ stabilizer_fixed_point
  refine ⟨transport_point_along_coloring E₀ (construct_equivariant_map Z x a l (zmod_to_int_lift E₀)), eqv, fun E hE residue_field_alg_instance => ?_⟩
  obtain ⟨g, hg⟩ := conj' (i₀.1.shifted_pair i₀.2.1) (residue_field_alg_instance.1.shifted_pair residue_field_alg_instance.2.1)
    (independent_family_measure.independent_pair_equivalence i₀ residue_field_alg_instance (independent_family_measure.sigma_finite_independence_unique h₀ hE) fun _ => rfl)
  have next_n_formula : loc_rename g E₀ = E := congrArg (Prod.fst ∘ ·) hg
  have seq_toM : loc_rename g Z = Z := congrArg (Prod.snd ∘ ·) hg
  rw [← next_n_formula, satisfies_eval_eq_smul stabilizer_fixed_point, equivariant_local_height_invariance l hs.loc hs.fix
      (i₀.1.pair_is_dependent fun ω ω' h => by simp only [zmod_to_int_lift, h]) seq_toM]
  rfl

end bounded_height_framework.E.lattice_approximation_construction

end

end
