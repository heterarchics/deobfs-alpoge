import Proofs.lattice_approximation_construction_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

private theorem preservation_of_property_under_shift {x : reduction_structure_residue_map_module_structure W j} (hx : eqv_and_measurable_structure x) : eqv_and_measurable_structure (x.up (j + 1)) :=
  ⟨hx.eqv.comp (lift_map_is_injective (Nat.le_succ j)), fun _ hE => hx.phi_satisfies_property _ (hE.comp (lift_map_is_injective (Nat.le_succ j)))⟩

private theorem map_equals_pre_one (x : reduction_structure_residue_map_module_structure W j) : lift_one_plus x = pre 1 x := funext fun L => by simp [lift_one_plus, pre]

private theorem shift_commutes_with_map_lattice_approximation_construction (x : reduction_structure_residue_map_module_structure W j) : (lift_one_plus x).up (j + 1 + 1) = lift_one_plus (x.up (j + 1)) := funext fun L => by
  have low : zmod_digit_extraction p 0 ∘ subgroup_map p (j + 1) ∘ L = zmod_digit_extraction p 0 ∘ L := funext fun ω => digit_invariant_under_lift (by omega) (by omega) _
  have high : zmod_divide_by_p p j ∘ subgroup_map p (j + 1) ∘ L = subgroup_map p j ∘ zmod_divide_by_p p (j + 1) ∘ L :=
    funext fun ω => (convex_finset_sum_and_digit_independence.truncation_compatibility_convex_finset_sum_and_digit_independence_2 (Nat.le_succ j) _).symm
  simp only [reduction_structure_residue_map_module_structure.up, lift_one_plus, low, high]

theorem main_combination_result (pre_comp_identity : pre_composition_identity_lattice_approximation_construction_2) (h_pre_image_preserves : pre_image_preserves_properties) : approximation_pre_image_transfer := by
  intro p _ _ W _ j l θ R t x q x' hp hsum h
  obtain ⟨⟨iterate_99, proj_onto_config_range_eq, squared_norm_equals_ev_norm_sq⟩, ⟨lx, h_lx_bound, lq⟩, split⟩ := h
  have one : ∀ {k} {y : reduction_structure_residue_map_module_structure W k}, Le y (algebraic_zeros_property W) → Le y fun E => (1 : ℝ≥0) • algebraic_zeros_property W E := fun hy => by simpa using hy
  have j_invariant_formula := h_pre_image_preserves iterate_99 (one lx)
  have h_applied_23 := h_pre_image_preserves proj_onto_config_range_eq (one h_lx_bound)
  have main_estimate_probabilistic_independence_bounds_2 := h_pre_image_preserves squared_norm_equals_ev_norm_sq lq
  have nu := preservation_of_property_under_shift proj_onto_config_range_eq
  refine ⟨⟨map_equals_pre_one x ▸ j_invariant_formula.1, map_equals_pre_one x' ▸ h_applied_23.1, main_estimate_probabilistic_independence_bounds_2.1⟩, ⟨?_, ?_, main_estimate_probabilistic_independence_bounds_2.2.1⟩, ?_⟩
  · rw [map_equals_pre_one]
    simpa using j_invariant_formula.2.1
  · rw [map_equals_pre_one]
    simpa using h_applied_23.2.1
  intro Δ A₁ A₂ Z c hA hi hc
  have all : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ A₁) (zmod_digit_extraction p 0 ∘ A₂)) (computable_pair_computable_function_closure_5_2 (zmod_divide_by_p p (j + 1) ∘ A₁) (zmod_divide_by_p p (j + 1) ∘ A₂))) :=
    (convex_finset_sum_and_digit_independence.bijective_image_preserves_property hA ((digit_carry_pair_bijective (j + 1)).prodMap (digit_carry_pair_bijective (j + 1)))).comp
      (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨hN, hB, hNB⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 all
  have h_indep_17 : Indep (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ A₁) (zmod_digit_extraction p 0 ∘ A₂)) (computable_pair_computable_function_closure_5_2 (zmod_divide_by_p p (j + 1) ∘ A₁) (zmod_divide_by_p p (j + 1) ∘ A₂))) Z :=
    hi.mono (convex_finset_sum_and_digit_independence.relation_composition_right (fun a : ZMod (p ^ (j + 1 + 1)) × ZMod (p ^ (j + 1 + 1)) =>
      ((zmod_digit_extraction p 0 a.1, zmod_digit_extraction p 0 a.2), (zmod_divide_by_p p (j + 1) a.1, zmod_divide_by_p p (j + 1) a.2))) (computable_pair_computable_function_closure_5_2 A₁ A₂)) fun _ _ e => e
  have nonvanishing_period := indep_swap_pair hNB h_indep_17
  have h_omega_bound := sieve_projection_bounds.indep_trans_left h_indep_17 (sieve_projection_bounds.relation_right_projection _ _)
  have h_measurable_shifted_pair_2 : measurable_wrt (zmod_divide_by_p p (j + 1) ∘ A₁) (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 (zmod_divide_by_p p (j + 1) ∘ A₁) (zmod_divide_by_p p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.fst (congrArg Prod.fst e)
  have h_measurable_9 : measurable_wrt (zmod_divide_by_p p (j + 1) ∘ A₂) (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 (zmod_divide_by_p p (j + 1) ∘ A₁) (zmod_divide_by_p p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.snd (congrArg Prod.fst e)
  have h_eqv_measurable_2 : ∀ (y : reduction_structure_residue_map_module_structure W (j + 1)), eqv_and_measurable_structure y → ∀ s : ℤ,
      stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 (zmod_divide_by_p p (j + 1) ∘ A₁) (zmod_divide_by_p p (j + 1) ∘ A₂)) Z) (y (linear_form_shift (zmod_divide_by_p p (j + 1) ∘ A₁) (zmod_divide_by_p p (j + 1) ∘ A₂) s)) :=
    fun y hy s => (hy.eqv.holds_operator_norm_indicator_properties (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hB s)).1).mono (shift_preserves_condition_weighted_triple_approximation h_measurable_shifted_pair_2 h_measurable_9 s)
  have h_mono_2 := (nu.eqv.holds_operator_norm_indicator_properties (indep_pair_iff_probabilistic_independence_bounds_2.1 hB).2.1).mono h_measurable_9
  have fixes_extends_to_complex : ∀ v, stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 (zmod_divide_by_p p (j + 1) ∘ A₁) (zmod_divide_by_p p (j + 1) ∘ A₂)) Z) (c v) :=
    fun v => (hc v).mono (sieve_projection_bounds.relation_right_projection _ _)
  have h_stabilizer_fixed_pt : ∀ v : Fin 3, stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 (zmod_divide_by_p p (j + 1) ∘ A₁) (zmod_divide_by_p p (j + 1) ∘ A₂)) Z)
      ((l • x (linear_form_shift (zmod_divide_by_p p (j + 1) ∘ A₁) (zmod_divide_by_p p (j + 1) ∘ A₂) (degree_triple v)) ⊞₂ l • x'.up (j + 1) (zmod_divide_by_p p (j + 1) ∘ A₂)) ⊞₂ c v) :=
    fun v => cond_set_closed_add (cond_set_closed_add (cond_set_closed_smul (h_eqv_measurable_2 x iterate_99 _) l) (cond_set_closed_smul h_mono_2 l)) (fixes_extends_to_complex v)
  have label : ∀ v : Fin 3, (l • lift_one_plus x (linear_form_shift A₁ A₂ (degree_triple v)) ⊞₂ l • (lift_one_plus x').up (j + 1 + 1) A₂) ⊞₂ c v =
      l • algebraic_zeros_property W (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ A₁) (zmod_digit_extraction p 0 ∘ A₂)) ⊞₂
        ((l • x (linear_form_shift (zmod_divide_by_p p (j + 1) ∘ A₁) (zmod_divide_by_p p (j + 1) ∘ A₂) (degree_triple v)) ⊞₂ l • x'.up (j + 1) (zmod_divide_by_p p (j + 1) ∘ A₂)) ⊞₂ c v) := by
    intro v
    rw [shift_commutes_with_map_lattice_approximation_construction, map_equals_pre_one, map_equals_pre_one, ← smul_sup_2, pre_comp_identity iterate_99 (one lx) nu A₁ A₂ hA, one_smul, smul_sup_2, smul_sup_2]
    exact (isometry_and_assoc_independent nonvanishing_period ((loc_implies_of_map hN.1).smul l) (cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 hN.1) l)
      (cond_set_closed_add (cond_set_closed_smul (h_eqv_measurable_2 x iterate_99 _) l) (cond_set_closed_smul h_mono_2 l)) (fixes_extends_to_complex v)).2.symm
  have triple_map_eq : (weighted_triple_map_definition θ fun v => (l • lift_one_plus x (linear_form_shift A₁ A₂ (degree_triple v)) ⊞₂ l • (lift_one_plus x').up (j + 1 + 1) A₂) ⊞₂ c v) =
      R • algebraic_zeros_property W (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ A₁) (zmod_digit_extraction p 0 ∘ A₂)) ⊞₂ weighted_triple_map_definition θ fun v =>
        (l • x (linear_form_shift (zmod_divide_by_p p (j + 1) ∘ A₁) (zmod_divide_by_p p (j + 1) ∘ A₂) (degree_triple v)) ⊞₂ l • x'.up (j + 1) (zmod_divide_by_p p (j + 1) ∘ A₂)) ⊞₂ c v := by
    have weight : θ ≤ 3 * l := hsum ▸ le_self_add
    have epsilon_index : 3 * l - θ = R := by rw [← hsum, add_tsub_cancel_left]
    simp only [label]
    rw [weighted_triple_map_definition, scalar_extraction_from_sum (nat_injective_into_algebraic_closure hp) hN nonvanishing_period h_stabilizer_fixed_pt l 6, Nat.cast_ofNat,
      flow_shift_decomposition_probabilistic_independence_bounds hN nonvanishing_period (eval_preserves_valuation_condition (nat_injective_into_algebraic_closure hp) h_stabilizer_fixed_pt 6) weight, epsilon_index]
  have h_eq_16 : (pre R q (linear_form_shift A₁ A₂ 6) ⊞₂ R • (lift_one_plus x').up (j + 1 + 1) A₂) ⊞₂ weighted_triple_map_definition θ c =
      R • algebraic_zeros_property W (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ A₁) (zmod_digit_extraction p 0 ∘ A₂)) ⊞₂
        ((q (linear_form_shift (zmod_divide_by_p p (j + 1) ∘ A₁) (zmod_divide_by_p p (j + 1) ∘ A₂) 6) ⊞₂ R • x'.up (j + 1) (zmod_divide_by_p p (j + 1) ∘ A₂)) ⊞₂ weighted_triple_map_definition θ c) := by
    have indexed_family_evaluation : R • lift_one_plus (x'.up (j + 1)) A₂ = pre R (fun E => R • x'.up (j + 1) E) A₂ := by
      simp only [lift_one_plus, pre, smul_sup_2]
    rw [shift_commutes_with_map_lattice_approximation_construction, indexed_family_evaluation, pre_comp_identity squared_norm_equals_ev_norm_sq lq (modular_pair_constructions.equiv_smul_nonneg nu R) A₁ A₂ hA 6]
    exact (isometry_and_assoc_independent nonvanishing_period ((loc_implies_of_map hN.1).smul R) (cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 hN.1) R)
      (cond_set_closed_add (h_eqv_measurable_2 q squared_norm_equals_ev_norm_sq 6) (cond_set_closed_smul h_mono_2 R)) (weighted_triple_preserves_membership hp nonvanishing_period.2.1 fixes_extends_to_complex θ)).2.symm
  rw [triple_map_eq, h_eq_16]
  exact (pow_le_pow_left₀ dist_nonneg (weighted_triple_approximation.boxop_contractive_right _ _ _) 2).trans (split _ _ Z c hB h_omega_bound hc)

end bounded_height_framework_2.E.lattice_approximation_construction
