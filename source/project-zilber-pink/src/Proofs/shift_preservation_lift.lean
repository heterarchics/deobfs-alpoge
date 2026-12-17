import Proofs.lattice_approximation_construction_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

private theorem preservation_of_property_under_shift {x : divisibility_structure W j} (hx : eqv_and_measurable_structure x) : eqv_and_measurable_structure (x.up (j + 1)) :=
  ⟨hx.eqv.comp (reduction_injective_probabilistic_independence_bounds (Nat.le_succ j)), fun _ hE => hx.valid_implies_well_formed _ (hE.comp (reduction_injective_probabilistic_independence_bounds (Nat.le_succ j)))⟩

private theorem map_equals_pre_one (x : divisibility_structure W j) : lift_one_plus x = pre 1 x := funext fun L => by simp [lift_one_plus, pre]

private theorem shift_commutes_with_map_lattice_approximation_construction (x : divisibility_structure W j) : (lift_one_plus x).up (j + 1 + 1) = lift_one_plus (x.up (j + 1)) := funext fun L => by
  have low : distribution_concentration_property p 0 ∘ truncated_composition_in_kernel p (j + 1) ∘ L = distribution_concentration_property p 0 ∘ L := funext fun ω => digit_of_reduction (by omega) (by omega) _
  have high : divide_to_zmod_p_pow_j p j ∘ truncated_composition_in_kernel p (j + 1) ∘ L = truncated_composition_in_kernel p j ∘ divide_to_zmod_p_pow_j p (j + 1) ∘ L :=
    funext fun ω => (convex_finset_sum_and_digit_independence.truncation_compatibility_convex_finset_sum_and_digit_independence_3 (Nat.le_succ j) _).symm
  simp only [divisibility_structure.up, lift_one_plus, low, high]

theorem main_combination_result (pre_comp_identity : pre_composition_identity_lattice_approximation_construction_2) (h_pre_image_preserves : pre_image_preserves_properties) : approximation_pre_image_transfer := by
  intro p _ _ W _ j l θ R t x q x' hp hsum h
  obtain ⟨⟨iterate_99, proj_onto_config_range_eq, evaluation_norm_bound⟩, ⟨lx, h_lx_bound, lq⟩, split⟩ := h
  have one : ∀ {k} {y : divisibility_structure W k}, Le y (gamma_condition W) → Le y fun E => (1 : ℝ≥0) • gamma_condition W E := fun hy => by simpa using hy
  have j_invariant_formula := h_pre_image_preserves iterate_99 (one lx)
  have h_applied_19 := h_pre_image_preserves proj_onto_config_range_eq (one h_lx_bound)
  have scaling_iff_under_over := h_pre_image_preserves evaluation_norm_bound lq
  have nu := preservation_of_property_under_shift proj_onto_config_range_eq
  refine ⟨⟨map_equals_pre_one x ▸ j_invariant_formula.1, map_equals_pre_one x' ▸ h_applied_19.1, scaling_iff_under_over.1⟩, ⟨?_, ?_, scaling_iff_under_over.2.1⟩, ?_⟩
  · rw [map_equals_pre_one]
    simpa using j_invariant_formula.2.1
  · rw [map_equals_pre_one]
    simpa using h_applied_19.2.1
  intro Δ A₁ A₂ Z c hA hi hc
  have all : proper_analytic_action_data (pair_height_add (pair_height_add (distribution_concentration_property p 0 ∘ A₁) (distribution_concentration_property p 0 ∘ A₂)) (pair_height_add (divide_to_zmod_p_pow_j p (j + 1) ∘ A₁) (divide_to_zmod_p_pow_j p (j + 1) ∘ A₂))) :=
    (convex_finset_sum_and_digit_independence.bijective_map_preserves_independent hA ((digit_trunc_bijective (j + 1)).prodMap (digit_trunc_bijective (j + 1)))).comp
      (equiv_is_measurable (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨hN, hB, hNB⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 all
  have h_indep_31 : Indep (pair_height_add (pair_height_add (distribution_concentration_property p 0 ∘ A₁) (distribution_concentration_property p 0 ∘ A₂)) (pair_height_add (divide_to_zmod_p_pow_j p (j + 1) ∘ A₁) (divide_to_zmod_p_pow_j p (j + 1) ∘ A₂))) Z :=
    hi.mono (convex_finset_sum_and_digit_independence.measurable_function_is_renaming (fun a : ZMod (p ^ (j + 1 + 1)) × ZMod (p ^ (j + 1 + 1)) =>
      ((distribution_concentration_property p 0 a.1, distribution_concentration_property p 0 a.2), (divide_to_zmod_p_pow_j p (j + 1) a.1, divide_to_zmod_p_pow_j p (j + 1) a.2))) (pair_height_add A₁ A₂)) fun _ _ e => e
  have nonvanishing_period := indep_of_finite_family hNB h_indep_31
  have h_omega_bound := sieve_projection_bounds.indep_of_measurable_right h_indep_31 (sieve_projection_bounds.Z_satisfies_property_with_shift _ _)
  have h_measurable_shifted_pair : measurable_wrt (divide_to_zmod_p_pow_j p (j + 1) ∘ A₁) (pair_height_add (pair_height_add (divide_to_zmod_p_pow_j p (j + 1) ∘ A₁) (divide_to_zmod_p_pow_j p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.fst (congrArg Prod.fst e)
  have h_measurable_24 : measurable_wrt (divide_to_zmod_p_pow_j p (j + 1) ∘ A₂) (pair_height_add (pair_height_add (divide_to_zmod_p_pow_j p (j + 1) ∘ A₁) (divide_to_zmod_p_pow_j p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.snd (congrArg Prod.fst e)
  have h_eqv_measurable_2 : ∀ (y : divisibility_structure W (j + 1)), eqv_and_measurable_structure y → ∀ s : ℤ,
      stabilizer_of_coloring (pair_height_add (pair_height_add (divide_to_zmod_p_pow_j p (j + 1) ∘ A₁) (divide_to_zmod_p_pow_j p (j + 1) ∘ A₂)) Z) (y (height_inv_real_le_two (divide_to_zmod_p_pow_j p (j + 1) ∘ A₁) (divide_to_zmod_p_pow_j p (j + 1) ∘ A₂) s)) :=
    fun y hy s => (hy.eqv.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hB s)).1).mono (scaled_difference_preserves_property h_measurable_shifted_pair h_measurable_24 s)
  have h_mono_2 := (nu.eqv.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 hB).2.1).mono h_measurable_24
  have fixes_extends_to_complex : ∀ v, stabilizer_of_coloring (pair_height_add (pair_height_add (divide_to_zmod_p_pow_j p (j + 1) ∘ A₁) (divide_to_zmod_p_pow_j p (j + 1) ∘ A₂)) Z) (c v) :=
    fun v => (hc v).mono (sieve_projection_bounds.Z_satisfies_property_with_shift _ _)
  have h_stabilizer_fixed_pt : ∀ v : Fin 3, stabilizer_of_coloring (pair_height_add (pair_height_add (divide_to_zmod_p_pow_j p (j + 1) ∘ A₁) (divide_to_zmod_p_pow_j p (j + 1) ∘ A₂)) Z)
      ((l • x (height_inv_real_le_two (divide_to_zmod_p_pow_j p (j + 1) ∘ A₁) (divide_to_zmod_p_pow_j p (j + 1) ∘ A₂) (degree_triple v)) ⊞₂ l • x'.up (j + 1) (divide_to_zmod_p_pow_j p (j + 1) ∘ A₂)) ⊞₂ c v) :=
    fun v => predicate_closed_under_addition_sieve_projection_bounds (predicate_closed_under_addition_sieve_projection_bounds (measurable_smul_closed (h_eqv_measurable_2 x iterate_99 _) l) (measurable_smul_closed h_mono_2 l)) (fixes_extends_to_complex v)
  have label : ∀ v : Fin 3, (l • lift_one_plus x (height_inv_real_le_two A₁ A₂ (degree_triple v)) ⊞₂ l • (lift_one_plus x').up (j + 1 + 1) A₂) ⊞₂ c v =
      l • gamma_condition W (pair_height_add (distribution_concentration_property p 0 ∘ A₁) (distribution_concentration_property p 0 ∘ A₂)) ⊞₂
        ((l • x (height_inv_real_le_two (divide_to_zmod_p_pow_j p (j + 1) ∘ A₁) (divide_to_zmod_p_pow_j p (j + 1) ∘ A₂) (degree_triple v)) ⊞₂ l • x'.up (j + 1) (divide_to_zmod_p_pow_j p (j + 1) ∘ A₂)) ⊞₂ c v) := by
    intro v
    rw [shift_commutes_with_map_lattice_approximation_construction, map_equals_pre_one, map_equals_pre_one, ← box_equivariant, pre_comp_identity iterate_99 (one lx) nu A₁ A₂ hA, one_smul, box_equivariant, box_equivariant]
    exact (dist_add_indep_eq nonvanishing_period ((loc_implies_of_construction hN.1).smul l) (measurable_smul_closed (W_Z_satisfies_predicate hN.1) l)
      (predicate_closed_under_addition_sieve_projection_bounds (measurable_smul_closed (h_eqv_measurable_2 x iterate_99 _) l) (measurable_smul_closed h_mono_2 l)) (fixes_extends_to_complex v)).2.symm
  have triple_map_eq : (weighted_triple_map_definition θ fun v => (l • lift_one_plus x (height_inv_real_le_two A₁ A₂ (degree_triple v)) ⊞₂ l • (lift_one_plus x').up (j + 1 + 1) A₂) ⊞₂ c v) =
      R • gamma_condition W (pair_height_add (distribution_concentration_property p 0 ∘ A₁) (distribution_concentration_property p 0 ∘ A₂)) ⊞₂ weighted_triple_map_definition θ fun v =>
        (l • x (height_inv_real_le_two (divide_to_zmod_p_pow_j p (j + 1) ∘ A₁) (divide_to_zmod_p_pow_j p (j + 1) ∘ A₂) (degree_triple v)) ⊞₂ l • x'.up (j + 1) (divide_to_zmod_p_pow_j p (j + 1) ∘ A₂)) ⊞₂ c v := by
    have weight : θ ≤ 3 * l := hsum ▸ le_self_add
    have def_complement_element : 3 * l - θ = R := by rw [← hsum, add_tsub_cancel_left]
    simp only [label]
    rw [weighted_triple_map_definition, weighted_sum_scalar_independent_direction (coefficients_injective_mod_p hp) hN nonvanishing_period h_stabilizer_fixed_pt l 6, Nat.cast_ofNat,
      flow_shift_identity hN nonvanishing_period (weighted_sum_preserves_independence (coefficients_injective_mod_p hp) h_stabilizer_fixed_pt 6) weight, def_complement_element]
  have h_eq_13 : (pre R q (height_inv_real_le_two A₁ A₂ 6) ⊞₂ R • (lift_one_plus x').up (j + 1 + 1) A₂) ⊞₂ weighted_triple_map_definition θ c =
      R • gamma_condition W (pair_height_add (distribution_concentration_property p 0 ∘ A₁) (distribution_concentration_property p 0 ∘ A₂)) ⊞₂
        ((q (height_inv_real_le_two (divide_to_zmod_p_pow_j p (j + 1) ∘ A₁) (divide_to_zmod_p_pow_j p (j + 1) ∘ A₂) 6) ⊞₂ R • x'.up (j + 1) (divide_to_zmod_p_pow_j p (j + 1) ∘ A₂)) ⊞₂ weighted_triple_map_definition θ c) := by
    have indexed_family_evaluation : R • lift_one_plus (x'.up (j + 1)) A₂ = pre R (fun E => R • x'.up (j + 1) E) A₂ := by
      simp only [lift_one_plus, pre, box_equivariant]
    rw [shift_commutes_with_map_lattice_approximation_construction, indexed_family_evaluation, pre_comp_identity evaluation_norm_bound lq (modular_pair_constructions.scalar_mult_preserves_equidistribution nu R) A₁ A₂ hA 6]
    exact (dist_add_indep_eq nonvanishing_period ((loc_implies_of_construction hN.1).smul R) (measurable_smul_closed (W_Z_satisfies_predicate hN.1) R)
      (predicate_closed_under_addition_sieve_projection_bounds (h_eqv_measurable_2 q evaluation_norm_bound 6) (measurable_smul_closed h_mono_2 R)) (scaled_family_satisfies_condition hp nonvanishing_period.2.1 fixes_extends_to_complex θ)).2.symm
  rw [triple_map_eq, h_eq_13]
  exact (pow_le_pow_left₀ dist_nonneg (weighted_triple_approximation.add_left_lipschitz _ _ _) 2).trans (split _ _ Z c hB h_omega_bound hc)

end bounded_height_framework.E.lattice_approximation_construction
