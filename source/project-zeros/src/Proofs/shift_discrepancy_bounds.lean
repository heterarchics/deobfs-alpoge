module

public import Proofs.cone_construction_properties
public import Proofs.cone_cross_entropy_bound
public import Proofs.finset_sum_pair_ops
public import Proofs.conditional_expectation
public import Proofs.coordinate_projection_lattice
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.independent_rename_partition
public import Proofs.uniform_random_var_equiv

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.jacobian_chart_compatibility_lifting

open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}

theorem shift_invariant_discrepancy_bound {u : (product_finite_type → ZMod (p ^ n)) → W.M.F} (hu : Eqv u)
    (h_sieve_weight_2 : ∀ E, uniform_random_variable E → (u E).step_mean = 0) (hN : ∀ E, uniform_random_variable E → is_nonpositive_on_special_set (u E))
    (hfix : ∀ E, uniform_random_variable E → stabilizer_of_coloring E (u E)) {η : ℕ → ℝ → ℝ≥0} (hη : decreasing_truncated_sequence_prop n η) {ρ : ℝ≥0}
    (h_aeval_zero : ∀ m μ, η m μ ≤ ρ) {δ : ℝ}
    (hshift : ∀ E D' : product_finite_type → ZMod (p ^ n), uniform_random_variable (shifted_pair E D') →
      dist (u E ⊞₂ mollifier_function_construction S n η D') (u (fun o => E o - D' o) ⊞₂ mollifier_function_construction S n η D') ≤ δ)
    {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) {Γ : Type} {V : product_finite_type → Γ} (hV : Loc V) :
    inner_product_form (u E) (kernel_quotient_path_construction W V) ≤ inner_product_form (mollifier_function_construction S n η E) (kernel_quotient_path_construction W V) + δ * norm_from_origin (kernel_quotient_path_construction W V) := by
  clear hu h_sieve_weight_2
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have h_proper_analytic_38 : DependsOn (shifted_pair E V) ((I₁ ∪ I₂ : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
    independent_family_measure.span_depends_on hI₁ hI₂
  obtain ⟨C, J, nonneg_product, hC, h_nonneg_prod_3⟩ := exists_power_r_divisors (ZMod (p ^ n)) (I₁ ∪ I₂)
  have h_depends_on_9 : DependsOn C (J : Set pair_index_type_entropy_decomposition_determinant) := independent_family_measure.is_implies_depends_on_independent_family_measure_3 h_nonneg_prod_3
  have h_indep_shifted_10 : Indep C (shifted_pair E V) := indep_of_disjoint_index_sets h_depends_on_9 h_proper_analytic_38 nonneg_product.symm
  have hCE : Indep C E :=
    h_indep_shifted_10.mono (independent_family_measure.indep_self C) (independent_family_measure.indep_left E V)
  have h_exists_17 : Indep C V :=
    h_indep_shifted_10.mono (independent_family_measure.indep_self C) (independent_family_measure.indep_right E V)
  have h_proper_analytic_18 : uniform_random_variable (shifted_pair C E) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hC, hE, hCE⟩
  obtain ⟨A, ha_def_2⟩ : ∃ A : product_finite_type → ZMod (p ^ n), A = fun ω => E ω - C ω := ⟨_, rfl⟩
  have h_le_sup_left : uniform_random_variable (shifted_pair A E) := by
    have h := uniform_random_variable.rel_update h_proper_analytic_18 (fun e => Equiv.subLeft e)
    rw [ha_def_2]
    simpa only [Equiv.subLeft_apply] using h
  have subalgebra_le_e : uniform_random_variable (shifted_pair E A) := h_le_sup_left.swap
  have hAC : uniform_random_variable (shifted_pair A C) := by
    have h := uniform_random_variable.add_shift h_proper_analytic_18.swap (fun c => -c)
    rw [ha_def_2]
    simpa only [sub_eq_add_neg] using h
  have hA : uniform_random_variable A := hAC.fst_2
  have h_indep_8 : Indep A C := hAC.indep_2
  have h_indep_e_c : Indep E C := hCE.symm
  have h_diff_eq_c : (fun ω => E ω - A ω) = C := by
    funext ω
    rw [ha_def_2]
    exact sub_sub_cancel (E ω) (C ω)
  have fun_eq_e : (fun ω => A ω + id (C ω)) = E := by
    funext ω
    rw [ha_def_2]
    exact sub_add_cancel (E ω) (C ω)
  have structure_equiv := cone_construction_is_cone S hη
  have mollifier_nonpos : is_nonpositive_on_special_set (mollifier_function_construction S n η A) := structure_equiv.apply_satisfies A hA
  have h_stabilizer_fixed_pt : stabilizer_of_coloring A (mollifier_function_construction S n η A) := structure_equiv.eqv.span_implies hA
  have h_mollifier_nonpos : is_nonpositive_on_special_set (mollifier_function_construction S n η E) := structure_equiv.apply_satisfies E hE
  have stabilizer_holds_2 : stabilizer_of_coloring E (mollifier_function_construction S n η E) := structure_equiv.eqv.span_implies hE
  have h_height_bound_17 : stabilizer_of_coloring V (kernel_quotient_path_construction W V) := W_Z_satisfies_predicate ⟨I₂, hI₂⟩
  have h_n_ne_zero_2 : is_nonpositive_on_special_set (u C) := hN C hC
  have hfC : stabilizer_of_coloring C (u C) := hfix C hC
  have h_total_deg_zero : stabilizer_of_coloring C (ρ • kernel_quotient_path_construction W C) := sieve_projection_bounds.scalar_mul_preserves_vanishing (W_Z_satisfies_predicate hC.1) ρ
  have h1 : inner_product_form (u E) (kernel_quotient_path_construction W V) ≤ inner_product_form (u E ⊞₂ mollifier_function_construction S n η A) (kernel_quotient_path_construction W V) := by
    have hb := normed_smul_metric_space.additive_pairing (kernel_quotient_path_construction W V) (u E) (mollifier_function_construction S n η A)
    have hp := S_P_pos S hη hA (u := kernel_quotient_path_construction W V) (h_height_bound_17.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer ⟨I₂, hI₂⟩)
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction W V) (u E), normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction W V) (mollifier_function_construction S n η A),
      normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction W V)] at hb
    linarith
  have h2 : inner_product_form (u E ⊞₂ mollifier_function_construction S n η A) (kernel_quotient_path_construction W V) ≤
      inner_product_form (u C ⊞₂ mollifier_function_construction S n η A) (kernel_quotient_path_construction W V) + δ * norm_from_origin (kernel_quotient_path_construction W V) := by
    have hd := hshift E A subalgebra_le_e
    rw [h_diff_eq_c] at hd
    have hl := normed_smul_metric_space.inner_lipschitz_in_second_arg (kernel_quotient_path_construction W V) (u E ⊞₂ mollifier_function_construction S n η A) (u C ⊞₂ mollifier_function_construction S n η A)
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction W V), normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction W V)] at hl
    have hm := mul_le_mul_of_nonneg_left hd (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction W V))
    linarith
  have h0 : inner_product_form (ρ • kernel_quotient_path_construction W C) (kernel_quotient_path_construction W V) = 0 :=
    inner_indep_families_zero h_exists_17 (is_nonpositive_on_special_set.smul (loc_implies_of_construction hC.1) ρ) h_total_deg_zero h_height_bound_17
  have h3 : inner_product_form (u C ⊞₂ mollifier_function_construction S n η A) (kernel_quotient_path_construction W V) ≤
      inner_product_form ((u C ⊞₂ mollifier_function_construction S n η A) ⊞₂ ρ • kernel_quotient_path_construction W C) (kernel_quotient_path_construction W V) := by
    have hb := normed_smul_metric_space.additive_pairing (kernel_quotient_path_construction W V) (u C ⊞₂ mollifier_function_construction S n η A) (ρ • kernel_quotient_path_construction W C)
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction W V) (u C ⊞₂ mollifier_function_construction S n η A), normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction W V) (ρ • kernel_quotient_path_construction W C),
      normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction W V)] at hb
    linarith
  have e1 : (u C ⊞₂ mollifier_function_construction S n η A) ⊞₂ ρ • kernel_quotient_path_construction W C = u C ⊞₂ (mollifier_function_construction S n η A ⊞₂ ρ • kernel_quotient_path_construction W C) := by
    rw [normed_smul_metric_space.op_commutativity (u C) (mollifier_function_construction S n η A), ← (dist_add_indep_eq h_indep_8 mollifier_nonpos h_stabilizer_fixed_pt hfC h_total_deg_zero).2]
    exact sieve_projection_bounds.indep_mixture_commutativity h_indep_8 mollifier_nonpos h_stabilizer_fixed_pt hfC h_total_deg_zero
  have e2 : mollifier_function_construction S n η A ⊞₂ ρ • kernel_quotient_path_construction W C = mollifier_function_construction S n η E ⊞₂ ρ • kernel_quotient_path_construction W C := by
    have h := cone_independent_shift_invariance S id hη (fun μ _ => h_aeval_zero 0 μ) hA h_indep_8
    rw [fun_eq_e] at h
    exact h.symm
  have eval_rename_sum_inr_eq_aeval_map : u C ⊞₂ (mollifier_function_construction S n η E ⊞₂ ρ • kernel_quotient_path_construction W C) = mollifier_function_construction S n η E ⊞₂ (u C ⊞₂ ρ • kernel_quotient_path_construction W C) :=
    (sieve_projection_bounds.indep_mixture_commutativity h_indep_e_c h_mollifier_nonpos stabilizer_holds_2 hfC h_total_deg_zero).symm
  have h_obtain_5 : kernel_quotient_path_construction W C = kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds J) :=
    (partition_block.Is.top h_nonneg_prod_3).symm.trans
      (partition_block.Is.top ((independent_family_measure.is_iff_ker_eq_independent_family_measure_3).2 (ker_indicator_eq_partition J)))
  have hX : is_nonpositive_on_special_set (u C ⊞₂ ρ • kernel_quotient_path_construction W C) := by
    have hk := renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.transitive_via (W := W) (hfC.indep_implies_determined h_depends_on_9)
    have h_renaming_stab_bounds : exists_renaming_stabilizer_probabilistic_independence_bounds_3 (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds J)) :=
      ⟨J, (W_Z_satisfies_predicate (independent_family_measure.reindex_is_local J)).indep_implies_determined (independent_family_measure.depends_on_projection J)⟩
    have h := (normed_add_smul_orthogonal_both (pairing_holds J) ⟨loc_implies_of_construction (independent_family_measure.reindex_is_local J), h_renaming_stab_bounds⟩
      ⟨coordinate_projection_support.indexed_family_is_closed J, ⟨J, coordinate_projection_support.indexed_family_in_target_set J⟩⟩ h_n_ne_zero_2 hk ρ).1
    rw [h_obtain_5]
    exact h
  have stabilizer_sum_mem : stabilizer_of_coloring C (u C ⊞₂ ρ • kernel_quotient_path_construction W C) := sieve_projection_bounds.indep_add_mem hfC h_total_deg_zero
  have h5 : inner_product_form (mollifier_function_construction S n η E ⊞₂ (u C ⊞₂ ρ • kernel_quotient_path_construction W C)) (kernel_quotient_path_construction W V) = inner_product_form (mollifier_function_construction S n η E) (kernel_quotient_path_construction W V) := by
    rw [normed_smul_metric_space.op_commutativity]
    exact modular_pair_constructions.indep_add_left_cancels h_indep_shifted_10 hX stabilizer_sum_mem (stabilizer_holds_2.mono (independent_family_measure.indep_left E V))
      (h_height_bound_17.mono (independent_family_measure.indep_right E V))
  rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, h5] at h3
  linarith

theorem discrepancy_monotone_in_noise {ξ η : ℕ → ℝ → ℝ≥0} (hξ : decreasing_truncated_sequence_prop n ξ) (hη : decreasing_truncated_sequence_prop n η)
    (hle : ∀ m μ, ξ m μ ≤ η m μ) {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) {Γ : Type} {V : product_finite_type → Γ}
    (hV : Loc V) :
    inner_product_form (mollifier_function_construction S n ξ E) (kernel_quotient_path_construction W V) ≤ inner_product_form (mollifier_function_construction S n η E) (kernel_quotient_path_construction W V) := by
  obtain ⟨B, hB⟩ := hη.2.1
  have hL := cone_monotonicity_cone_evaluation_decomposition S hξ hη (fun i μ _ => hle i μ)
  have h_boundedness := cone_construction_is_cone S hξ
  have h := shift_invariant_discrepancy_bound S h_boundedness.eqv (fun E' h_k_exists_2 => (h_boundedness.apply_satisfies E' h_k_exists_2).step_mean) h_boundedness.apply_satisfies
    (fun E' h_k_exists_2 => h_boundedness.eqv.span_implies h_k_exists_2) hη hB (δ := 0) ?_ hE hV
  · simpa using h
  · intro E' D' h_one_le_pow_7
    have h_lift_preserves_pair : uniform_random_variable (shifted_pair (fun o => E' o - D' o) D') := by
      have h' := uniform_random_variable.add_shift h_one_le_pow_7 (fun d => -d)
      simpa only [sub_eq_add_neg] using h'
    have h' := hL _ _ h_lift_preserves_pair
    simp only [sub_add_cancel] at h'
    rw [h', dist_self]

end spectral_character_approximation.jacobian_chart_compatibility_lifting
