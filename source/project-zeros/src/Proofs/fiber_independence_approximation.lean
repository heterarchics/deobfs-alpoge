module

public import Proofs.cone_decomposition_validity
public import Proofs.cone_construction_properties
public import Proofs.probabilistic_independence_bounds_5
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

namespace spectral_character_approximation.main_sieve_estimate.main_approximation_existence

open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

omit [W.IsDense] in
private theorem fiber_preserves_independence {F : product_finite_type → σ → ZMod (p ^ n)} (hF : uniform_random_variable F) (α : σ) :
    uniform_random_variable fun ω => F ω α :=
  ((indep_pi_iff (E := fun α ω => F ω α)).1 hF).1 α

theorem approximation_error_bound_main_approximation_existence {s : ℕ → ℝ → ℝ≥0} (hs : decreasing_truncated_sequence_prop n s) {u u₀ : (product_finite_type → σ → ZMod (p ^ n)) → W.M.F}
    {δ δ₀ : ℝ} (hu : Eqv u) (hfix : ∀ E, uniform_random_variable E → stabilizer_of_coloring E (u E))
    (hle : approx_pair_shift_probabilistic_independence_bounds_2 δ u fun E => cone_module_from_family S n (fun _ => s) E)
    (h_u0_le_u : Eqv u₀) (hc₀ : ∀ E, uniform_random_variable E → proj_onto_set (u₀ E) = 0) (hN₀ : ∀ E, uniform_random_variable E → is_nonpositive_on_special_set (u₀ E))
    (hf₀ : ∀ E, uniform_random_variable E → stabilizer_of_coloring E (u₀ E)) (hd₀ : ∀ E, uniform_random_variable E → dist (u E) (u₀ E) ≤ δ₀)
    {E : product_finite_type → σ → ZMod (p ^ n)} (hE : uniform_random_variable E) {Γ : Type} {V : product_finite_type → Γ} (hV : Loc V) :
    inner_product_form (u E) (kernel_quotient_path_construction W V) ≤ inner_product_form (cone_module_from_family S n (fun _ => s) E) (kernel_quotient_path_construction W V) + (δ + 3 * δ₀) * norm_from_origin (kernel_quotient_path_construction W V) := by
  clear hu hfix h_u0_le_u hc₀
  obtain ⟨ρ, hρ⟩ := hs.2.1
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have h_depends_on : DependsOn (shifted_pair E V) ((I₁ ∪ I₂ : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
    independent_family_measure.span_depends_on hI₁ hI₂
  obtain ⟨C, J, nonneg_product, hC, h_nonneg_prod_3⟩ := exists_power_r_divisors (σ → ZMod (p ^ n)) (I₁ ∪ I₂)
  have h_depends_on_9 : DependsOn C (J : Set pair_index_type_entropy_decomposition_determinant) := independent_family_measure.is_implies_depends_on_independent_family_measure_3 h_nonneg_prod_3
  have h_indep_shifted_10 : Indep C (shifted_pair E V) := indep_of_disjoint_index_sets h_depends_on_9 h_depends_on nonneg_product.symm
  have hCE : Indep C E :=
    h_indep_shifted_10.mono (independent_family_measure.indep_self C) (independent_family_measure.indep_left E V)
  have h_exists_17 : Indep C V :=
    h_indep_shifted_10.mono (independent_family_measure.indep_self C) (independent_family_measure.indep_right E V)
  have h_proper_analytic_18 : uniform_random_variable (shifted_pair C E) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hC, hE, hCE⟩
  obtain ⟨A, ha_def_2⟩ : ∃ A : product_finite_type → σ → ZMod (p ^ n), A = fun ω => E ω - C ω := ⟨_, rfl⟩
  have hAC : uniform_random_variable (shifted_pair A C) := by
    have h := uniform_random_variable.add_shift h_proper_analytic_18.swap (fun c => -c)
    rw [ha_def_2]
    simpa only [sub_eq_add_neg] using h
  have hCA : uniform_random_variable (shifted_pair C A) := hAC.swap
  have hA : uniform_random_variable A := hAC.fst_2
  have h_indep_8 : Indep A C := hAC.indep_2
  have h_indep_e_c : Indep E C := hCE.symm
  have fun_eq_e : (fun ω => A ω + C ω) = E := by
    funext ω
    rw [ha_def_2]
    exact sub_add_cancel (E ω) (C ω)
  have h_sum_eq_e : (fun ω => C ω + A ω) = E := by
    funext ω
    rw [ha_def_2]
    exact add_sub_cancel (C ω) (E ω)
  have hB : ∀ _ : σ, decreasing_truncated_sequence_prop n s := fun _ => hs
  have hNB := transform_preserves_validity S hB
  have h_nonpositive_on_special : is_nonpositive_on_special_set (cone_module_from_family S n (fun _ => s) A) := hNB.apply_satisfies A hA
  have h_stabilizer_9 : stabilizer_of_coloring A (cone_module_from_family S n (fun _ => s) A) := transform_output_property S hB hA
  have cone_nonpositive : is_nonpositive_on_special_set (cone_module_from_family S n (fun _ => s) E) := hNB.apply_satisfies E hE
  have h_stabilizer_fixed_pt_17 : stabilizer_of_coloring E (cone_module_from_family S n (fun _ => s) E) := transform_output_property S hB hE
  have h_height_bound_17 : stabilizer_of_coloring V (kernel_quotient_path_construction W V) := W_Z_satisfies_predicate ⟨I₂, hI₂⟩
  have h_n_ne_zero_2 : is_nonpositive_on_special_set (u₀ C) := hN₀ C hC
  have hfC : stabilizer_of_coloring C (u₀ C) := hf₀ C hC
  have h_total_deg_zero : stabilizer_of_coloring C (ρ • kernel_quotient_path_construction W C) := sieve_projection_bounds.scalar_mul_preserves_vanishing (W_Z_satisfies_predicate hC.1) ρ
  have hδ₀ : 0 ≤ δ₀ := dist_nonneg.trans (hd₀ C hC)
  have h_support_subset_5 : 0 ≤ norm_from_origin (kernel_quotient_path_construction W V) := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction W V)
  have hpos : 0 ≤ inner_product_form (cone_module_from_family S n (fun _ => s) A) (kernel_quotient_path_construction W V) := by
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure]
    show 0 ≤ inner_product_form (kernel_quotient_path_construction W V) (span_of_finset_pairwise Finset.univ fun α => mollifier_function_construction S n s fun ω => A ω α)
    refine le_trans (Finset.sum_nonneg fun α _ => ?_) (pairing_finset_sum (kernel_quotient_path_construction W V) Finset.univ _)
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure]
    exact S_P_pos S hs (fiber_preserves_independence hA α) (h_height_bound_17.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer ⟨I₂, hI₂⟩)
  have h1 : inner_product_form (u E) (kernel_quotient_path_construction W V) ≤ inner_product_form (u E ⊞₂ cone_module_from_family S n (fun _ => s) A) (kernel_quotient_path_construction W V) := by
    have hb := normed_smul_metric_space.additive_pairing (kernel_quotient_path_construction W V) (u E) (cone_module_from_family S n (fun _ => s) A)
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction W V) (u E), normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction W V) (cone_module_from_family S n (fun _ => s) A),
      normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction W V)] at hb
    linarith
  have h2 : inner_product_form (u E ⊞₂ cone_module_from_family S n (fun _ => s) A) (kernel_quotient_path_construction W V) ≤
      inner_product_form (u C ⊞₂ cone_module_from_family S n (fun _ => s) A) (kernel_quotient_path_construction W V) + δ * norm_from_origin (kernel_quotient_path_construction W V) := by
    have hd : dist (u E ⊞₂ cone_module_from_family S n (fun _ => s) A) (u C ⊞₂ cone_module_from_family S n (fun _ => s) A) ≤ δ := by
      have h := hle C A hCA
      rw [h_sum_eq_e] at h
      exact h
    have hl := normed_smul_metric_space.inner_lipschitz_in_second_arg (kernel_quotient_path_construction W V) (u E ⊞₂ cone_module_from_family S n (fun _ => s) A)
      (u C ⊞₂ cone_module_from_family S n (fun _ => s) A)
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction W V), normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction W V)] at hl
    have hm := mul_le_mul_of_nonneg_left hd h_support_subset_5
    linarith
  have h2' : inner_product_form (u C ⊞₂ cone_module_from_family S n (fun _ => s) A) (kernel_quotient_path_construction W V) ≤
      inner_product_form (u₀ C ⊞₂ cone_module_from_family S n (fun _ => s) A) (kernel_quotient_path_construction W V) + δ₀ * norm_from_origin (kernel_quotient_path_construction W V) := by
    have hd : dist (u C ⊞₂ cone_module_from_family S n (fun _ => s) A) (u₀ C ⊞₂ cone_module_from_family S n (fun _ => s) A) ≤ δ₀ := by
      have h := normed_smul_metric_space.op_lipschitz (u C) (cone_module_from_family S n (fun _ => s) A) (u₀ C) (cone_module_from_family S n (fun _ => s) A)
      rw [dist_self, add_zero] at h
      exact h.trans (hd₀ C hC)
    have hl := normed_smul_metric_space.inner_lipschitz_in_second_arg (kernel_quotient_path_construction W V) (u C ⊞₂ cone_module_from_family S n (fun _ => s) A)
      (u₀ C ⊞₂ cone_module_from_family S n (fun _ => s) A)
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction W V), normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction W V)] at hl
    have hm := mul_le_mul_of_nonneg_left hd h_support_subset_5
    linarith
  have h0 : inner_product_form (ρ • kernel_quotient_path_construction W C) (kernel_quotient_path_construction W V) = 0 :=
    inner_indep_families_zero h_exists_17 (is_nonpositive_on_special_set.smul (loc_implies_of_construction hC.1) ρ) h_total_deg_zero h_height_bound_17
  have h3 : inner_product_form (u₀ C ⊞₂ cone_module_from_family S n (fun _ => s) A) (kernel_quotient_path_construction W V) ≤
      inner_product_form ((u₀ C ⊞₂ cone_module_from_family S n (fun _ => s) A) ⊞₂ ρ • kernel_quotient_path_construction W C) (kernel_quotient_path_construction W V) := by
    have hb := normed_smul_metric_space.additive_pairing (kernel_quotient_path_construction W V) (u₀ C ⊞₂ cone_module_from_family S n (fun _ => s) A) (ρ • kernel_quotient_path_construction W C)
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction W V) (u₀ C ⊞₂ cone_module_from_family S n (fun _ => s) A), normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction W V) (ρ • kernel_quotient_path_construction W C),
      normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction W V)] at hb
    linarith
  have e1 : (u₀ C ⊞₂ cone_module_from_family S n (fun _ => s) A) ⊞₂ ρ • kernel_quotient_path_construction W C =
      u₀ C ⊞₂ (cone_module_from_family S n (fun _ => s) A ⊞₂ ρ • kernel_quotient_path_construction W C) := by
    rw [normed_smul_metric_space.op_commutativity (u₀ C) (cone_module_from_family S n (fun _ => s) A), ← (dist_add_indep_eq h_indep_8 h_nonpositive_on_special h_stabilizer_9 hfC h_total_deg_zero).2]
    exact sieve_projection_bounds.indep_mixture_commutativity h_indep_8 h_nonpositive_on_special h_stabilizer_9 hfC h_total_deg_zero
  have e2 : cone_module_from_family S n (fun _ => s) A ⊞₂ ρ • kernel_quotient_path_construction W C = cone_module_from_family S n (fun _ => s) E ⊞₂ ρ • kernel_quotient_path_construction W C := by
    have h := cone_bounded_by_scalar_cone_evaluation_decomposition_2 S hB (fun _ μ _ => hρ 0 μ) A C hAC
    rw [fun_eq_e] at h
    exact h.symm
  have eval_rename_sum_inr_eq_aeval_map : u₀ C ⊞₂ (cone_module_from_family S n (fun _ => s) E ⊞₂ ρ • kernel_quotient_path_construction W C) =
      cone_module_from_family S n (fun _ => s) E ⊞₂ (u₀ C ⊞₂ ρ • kernel_quotient_path_construction W C) :=
    (sieve_projection_bounds.indep_mixture_commutativity h_indep_e_c cone_nonpositive h_stabilizer_fixed_pt_17 hfC h_total_deg_zero).symm
  have h_obtain_5 : kernel_quotient_path_construction W C = kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds J) :=
    (partition_block.Is.top h_nonneg_prod_3).symm.trans
      (partition_block.Is.top ((independent_family_measure.is_iff_ker_eq_independent_family_measure_3).2 (ker_indicator_eq_partition J)))
  have hX : is_nonpositive_on_special_set (u₀ C ⊞₂ ρ • kernel_quotient_path_construction W C) := by
    have hk := renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.transitive_via (W := W) (hfC.indep_implies_determined h_depends_on_9)
    have h_renaming_stab_bounds : exists_renaming_stabilizer_probabilistic_independence_bounds_3 (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds J)) :=
      ⟨J, (W_Z_satisfies_predicate (independent_family_measure.reindex_is_local J)).indep_implies_determined (independent_family_measure.depends_on_projection J)⟩
    have h := (normed_add_smul_orthogonal_both (pairing_holds J) ⟨loc_implies_of_construction (independent_family_measure.reindex_is_local J), h_renaming_stab_bounds⟩
      ⟨coordinate_projection_support.indexed_family_is_closed J, ⟨J, coordinate_projection_support.indexed_family_in_target_set J⟩⟩ h_n_ne_zero_2 hk ρ).1
    rw [h_obtain_5]
    exact h
  have stabilizer_sum_mem : stabilizer_of_coloring C (u₀ C ⊞₂ ρ • kernel_quotient_path_construction W C) := sieve_projection_bounds.indep_add_mem hfC h_total_deg_zero
  have h5 : inner_product_form (cone_module_from_family S n (fun _ => s) E ⊞₂ (u₀ C ⊞₂ ρ • kernel_quotient_path_construction W C)) (kernel_quotient_path_construction W V) =
      inner_product_form (cone_module_from_family S n (fun _ => s) E) (kernel_quotient_path_construction W V) := by
    rw [normed_smul_metric_space.op_commutativity]
    exact modular_pair_constructions.indep_add_left_cancels h_indep_shifted_10 hX stabilizer_sum_mem (h_stabilizer_fixed_pt_17.mono (independent_family_measure.indep_left E V))
      (h_height_bound_17.mono (independent_family_measure.indep_right E V))
  rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, h5] at h3
  have H_product_rule : 0 ≤ δ₀ * norm_from_origin (kernel_quotient_path_construction W V) := mul_nonneg hδ₀ h_support_subset_5
  have hsplit : (δ + 3 * δ₀) * norm_from_origin (kernel_quotient_path_construction W V) = δ * norm_from_origin (kernel_quotient_path_construction W V) + δ₀ * norm_from_origin (kernel_quotient_path_construction W V) + 2 * (δ₀ * norm_from_origin (kernel_quotient_path_construction W V)) := by
    ring
  rw [hsplit]
  linarith

end spectral_character_approximation.main_sieve_estimate.main_approximation_existence
