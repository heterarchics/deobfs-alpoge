module
public import Proofs.tensor_solution_construction
public import Proofs.cone_eval_mod_p
public import Proofs.binomial_triangular_matrix
public import Proofs.cone_construction_properties
public import Proofs.cone_cross_entropy_bound
public import Proofs.cone_decomposition_validity
public import Proofs.cone_inner_product_bound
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

namespace spectral_character_approximation.lattice_approximation_constructions.cone_support_smoothness

open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

theorem shift_invariance_of_smoothness_bound {u : (product_finite_type → Fin (r + 1) → ZMod (p ^ n)) → W.M.F}
    (hN : ∀ E, uniform_random_variable E → is_nonpositive_on_special_set (u E)) (hfix : ∀ E, uniform_random_variable E → stabilizer_of_coloring E (u E)) {η : ℕ → ℝ → ℝ≥0}
    (hη : decreasing_truncated_sequence_prop n η) {ρ : ℝ≥0} (h_aeval_zero : ∀ m μ, η m μ ≤ ρ)
    (hshift : ∀ E D' : product_finite_type → Fin (r + 1) → ZMod (p ^ n), uniform_random_variable (shifted_pair E D') →
      u E ⊞₂ cone_module_from_family S n (fun _ => η) D' = u (fun o => E o - D' o) ⊞₂ cone_module_from_family S n (fun _ => η) D')
    {E : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (hE : uniform_random_variable E) {Γ : Type} {V : product_finite_type → Γ} (hV : Loc V)
    {Y : W.M.F} (hY : stabilizer_of_coloring V Y) :
    inner_product_form (u E) Y ≤ inner_product_form (cone_module_from_family S n (fun _ => η) E) Y := by
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have h_proper_analytic_38 : DependsOn (shifted_pair E V) ((I₁ ∪ I₂ : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
    independent_family_measure.span_depends_on hI₁ hI₂
  obtain ⟨C, J, nonneg_product, hC, h_nonneg_prod_3⟩ := exists_power_r_divisors (Fin (r + 1) → ZMod (p ^ n)) (I₁ ∪ I₂)
  have h_depends_on_9 : DependsOn C (J : Set pair_index_type_entropy_decomposition_determinant) := independent_family_measure.is_implies_depends_on_independent_family_measure_3 h_nonneg_prod_3
  have h_indep_shifted_10 : Indep C (shifted_pair E V) := indep_of_disjoint_index_sets h_depends_on_9 h_proper_analytic_38 nonneg_product.symm
  have hCE : Indep C E :=
    h_indep_shifted_10.mono (independent_family_measure.indep_self C) (independent_family_measure.indep_left E V)
  have h_exists_17 : Indep C V :=
    h_indep_shifted_10.mono (independent_family_measure.indep_self C) (independent_family_measure.indep_right E V)
  have h_proper_analytic_18 : uniform_random_variable (shifted_pair C E) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hC, hE, hCE⟩
  obtain ⟨A, ha_def_2⟩ : ∃ A : product_finite_type → Fin (r + 1) → ZMod (p ^ n), A = fun ω => E ω - C ω := ⟨_, rfl⟩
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
  have fun_eq_e : (fun ω => A ω + C ω) = E := by
    funext ω
    rw [ha_def_2]
    exact sub_add_cancel (E ω) (C ω)
  have structure_equiv := transform_preserves_validity S (fun _ : Fin (r + 1) => hη)
  have mollifier_nonpos : is_nonpositive_on_special_set (cone_module_from_family S n (fun _ => η) A) := structure_equiv.apply_satisfies A hA
  have h_stabilizer_fixed_pt : stabilizer_of_coloring A (cone_module_from_family S n (fun _ => η) A) := structure_equiv.eqv.span_implies hA
  have h_mollifier_nonpos : is_nonpositive_on_special_set (cone_module_from_family S n (fun _ => η) E) := structure_equiv.apply_satisfies E hE
  have stabilizer_holds_2 : stabilizer_of_coloring E (cone_module_from_family S n (fun _ => η) E) := structure_equiv.eqv.span_implies hE
  have h_n_ne_zero_2 : is_nonpositive_on_special_set (u C) := hN C hC
  have hfC : stabilizer_of_coloring C (u C) := hfix C hC
  have h_total_deg_zero : stabilizer_of_coloring C (ρ • kernel_quotient_path_construction W C) := sieve_projection_bounds.scalar_mul_preserves_vanishing (W_Z_satisfies_predicate hC.1) ρ
  have h_weight_drop : ∀ α, uniform_random_variable fun ω => A ω α :=
    fun α => ((indep_pi_iff (E := fun α ω => A ω α)).1 hA).1 α
  have hpos : 0 ≤ inner_product_form (cone_module_from_family S n (fun _ => η) A) Y := by
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure]
    refine le_trans ?_ (pairing_finset_sum _ Finset.univ _)
    refine Finset.sum_nonneg fun α _ => ?_
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure]
    exact S_P_pos S hη (h_weight_drop α) (hY.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer ⟨I₂, hI₂⟩)
  have h1 : inner_product_form (u E) Y ≤ inner_product_form (u E ⊞₂ cone_module_from_family S n (fun _ => η) A) Y := by
    have hb := normed_smul_metric_space.additive_pairing Y (u E) (cone_module_from_family S n (fun _ => η) A)
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure Y (u E), normed_smul_metric_space.inner_symm_normed_cone_structure Y (cone_module_from_family S n (fun _ => η) A), normed_smul_metric_space.inner_symm_normed_cone_structure Y] at hb
    linarith
  have h2 : u E ⊞₂ cone_module_from_family S n (fun _ => η) A = u C ⊞₂ cone_module_from_family S n (fun _ => η) A := by
    have hd := hshift E A subalgebra_le_e
    rw [h_diff_eq_c] at hd
    exact hd
  have h3 : inner_product_form (u C ⊞₂ cone_module_from_family S n (fun _ => η) A) Y ≤
      inner_product_form ((u C ⊞₂ cone_module_from_family S n (fun _ => η) A) ⊞₂ ρ • kernel_quotient_path_construction W C) Y := by
    have hb := normed_smul_metric_space.additive_pairing Y (u C ⊞₂ cone_module_from_family S n (fun _ => η) A) (ρ • kernel_quotient_path_construction W C)
    have h0 : inner_product_form (ρ • kernel_quotient_path_construction W C) Y = 0 := inner_indep_families_zero h_exists_17 (is_nonpositive_on_special_set.smul (loc_implies_of_construction hC.1) ρ) h_total_deg_zero hY
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure Y (u C ⊞₂ cone_module_from_family S n (fun _ => η) A), normed_smul_metric_space.inner_symm_normed_cone_structure Y (ρ • kernel_quotient_path_construction W C),
      normed_smul_metric_space.inner_symm_normed_cone_structure Y] at hb
    linarith
  have e1 : (u C ⊞₂ cone_module_from_family S n (fun _ => η) A) ⊞₂ ρ • kernel_quotient_path_construction W C =
      u C ⊞₂ (cone_module_from_family S n (fun _ => η) A ⊞₂ ρ • kernel_quotient_path_construction W C) := by
    rw [normed_smul_metric_space.op_commutativity (u C) (cone_module_from_family S n (fun _ => η) A), ← (dist_add_indep_eq h_indep_8 mollifier_nonpos h_stabilizer_fixed_pt hfC h_total_deg_zero).2]
    exact sieve_projection_bounds.indep_mixture_commutativity h_indep_8 mollifier_nonpos h_stabilizer_fixed_pt hfC h_total_deg_zero
  have e2 : cone_module_from_family S n (fun _ => η) A ⊞₂ ρ • kernel_quotient_path_construction W C = cone_module_from_family S n (fun _ => η) E ⊞₂ ρ • kernel_quotient_path_construction W C := by
    have h := cone_bounded_by_scalar_cone_evaluation_decomposition_2 S (fun _ : Fin (r + 1) => hη) (fun _ μ _ => h_aeval_zero 0 μ) A C hAC
    rw [fun_eq_e] at h
    exact h.symm
  have eval_rename_sum_inr_eq_aeval_map : u C ⊞₂ (cone_module_from_family S n (fun _ => η) E ⊞₂ ρ • kernel_quotient_path_construction W C) =
      cone_module_from_family S n (fun _ => η) E ⊞₂ (u C ⊞₂ ρ • kernel_quotient_path_construction W C) :=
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
  have h5 : inner_product_form (cone_module_from_family S n (fun _ => η) E ⊞₂ (u C ⊞₂ ρ • kernel_quotient_path_construction W C)) Y = inner_product_form (cone_module_from_family S n (fun _ => η) E) Y := by
    rw [normed_smul_metric_space.op_commutativity]
    exact modular_pair_constructions.indep_add_left_cancels h_indep_shifted_10 hX stabilizer_sum_mem (stabilizer_holds_2.mono (independent_family_measure.indep_left E V))
      (hY.mono (independent_family_measure.indep_right E V))
  rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, h5] at h3
  rw [h2] at h1
  linarith

def mulVec_equiv (s : ZMod (p ^ n)) : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) where
  toFun := binomial_power_matrix s
  invFun := binomial_power_matrix (-s)
  left_inv x := by
    simp only [binomial_power_matrix, Matrix.mulVec_mulVec, multiplicative_cone_evaluation_bounds_3, neg_add_cancel, at_zero_is_one, Matrix.one_mulVec]
  right_inv x := by
    simp only [binomial_power_matrix, Matrix.mulVec_mulVec, multiplicative_cone_evaluation_bounds_3, add_neg_cancel, at_zero_is_one, Matrix.one_mulVec]

theorem equiv_preserves_difference_condition (e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)))
    {E E' : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (h : uniform_random_variable (shifted_pair E E')) :
    uniform_random_variable (shifted_pair (fun ω => e (E ω)) fun ω => e (E' ω)) := by
  have h1 := uniform_random_variable.rel_update h (fun _ => e)
  have h2 := uniform_random_variable.rel_update h1.swap (fun _ => e)
  exact h2.swap

theorem eval_addition_invariance {t : mono_data r} (ht : all_satisfy_predicate n t) {η : ℕ → ℝ → ℝ≥0} (hη : decreasing_truncated_sequence_prop n η)
    (hle : ∀ i m μ, t i m μ ≤ η m μ) (v : option_int_type) (E D' : product_finite_type → Fin (r + 1) → ZMod (p ^ n))
    (h_one_le_pow_7 : uniform_random_variable (shifted_pair E D')) :
    cone_family_by_option_int S n t E v ⊞₂ cone_module_from_family S n (fun _ => η) D' =
      cone_family_by_option_int S n t (fun o => E o - D' o) v ⊞₂ cone_module_from_family S n (fun _ => η) D' := by
  have h_lift_preserves_pair : uniform_random_variable (shifted_pair (fun o => E o - D' o) D') := by
    have h' := uniform_random_variable.add_shift h_one_le_pow_7 (fun d => -d)
    simpa only [sub_eq_add_neg] using h'
  have hD : uniform_random_variable D' := h_lift_preserves_pair.swap.fst_2
  cases v with
  | none =>
    have hL := cone_monotone_in_A S (A := t ∘ Fin.rev) (B := fun _ => η) (fun i => ht _) (fun _ => hη)
      (fun α i μ _ => hle _ i μ) _ _ h_lift_preserves_pair
    simp only [sub_add_cancel] at hL
    simp only [cone_family_by_option_int, cone_reversed_coefficients]
    exact hL
  | some v =>
    have h_bounded_dependence_3 : all_satisfy_predicate n (fun _ : Fin (r + 1) => η) := fun _ => hη
    have hc := cone_eval_constant_poly S h_bounded_dependence_3 (fun _ => rfl) hD (some v)
    have hp := equiv_preserves_difference_condition (mulVec_equiv (r := r) (v : ZMod (p ^ n))) h_lift_preserves_pair
    have hL := cone_monotone_in_A S (A := t) (B := fun _ => η) ht (fun _ => hη) (fun α i μ _ => hle α i μ) _ _ hp
    simp only [mulVec_equiv, Equiv.coe_fn_mk, binomial_power_matrix, ← Matrix.mulVec_add, sub_add_cancel] at hL
    simp only [cone_family_by_option_int, cone_with_integer_shift, binomial_power_matrix] at hc ⊢
    rw [← hc]
    exact hL

theorem smoothness_bound_via_cone (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {t : mono_data r} (ht : all_satisfy_predicate n t) {η : ℕ → ℝ → ℝ≥0}
    (hη : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n η) (hle : ∀ i m μ, t i m μ ≤ η m μ) (u : option_int_type) {Γ : Type} {V : product_finite_type → Γ}
    (hV : Loc V) {Y : W.M.F} (hY : stabilizer_of_coloring V Y) :
    inner_product_form (cone_family_by_option_int S n t Z u) Y ≤ inner_product_form (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun _ => η) Z) Y := by
  obtain ⟨ρ, hρ⟩ := hη.2.1
  exact shift_invariance_of_smoothness_bound S (u := fun E => cone_family_by_option_int S n t E u) (fun E hE => cone_eval_is_integral S ht hE u)
    (fun E hE => cone_eval_is_nonneg S ht hE u) hη hρ (eval_addition_invariance S ht hη hle u) one_point_weighted_sum_probabilistic_independence_bounds hV hY

end spectral_character_approximation.lattice_approximation_constructions.cone_support_smoothness
