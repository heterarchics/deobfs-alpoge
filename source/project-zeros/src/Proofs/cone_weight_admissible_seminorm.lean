module
public import Proofs.three_point_sieve
public import Proofs.cone_eval_mod_p
public import Proofs.cone_decomposition_validity
public import Proofs.cone_cross_entropy_bound
public import Proofs.finset_sum_cone_lemmas
public import Proofs.probabilistic_independence_bounds_5
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.finset_sum_pair_ops
public import Proofs.conditional_expectation
public import Proofs.coordinate_projection_lattice
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.independent_rename_partition
public import Proofs.independent_family_props
public import Proofs.uniform_random_var_equiv

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.admissible_data_probabilistic_independence_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r κ : ℕ}


private theorem cone_property_additive {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a) (hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n b) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (a + b) := by
  obtain ⟨upper_half_digit, ⟨A, hA⟩, derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden, complex_norm_bound⟩ := ha
  obtain ⟨reduction_maps_element_into_image, ⟨B, hB⟩, fourier_transform_sum_b_identity, map_to_V⟩ := hb
  refine ⟨fun m => (upper_half_digit m).add (reduction_maps_element_into_image m), ⟨A + B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact add_le_add (hA m μ) (hB m μ)
  · exact add_le_add (derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden m μ) (fourier_transform_sum_b_identity m μ)
  · rw [Pi.add_apply, complex_norm_bound m hm, map_to_V m hm, add_zero]

private theorem base_case_base_case_and_polynomial_bound (n : ℕ) : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n 0 :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem cone_sum_admissible {n : ℕ} {ι : Type} (s : Finset ι) {a : ι → ℕ → ℝ → ℝ≥0}
    (ha : ∀ i ∈ s, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (a i)) : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using base_case_base_case_and_polynomial_bound n
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact cone_property_additive (ha j (Finset.mem_insert_self j s))
      (ih fun i hi => ha i (Finset.mem_insert_of_mem hi))

private theorem cone_zero_weight_gives_zero {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} (G : product_finite_type → σ → ZMod (p ^ n))
    (hG : uniform_random_variable G) : additive_combinatorics_sieve.Cone.cone_module_from_family S n (0 : σ → ℕ → ℝ → ℝ≥0) G = 0 := by
  have h := additive_combinatorics_sieve.Cone.smul_rational_approximation_construction S (A := (0 : σ → ℕ → ℝ → ℝ≥0)) (fun _ => base_case_base_case_and_polynomial_bound n) 0 hG
  rw [zero_smul, normed_smul_metric_space.zero_smul'] at h
  exact h

private theorem cone_sum_subadditivity_filter_sets_and_cones {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {ι : Type} (s : Finset ι)
    {A : ι → σ → ℕ → ℝ → ℝ≥0} (hA : ∀ i ∈ s, ∀ q, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (A i q)) {G : product_finite_type → σ → ZMod (p ^ n)}
    (hG : uniform_random_variable G) (x : W.M.F) :
    ∑ i ∈ s, inner_product_form x (additive_combinatorics_sieve.Cone.cone_module_from_family S n (A i) G) ≤ inner_product_form x (additive_combinatorics_sieve.Cone.cone_module_from_family S n (∑ i ∈ s, A i) G) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cone_zero_weight_gives_zero S G hG]
  | insert j s hj ih =>
    have hs : ∀ q, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n ((∑ i ∈ s, A i) q) := fun q => by
      rw [Finset.sum_apply q s A]
      exact cone_sum_admissible s fun i hi => hA i (Finset.mem_insert_of_mem hi) q
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      additive_combinatorics_sieve.Cone.additive_rational_approximation_construction S (hA j (Finset.mem_insert_self j s)) hs hG]
    have h1 := normed_smul_metric_space.additive_pairing x (additive_combinatorics_sieve.Cone.cone_module_from_family S n (A j) G) (additive_combinatorics_sieve.Cone.cone_module_from_family S n (∑ i ∈ s, A i) G)
    have h2 := ih fun i hi => hA i (Finset.mem_insert_of_mem hi)
    linarith

open additive_combinatorics_sieve.Cone katet_metric_space in
private theorem cone_monotone_in_weight {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {A B : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ q, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (A q)) (hB : ∀ q, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (B q))
    (hAB : ∀ q m, ∀ μ ∈ open_interval_one_to_p p, A q m μ ≤ B q m μ) {E : product_finite_type → σ → ZMod (p ^ n)} (hE : uniform_random_variable E) {Γ : Type}
    {V : product_finite_type → Γ} (hV : Loc V) {Y : W.M.F} (hY : stabilizer_of_coloring V Y) :
    inner_product_form (cone_module_from_family S n A E) Y ≤ inner_product_form (cone_module_from_family S n B E) Y := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ≥0, ∀ q, ∀ μ ∈ open_interval_one_to_p p, B q 0 μ ≤ ρ := by
    choose c hc using fun q => (hB q).2.1
    exact ⟨∑ q, c q, fun q μ _ => (hc q 0 μ).trans
      (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ q))⟩
  have hu := transform_preserves_validity S hA
  have hy := transform_preserves_validity S hB
  have hle : Le (cone_module_from_family S n A) (cone_module_from_family S n B) := cone_monotone_in_A S hA hB hAB
  have primitive_recursive_primitive_recursive_approximation_3 : Le (cone_module_from_family S n B) fun F => ρ • kernel_quotient_path_construction W F := cone_bounded_by_scalar_cone_evaluation_decomposition_2 S hB hρ
  have h_eval_pair : Le (cone_module_from_family S n B) (cone_module_from_family S n B) := cone_monotone_in_A S hB hB fun _ _ _ _ => le_rfl
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have h_proper_analytic_38 : DependsOn (shifted_pair E V) ((I₁ ∪ I₂ : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
    independent_family_measure.span_depends_on hI₁ hI₂
  obtain ⟨C, J, nonneg_product, hC, h_nonneg_prod_3⟩ := exists_power_r_divisors (σ → ZMod (p ^ n)) (I₁ ∪ I₂)
  have h_depends_on_9 : DependsOn C (J : Set pair_index_type_entropy_decomposition_determinant) := independent_family_measure.is_implies_depends_on_independent_family_measure_3 h_nonneg_prod_3
  have h_indep_shifted_10 : Indep C (shifted_pair E V) := indep_of_disjoint_index_sets h_depends_on_9 h_proper_analytic_38 nonneg_product.symm
  have hCE : Indep C E :=
    h_indep_shifted_10.mono (independent_family_measure.indep_self C) (independent_family_measure.indep_left E V)
  have h_exists_17 : Indep C V :=
    h_indep_shifted_10.mono (independent_family_measure.indep_self C) (independent_family_measure.indep_right E V)
  have h_proper_analytic_18 : uniform_random_variable (shifted_pair C E) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hC, hE, hCE⟩
  obtain ⟨A', ha_def_2⟩ : ∃ A' : product_finite_type → σ → ZMod (p ^ n), A' = fun ω => E ω - C ω := ⟨_, rfl⟩
  have hAC : uniform_random_variable (shifted_pair A' C) := by
    have h := uniform_random_variable.add_shift h_proper_analytic_18.swap (fun c => -c)
    rw [ha_def_2]
    simpa only [sub_eq_add_neg] using h
  have hA' : uniform_random_variable A' := hAC.fst_2
  have h_indep_8 : Indep A' C := hAC.indep_2
  have h_indep_e_c : Indep E C := hCE.symm
  have h_sum_eq_e : (fun ω => C ω + A' ω) = E := by
    funext ω
    rw [ha_def_2]
    exact add_sub_cancel (C ω) (E ω)
  have fun_eq_e : (fun ω => A' ω + id (C ω)) = E := by
    funext ω
    rw [ha_def_2]
    exact sub_add_cancel (E ω) (C ω)
  have mollifier_nonpos : is_nonpositive_on_special_set (cone_module_from_family S n B A') := hy.apply_satisfies A' hA'
  have h_stabilizer_fixed_pt : stabilizer_of_coloring A' (cone_module_from_family S n B A') := hy.eqv.span_implies hA'
  have h_mollifier_nonpos : is_nonpositive_on_special_set (cone_module_from_family S n B E) := hy.apply_satisfies E hE
  have stabilizer_holds_2 : stabilizer_of_coloring E (cone_module_from_family S n B E) := hy.eqv.span_implies hE
  have h_n_ne_zero_2 : is_nonpositive_on_special_set (cone_module_from_family S n A C) := hu.apply_satisfies C hC
  have hfC : stabilizer_of_coloring C (cone_module_from_family S n A C) := hu.eqv.span_implies hC
  have h_total_deg_zero : stabilizer_of_coloring C (ρ • kernel_quotient_path_construction W C) := sieve_projection_bounds.scalar_mul_preserves_vanishing (W_Z_satisfies_predicate hC.1) ρ
  have h1 : inner_product_form (cone_module_from_family S n A E) Y ≤ inner_product_form (cone_module_from_family S n A E ⊞₂ cone_module_from_family S n B A') Y := by
    have hb := normed_smul_metric_space.additive_pairing Y (cone_module_from_family S n A E) (cone_module_from_family S n B A')
    have hp := nonneg_pairing_probabilistic_independence_bounds_3 hy h_eval_pair hA' (hY.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer ⟨I₂, hI₂⟩)
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure Y (cone_module_from_family S n A E), normed_smul_metric_space.inner_symm_normed_cone_structure Y (cone_module_from_family S n B A'), normed_smul_metric_space.inner_symm_normed_cone_structure Y] at hb
    linarith
  have h2 : cone_module_from_family S n A E ⊞₂ cone_module_from_family S n B A' = cone_module_from_family S n A C ⊞₂ cone_module_from_family S n B A' := by
    have h := hle C A' hAC.swap
    rw [h_sum_eq_e] at h
    exact h
  have h0 : inner_product_form (ρ • kernel_quotient_path_construction W C) Y = 0 :=
    inner_indep_families_zero h_exists_17 (is_nonpositive_on_special_set.smul (loc_implies_of_construction hC.1) ρ) h_total_deg_zero hY
  have h3 : inner_product_form (cone_module_from_family S n A C ⊞₂ cone_module_from_family S n B A') Y ≤
      inner_product_form ((cone_module_from_family S n A C ⊞₂ cone_module_from_family S n B A') ⊞₂ ρ • kernel_quotient_path_construction W C) Y := by
    have hb := normed_smul_metric_space.additive_pairing Y (cone_module_from_family S n A C ⊞₂ cone_module_from_family S n B A') (ρ • kernel_quotient_path_construction W C)
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure Y (cone_module_from_family S n A C ⊞₂ cone_module_from_family S n B A'), normed_smul_metric_space.inner_symm_normed_cone_structure Y (ρ • kernel_quotient_path_construction W C),
      normed_smul_metric_space.inner_symm_normed_cone_structure Y] at hb
    linarith
  have e1 : (cone_module_from_family S n A C ⊞₂ cone_module_from_family S n B A') ⊞₂ ρ • kernel_quotient_path_construction W C =
      cone_module_from_family S n A C ⊞₂ (cone_module_from_family S n B A' ⊞₂ ρ • kernel_quotient_path_construction W C) := by
    rw [normed_smul_metric_space.op_commutativity (cone_module_from_family S n A C) (cone_module_from_family S n B A'), ← (dist_add_indep_eq h_indep_8 mollifier_nonpos h_stabilizer_fixed_pt hfC h_total_deg_zero).2]
    exact sieve_projection_bounds.indep_mixture_commutativity h_indep_8 mollifier_nonpos h_stabilizer_fixed_pt hfC h_total_deg_zero
  have e2 : cone_module_from_family S n B A' ⊞₂ ρ • kernel_quotient_path_construction W C = cone_module_from_family S n B E ⊞₂ ρ • kernel_quotient_path_construction W C := by
    have h := le_implies_shift_invariance hy.eqv primitive_recursive_primitive_recursive_approximation_3 hA' h_indep_8 id
    rw [fun_eq_e] at h
    exact h.symm
  have eval_rename_sum_inr_eq_aeval_map : cone_module_from_family S n A C ⊞₂ (cone_module_from_family S n B E ⊞₂ ρ • kernel_quotient_path_construction W C) =
      cone_module_from_family S n B E ⊞₂ (cone_module_from_family S n A C ⊞₂ ρ • kernel_quotient_path_construction W C) :=
    (sieve_projection_bounds.indep_mixture_commutativity h_indep_e_c h_mollifier_nonpos stabilizer_holds_2 hfC h_total_deg_zero).symm
  have h_obtain_5 : kernel_quotient_path_construction W C = kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds J) :=
    (partition_block.Is.top h_nonneg_prod_3).symm.trans
      (partition_block.Is.top ((independent_family_measure.is_iff_ker_eq_independent_family_measure_3).2 (ker_indicator_eq_partition J)))
  have hX : is_nonpositive_on_special_set (cone_module_from_family S n A C ⊞₂ ρ • kernel_quotient_path_construction W C) := by
    have hk := renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.transitive_via (W := W) (hfC.indep_implies_determined h_depends_on_9)
    have h_renaming_stab_bounds : exists_renaming_stabilizer_probabilistic_independence_bounds_3 (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds J)) :=
      ⟨J, (W_Z_satisfies_predicate (independent_family_measure.reindex_is_local J)).indep_implies_determined (independent_family_measure.depends_on_projection J)⟩
    have h := (normed_add_smul_orthogonal_both (pairing_holds J) ⟨loc_implies_of_construction (independent_family_measure.reindex_is_local J), h_renaming_stab_bounds⟩
      ⟨coordinate_projection_support.indexed_family_is_closed J, ⟨J, coordinate_projection_support.indexed_family_in_target_set J⟩⟩ h_n_ne_zero_2 hk ρ).1
    rw [h_obtain_5]
    exact h
  have stabilizer_sum_mem : stabilizer_of_coloring C (cone_module_from_family S n A C ⊞₂ ρ • kernel_quotient_path_construction W C) := sieve_projection_bounds.indep_add_mem hfC h_total_deg_zero
  have h5 : inner_product_form (cone_module_from_family S n B E ⊞₂ (cone_module_from_family S n A C ⊞₂ ρ • kernel_quotient_path_construction W C)) Y = inner_product_form (cone_module_from_family S n B E) Y := by
    rw [normed_smul_metric_space.op_commutativity]
    exact modular_pair_constructions.indep_add_left_cancels h_indep_shifted_10 hX stabilizer_sum_mem (stabilizer_holds_2.mono (independent_family_measure.indep_left E V))
      (hY.mono (independent_family_measure.indep_right E V))
  rw [h2] at h1
  rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, h5] at h3
  linarith

def cone_product_def (n : ℕ) (t : mono_data r) (Z : product_finite_type → Fin κ → Fin (r + 1) → ZMod (p ^ n)) (u : option_int_type) : W.M.F :=
  span_of_finset_pairwise Finset.univ fun k : Fin κ => cone_family_by_option_int S n t (fun ω => Z ω k) u

def decreasing_weight_vector (r : ℕ) (U : Set ℝ) : mono_data r := fun i => additive_combinatorics_sieve.sigma_reindexed_sum (r - (i : ℕ)) U

def constant_weight_vector (r : ℕ) (U : Set ℝ) : mono_data r := fun _ => additive_combinatorics_sieve.sigma_reindexed_sum r U


private def cone_weight_selector (u : option_int_type) (t : mono_data r) : Fin κ × Fin (r + 1) → ℕ → ℝ → ℝ≥0 :=
  match u with
  | none => fun q => t (Fin.rev q.2)
  | some _ => fun q => t q.2

private def cone_Z_transform {n : ℕ} (u : option_int_type) (Z : product_finite_type → Fin κ → Fin (r + 1) → ZMod (p ^ n)) :
    product_finite_type → Fin κ × Fin (r + 1) → ZMod (p ^ n) :=
  match u with
  | none => fun ω q => Z ω q.1 q.2
  | some v => fun ω q => binomial_power_matrix (v : ZMod (p ^ n)) (Z ω q.1) q.2

private def mulVec_equiv {R : Type} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) where
  toFun := binomial_power_matrix s
  invFun := binomial_power_matrix (-s)
  left_inv z := by
    simp only [binomial_power_matrix, Matrix.mulVec_mulVec, multiplicative_cone_evaluation_bounds_3, neg_add_cancel, at_zero_is_one, Matrix.one_mulVec]
  right_inv z := by
    simp only [binomial_power_matrix, Matrix.mulVec_mulVec, multiplicative_cone_evaluation_bounds_3, add_neg_cancel, at_zero_is_one, Matrix.one_mulVec]

private theorem cone_transform_preserves_admissibility {n : ℕ} {Z : product_finite_type → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (u : option_int_type) :
    uniform_random_variable (cone_Z_transform u Z) := by
  cases u with
  | none =>
    exact independent_family_measure.indep_equiv_map one_point_weighted_sum_probabilistic_independence_bounds (Equiv.curry (Fin κ) (Fin (r + 1)) (ZMod (p ^ n))).symm
  | some v =>
    have h := independent_family_measure.indep_equiv_map one_point_weighted_sum_probabilistic_independence_bounds (Equiv.piCongrRight fun _ : Fin κ => mulVec_equiv r (v : ZMod (p ^ n)))
    exact independent_family_measure.indep_equiv_map h (Equiv.curry (Fin κ) (Fin (r + 1)) (ZMod (p ^ n))).symm

private theorem cone_weight_selector_admissible {n : ℕ} {t : mono_data r} (ht : all_satisfy_predicate n t) (u : option_int_type) (q : Fin κ × Fin (r + 1)) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (cone_weight_selector u t q) := by
  cases u <;> exact ht _

private theorem cone_product_equals_cone {n : ℕ} {Z : product_finite_type → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {t : mono_data r}
    (ht : all_satisfy_predicate n t) (u : option_int_type) :
    cone_product_def S n t Z u = additive_combinatorics_sieve.Cone.cone_module_from_family S n (cone_weight_selector u t) (cone_Z_transform u Z) := by
  classical
  obtain ⟨ℒ, convex_set_exists, hmem, -, -⟩ := S.existence_orthogonal_cone_family (E := fun q ω => cone_Z_transform u Z ω q) (cone_transform_preserves_admissibility one_point_weighted_sum_probabilistic_independence_bounds u)
  unfold additive_combinatorics_sieve.Cone.cone_module_from_family
  rw [convex_hull_like_set.finset_sum_fubini convex_set_exists fun q => hmem q _ (additive_combinatorics_sieve.Cone.cone_construction_forms_cone S (cone_weight_selector_admissible ht u q))]
  cases u <;> rfl

theorem cone_ball {m n : ℕ} (hmn : m ≤ n) {U : Set ℝ} (hU : MeasurableSet U) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (additive_combinatorics_sieve.sigma_reindexed_sum m U) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold additive_combinatorics_sieve.sigma_reindexed_sum
    split_ifs
    · exact measurable_one.indicator hU
    · exact measurable_const
  · unfold additive_combinatorics_sieve.sigma_reindexed_sum
    split_ifs
    · by_cases hμ : μ ∈ U
      · simp [Set.indicator_of_mem hμ]
      · simp [Set.indicator_of_notMem hμ]
    · exact zero_le_one
  · unfold additive_combinatorics_sieve.sigma_reindexed_sum
    by_cases h : j + 1 < m
    · simp [h, show j < m by omega]
    · simp only [h, ↓reduceIte]
      positivity
  · unfold additive_combinatorics_sieve.sigma_reindexed_sum
    simp [show ¬ j < m by omega]

theorem le_one_additive_combinatorics_sieve (m : ℕ) (U : Set ℝ) (j : ℕ) (μ : ℝ) : additive_combinatorics_sieve.sigma_reindexed_sum m U j μ ≤ 1 := by
  unfold additive_combinatorics_sieve.sigma_reindexed_sum
  split_ifs
  · by_cases hμ : μ ∈ U
    · simp [Set.indicator_of_mem hμ]
    · simp [Set.indicator_of_notMem hμ]
  · exact zero_le_one

theorem filter_sum_preserves_property_filter_sets_and_cones {n : ℕ} {ι : Type} (s : Finset ι) {t : ι → mono_data r} (ht : ∀ i ∈ s, all_satisfy_predicate n (t i)) :
    all_satisfy_predicate n (∑ i ∈ s, t i) := by
  intro i
  have h : (∑ j ∈ s, t j) i = ∑ j ∈ s, t j i := Finset.sum_apply i s t
  rw [h]
  exact cone_sum_admissible s fun j hj => ht j hj i

theorem filter_sum_subadditivity {n : ℕ} {Z : product_finite_type → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {ι : Type}
    (s : Finset ι) {t : ι → mono_data r} (ht : ∀ i ∈ s, all_satisfy_predicate n (t i)) (u : option_int_type) (x : W.M.F) :
    ∑ i ∈ s, inner_product_form x (cone_product_def S n (t i) Z u) ≤ inner_product_form x (cone_product_def S n (∑ i ∈ s, t i) Z u) := by
  have hrows : cone_weight_selector u (∑ i ∈ s, t i) = ∑ i ∈ s, cone_weight_selector (κ := κ) u (t i) := by
    funext q
    cases u <;> simp [cone_weight_selector, Finset.sum_apply]
  calc ∑ i ∈ s, inner_product_form x (cone_product_def S n (t i) Z u)
      = ∑ i ∈ s, inner_product_form x (additive_combinatorics_sieve.Cone.cone_module_from_family S n (cone_weight_selector u (t i)) (cone_Z_transform u Z)) :=
        Finset.sum_congr rfl fun i hi => by rw [cone_product_equals_cone S one_point_weighted_sum_probabilistic_independence_bounds (ht i hi) u]
    _ ≤ inner_product_form x (additive_combinatorics_sieve.Cone.cone_module_from_family S n (∑ i ∈ s, cone_weight_selector u (t i)) (cone_Z_transform u Z)) :=
        cone_sum_subadditivity_filter_sets_and_cones S s (fun i hi q => cone_weight_selector_admissible (ht i hi) u q) (cone_transform_preserves_admissibility one_point_weighted_sum_probabilistic_independence_bounds u) x
    _ = inner_product_form x (cone_product_def S n (∑ i ∈ s, t i) Z u) := by
        rw [cone_product_equals_cone S one_point_weighted_sum_probabilistic_independence_bounds (filter_sum_preserves_property_filter_sets_and_cones s ht) u, hrows]

theorem filter_monotonicity {n : ℕ} {Z : product_finite_type → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {a b : mono_data r}
    (ha : all_satisfy_predicate n a) (hb : all_satisfy_predicate n b) (hab : ∀ i j, ∀ μ ∈ open_interval_one_to_p p, a i j μ ≤ b i j μ) {Γ : Type} {V : product_finite_type → Γ}
    (hV : Loc V) {Y : W.M.F} (hY : stabilizer_of_coloring V Y) :
    inner_product_form Y (cone_product_def S n a Z (some 0)) ≤ inner_product_form Y (cone_product_def S n b Z (some 0)) := by
  rw [cone_product_equals_cone S one_point_weighted_sum_probabilistic_independence_bounds ha, cone_product_equals_cone S one_point_weighted_sum_probabilistic_independence_bounds hb, inner_symm_normed_cone_structure Y, inner_symm_normed_cone_structure Y]
  exact cone_monotone_in_weight S (cone_weight_selector_admissible ha (some 0)) (cone_weight_selector_admissible hb (some 0)) (fun q m μ hμ => hab q.2 m μ hμ)
    (cone_transform_preserves_admissibility one_point_weighted_sum_probabilistic_independence_bounds _) hV hY

theorem filter_upper_bound_by_eta {n : ℕ} {Z : product_finite_type → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {t : mono_data r}
    (ht : all_satisfy_predicate n t) {η : ℕ → ℝ → ℝ≥0} (hη : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n η) (hle : ∀ i j μ, t i j μ ≤ η j μ) (u : option_int_type)
    {Γ : Type} {V : product_finite_type → Γ} (hV : Loc V) {Y : W.M.F} (hY : stabilizer_of_coloring V Y) :
    inner_product_form Y (cone_product_def S n t Z u) ≤ inner_product_form Y (cone_product_def S n (fun _ => η) Z (some 0)) := by
  have hc : all_satisfy_predicate n (fun _ : Fin (r + 1) => η) := fun _ => hη
  have h_set_eq_2 : ∀ k, uniform_random_variable fun ω => Z ω k := fun k =>
    one_point_weighted_sum_probabilistic_independence_bounds.comp (surjective_add_hom_is_measurable (Pi.evalAddMonoidHom (fun _ : Fin κ => Fin (r + 1) → ZMod (p ^ n)) k)
      fun y => ⟨fun _ => y, rfl⟩)
  have extended_node_to_base : cone_product_def S n (fun _ => η) Z u = cone_product_def S n (fun _ => η) Z (some 0) := by
    unfold cone_product_def
    congr 1
    funext k
    rw [cone_eval_constant_poly S hc (fun _ => rfl) (h_set_eq_2 k) u, cone_eval_constant_poly S hc (fun _ => rfl) (h_set_eq_2 k) (some 0)]
  rw [← extended_node_to_base, cone_product_equals_cone S one_point_weighted_sum_probabilistic_independence_bounds ht, cone_product_equals_cone S one_point_weighted_sum_probabilistic_independence_bounds hc, inner_symm_normed_cone_structure Y, inner_symm_normed_cone_structure Y]
  refine cone_monotone_in_weight S (cone_weight_selector_admissible ht _) (cone_weight_selector_admissible hc _) (fun q m μ _ => ?_) (cone_transform_preserves_admissibility one_point_weighted_sum_probabilistic_independence_bounds _) hV hY
  cases u <;> exact hle _ _ _

end spectral_character_approximation.Filter.admissible_data_probabilistic_independence_bounds
