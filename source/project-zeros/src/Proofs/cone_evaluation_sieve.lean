module
public import Proofs.cone_integral_square_bound
public import Proofs.sieve_relation_majorant
public import Proofs.davenport_shear_transform
public import Proofs.mod_p_davenport_inequality
public import Proofs.truncation_filtration_kernel
public import Proofs.independence_factorization
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.convex_finsum_properties
public import Proofs.group_action_independence
public import Proofs.independent_family_props
public import Proofs.zmod_digit_extraction
public import Proofs.weighted_sum_relations

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations security_energy_estimates

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

omit [W.IsDense] in
private theorem zero_cone_evaluation_bounds_3 {Γ : Type} (Y : product_finite_type → Γ) : stabilizer_of_coloring Y (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]

omit [W.IsDense] in
private theorem finset_sum_cone_evaluation_bounds_3 {Γ : Type} {Y : product_finite_type → Γ} {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, stabilizer_of_coloring Y (u i)) : stabilizer_of_coloring Y (span_of_finset_pairwise s u) := by
  unfold span_of_finset_pairwise
  have hl : ∀ i ∈ s.toList, stabilizer_of_coloring Y (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact zero_cone_evaluation_bounds_3 Y
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact weighted_triple_approximation.indep_add_mem (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

private theorem of_cone_evaluation_bounds_3_2 {a b : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a) (hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n b) :
    all_satisfy_predicate n (affine_cone_generator r a b) := by
  intro i
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hb
  refine ⟨fun m => ((hm m).const_smul _).add (hm' m), ⟨(r - (i : ℕ)) • B + B', fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · simp only [affine_cone_generator, Pi.add_apply, Pi.smul_apply]
    exact add_le_add (nsmul_le_nsmul_right (hB m μ) _) (hB' m μ)
  · simp only [affine_cone_generator, Pi.add_apply, Pi.smul_apply]
    exact add_le_add (nsmul_le_nsmul_right (hd m μ) _) (hd' m μ)
  · simp only [affine_cone_generator, hz m hm, hz' m hm, _root_.smul_zero, add_zero]

private theorem of_cone_evaluation_bounds_3_3 {a : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a) (j : ℕ) : measurable_bdd_above_on_Ico p (a j) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact ⟨hm j, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB j μ⟩⟩

private theorem of_combined_sequence {a b : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a) (hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n b) (j : ℕ)
    (i : Fin (r + 1)) : measurable_bdd_above_on_Ico p (shifted_weight_function_davenport_sieve_inequalities r (a j) (b j) i) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, -, -⟩ := hb
  refine ⟨((hm j).const_smul _).add (hm' j), ⟨(r - (i : ℕ)) • B + B', ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  simp only [shifted_weight_function_davenport_sieve_inequalities, Pi.add_apply, Pi.smul_apply]
  exact add_le_add (nsmul_le_nsmul_right (hB j μ) _) (hB' j μ)

private theorem consecutive_terms {j k : ℕ} (hjk : j < k) (main_result_q_submodule_and_formal_series : k ≤ n) :
    measurable_wrt (reduce_mod_p_davenport_sieve_inequalities Z j) (reduce_mod_n k fun α ω => Z ω α) := by
  intro ω ω' h
  funext α
  have h1 := congrFun h α
  simp only [reduce_mod_p_davenport_sieve_inequalities]
  rw [← digit_of_reduction hjk main_result_q_submodule_and_formal_series (Z ω α), ← digit_of_reduction hjk main_result_q_submodule_and_formal_series (Z ω' α)]
  exact congrArg (tensor_decomposition_constrained p j) h1

private theorem trunc_preserves_uniformity (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {k : ℕ} (hk : k < n) : uniform_random_variable (reduce_mod_p_davenport_sieve_inequalities Z k) := by
  have hG := probabilistic_independence_bounds.multivariate_to_univariate (E := fun α ω => Z ω α) one_point_weighted_sum_probabilistic_independence_bounds
  let f : (Fin (r + 1) × Fin n → ZMod p) →+ (Fin (r + 1) → ZMod p) :=
    { toFun := fun x α => x (α, ⟨k, hk⟩), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y => ⟨fun a => y a.1, rfl⟩
  exact hG.comp (surjective_add_hom_is_measurable f hf)

private theorem trunc_independence (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {Δ : Type} {Z' : product_finite_type → Δ} (h_sets_eq : Indep Z Z') {k : ℕ} (hk : k < n) :
    Indep (reduce_mod_p_davenport_sieve_inequalities Z k) (shifted_pair Z' (reduce_mod_n k fun α ω => Z ω α)) := by
  have l_le_l_plus_kq := truncation_independent_of_high (E := fun α ω => Z ω α) one_point_weighted_sum_probabilistic_independence_bounds (i := k) hk.le
  have hf1 : measurable_wrt (reduce_mod_p_davenport_sieve_inequalities Z k) (truncation_mod_p_restricted k fun α ω => Z ω α) := by
    intro ω ω' h
    funext α
    exact congrFun h ⟨(α, ⟨k, hk⟩), le_rfl⟩
  have hi1 : Indep (reduce_mod_p_davenport_sieve_inequalities Z k) (reduce_mod_n k fun α ω => Z ω α) :=
    l_le_l_plus_kq.symm.mono hf1 (independent_family_measure.indep_self _)
  have h_one_le_prod_2 : measurable_wrt (shifted_pair (reduce_mod_p_davenport_sieve_inequalities Z k) (reduce_mod_n k fun α ω => Z ω α)) Z := by
    intro ω ω' h
    exact Prod.ext (funext fun α => congrArg (tensor_decomposition_constrained p k) (congrFun h α))
      (funext fun α => congrArg (residual_map p k) (congrFun h α))
  have norm_inv_two_i_complex_le_one : Indep Z' (shifted_pair (reduce_mod_p_davenport_sieve_inequalities Z k) (reduce_mod_n k fun α ω => Z ω α)) :=
    h_sets_eq.symm.mono (independent_family_measure.indep_self _) h_one_le_prod_2
  exact (Indep.associativity_x norm_inv_two_i_complex_le_one hi1).2

include S in
private theorem truncated_variance_bound (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {Δ : Type} {Z' : product_finite_type → Δ}
    (h_sets_eq : Indep Z Z') (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (hω : ∀ v, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (ω v)) (hc : ∀ v, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (c v))
    (ℓ : OnePoint (ZMod p) → option_int_type) (hℓ : ∀ v, (ℓ v).mk_word p = v) (s : OnePoint (ZMod p)) (k : ℕ) :
    k ≤ n → ∀ {y : OnePoint (ZMod p) → W.M.F}, (∀ v ∈ N, stabilizer_of_coloring Z' (y v)) →
      norm_from_origin (fibonacci_map_zmod_p p N (fun v => span_of_finset_pairwise (Finset.range k) (fun j =>
                       construct_mf_from_data D (shifted_weight_function_davenport_sieve_inequalities r (ω v j) (c v j)) (reduce_mod_p_davenport_sieve_inequalities Z j) (ℓ v)) ⊞₂ y v) s) ^ 2 ≤
        ∑ j ∈ Finset.range k, cone_integral_bound_cone_evaluation_bounds_3 p r N ω c j + norm_from_origin (fibonacci_map_zmod_p p N y s) ^ 2 := by
  induction k with
  | zero =>
    intro _ y _
    simp [span_of_finset_pairwise, midpoint_zero_left]
  | succ k ih =>
    intro hk y hy
    have main_result_q_submodule_and_formal_series : k < n := hk
    have hsplit : ∀ v ∈ N,
        span_of_finset_pairwise (Finset.range (k + 1)) (fun j => construct_mf_from_data D (shifted_weight_function_davenport_sieve_inequalities r (ω v j) (c v j)) (reduce_mod_p_davenport_sieve_inequalities Z j) (ℓ v)) ⊞₂ y v =
          construct_mf_from_data D (shifted_weight_function_davenport_sieve_inequalities r (ω v k) (c v k)) (reduce_mod_p_davenport_sieve_inequalities Z k) (ℓ v) ⊞₂
            (span_of_finset_pairwise (Finset.range k) (fun j => construct_mf_from_data D (shifted_weight_function_davenport_sieve_inequalities r (ω v j) (c v j)) (reduce_mod_p_davenport_sieve_inequalities Z j) (ℓ v)) ⊞₂ y v) := by
      intro v boolean_component_weight
      obtain ⟨𝒦, cone_indep_bounds, hmem, log_height_div⟩ := davenport_existence_of_good_set (D := D) one_point_weighted_sum_probabilistic_independence_bounds (ℓ v)
      have hP : ∀ j < n, construct_mf_from_data D (shifted_weight_function_davenport_sieve_inequalities r (ω v j) (c v j)) (reduce_mod_p_davenport_sieve_inequalities Z j) (ℓ v) ∈ 𝒦 :=
        fun j hj => hmem _ (of_combined_sequence (hω v) (hc v) j) j hj
      have hB : span_of_finset_pairwise (Finset.range k) (fun j => construct_mf_from_data D (shifted_weight_function_davenport_sieve_inequalities r (ω v j) (c v j)) (reduce_mod_p_davenport_sieve_inequalities Z j) (ℓ v)) ∈ 𝒦 :=
        cone_indep_bounds.finsum_mem_cone fun j hj => hP j (by simp at hj; omega)
      rw [convex_finset_sum_and_digit_independence.finsum_range_succ cone_indep_bounds (fun j hj => hP j (by omega)), op_commutativity (span_of_finset_pairwise _ _)]
      have h := (pythagorean_indep_families h_sets_eq (log_height_div _ (hP k main_result_q_submodule_and_formal_series)).1 (log_height_div _ hB).1
        (log_height_div _ (cone_indep_bounds.box _ (hP k main_result_q_submodule_and_formal_series) _ hB)).1 (log_height_div _ (hP k main_result_q_submodule_and_formal_series)).2 (log_height_div _ hB).2
        (zero_cone_evaluation_bounds_3 Z') (hy v boolean_component_weight)).2.2
      rw [op_zero_right, midpoint_zero_left] at h
      exact h.symm
    have h_stabilizer_fixed_pt_5 : ∀ v ∈ N, stabilizer_of_coloring (shifted_pair Z' (reduce_mod_n k fun α ω => Z ω α))
        (span_of_finset_pairwise (Finset.range k) (fun j => construct_mf_from_data D (shifted_weight_function_davenport_sieve_inequalities r (ω v j) (c v j)) (reduce_mod_p_davenport_sieve_inequalities Z j) (ℓ v)) ⊞₂ y v) := by
      intro v boolean_component_weight
      refine weighted_triple_approximation.indep_add_mem (finset_sum_cone_evaluation_bounds_3 _ _ fun j hj => ?_)
        ((hy v boolean_component_weight).mono (independent_family_measure.indep_left _ _))
      have hj' := Finset.mem_range.mp hj
      exact (((davenport_point_satisfies_conditions (D := D) (trunc_preserves_uniformity one_point_weighted_sum_probabilistic_independence_bounds (by omega)) (of_combined_sequence (hω v) (hc v) j)
        (ℓ v)).2.mono (consecutive_terms hj' main_result_q_submodule_and_formal_series.le))).mono (independent_family_measure.indep_right _ _)
    have mul_ineq := main_inequality_public (D := D) hW S (trunc_preserves_uniformity one_point_weighted_sum_probabilistic_independence_bounds main_result_q_submodule_and_formal_series) (trunc_independence one_point_weighted_sum_probabilistic_independence_bounds h_sets_eq main_result_q_submodule_and_formal_series) N
      (fun v => ω v k) (fun v => c v k) (fun v => of_cone_evaluation_bounds_3_3 (hω v) k) (fun v => of_cone_evaluation_bounds_3_3 (hc v) k)
      ℓ hℓ h_stabilizer_fixed_pt_5 s
    have hb : cone_integral_bound_cone_evaluation_bounds_3 p r N (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v k)) (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v k)) 0 =
        cone_integral_bound_cone_evaluation_bounds_3 p r N ω c k := by
      simp [cone_integral_bound_cone_evaluation_bounds_3, additive_combinatorics_sieve.Cone.cone_scaled_sum, additive_combinatorics_sieve.Cone.truncate_at_j]
    have ih_result_3 := ih main_result_q_submodule_and_formal_series.le hy
    rw [sum_congr_fun hsplit s, Finset.sum_range_succ]
    linarith

theorem full_variance_bound (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {Δ : Type} {Z' : product_finite_type → Δ}
    (h_sets_eq : Indep Z Z') (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (hω : ∀ v, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (ω v)) (hc : ∀ v, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (c v))
    (ℓ : OnePoint (ZMod p) → option_int_type) (hℓ : ∀ v, (ℓ v).mk_word p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, stabilizer_of_coloring Z' (y v)) (s : OnePoint (ZMod p)) :
    norm_from_origin (fibonacci_map_zmod_p p N (fun v => cone_family_by_option_int S n (affine_cone_generator r (ω v) (c v)) Z (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      ∑ j ∈ Finset.range n, cone_integral_bound_cone_evaluation_bounds_3 p r N ω c j + norm_from_origin (fibonacci_map_zmod_p p N y s) ^ 2 := by
  have h1 := sieve_majorant_bound (D := D) S one_point_weighted_sum_probabilistic_independence_bounds h_sets_eq N (fun v => affine_cone_generator r (ω v) (c v))
    (fun v => of_cone_evaluation_bounds_3_2 (hω v) (hc v)) ℓ hy s
  exact (pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) h1 2).trans
    (truncated_variance_bound (D := D) S hW one_point_weighted_sum_probabilistic_independence_bounds h_sets_eq N ω c hω hc ℓ hℓ s n le_rfl hy)

end spectral_character_approximation.cone_evaluation_bounds
