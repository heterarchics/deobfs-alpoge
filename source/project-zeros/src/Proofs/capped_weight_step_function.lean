module

public import Proofs.step_function_lookup

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.step_function_inner_product

open entropy_decomposition_determinant entropy_decomposition_determinant.approximation_probability_convergence normed_smul_metric_space

variable {K : Type} [Field K] (A : admissible_structure_entropy_decomposition_determinant K) {I : Finset pair_index_type_entropy_decomposition_determinant} (Y : ℕ → tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant) (n : ℕ)

def reversed_weighted_list (w : Fin (n + 1) → ℝ) : List (tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant × ℝ) :=
  List.ofFn fun k => (Y (Fin.rev k : ℕ), w k)

variable {Y n}

theorem antitone_range_is_chain (anti : Antitone Y) : IsChain (· ≤ ·) (Set.range Y) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  rcases le_total i j with h | h
  · exact Or.inr (anti h)
  · exact Or.inl (anti h)

theorem reversed_list_elements_in_range (w : Fin (n + 1) → ℝ) : ∀ p ∈ reversed_weighted_list Y n w, p.1 ∈ Set.range Y := by
  intro p hp
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp
  exact ⟨_, rfl⟩

theorem reversed_list_satisfies_property (hon : ∀ i, (Y i).is_pull_family I) (anti : Antitone Y) {w : Fin (n + 1) → ℝ}
    (hw : ∀ k, 0 ≤ w k) : good_function_structure_probabilistic_independence_bounds I (reversed_weighted_list Y n w) := by
  refine ⟨List.pairwise_ofFn.2 fun i j hij => anti ?_, fun p hp => ?_⟩
  · exact Fin.le_def.1 (Fin.rev_lt_rev.2 hij).le
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp
    exact ⟨hon _, hw k⟩

theorem reversed_list_cdf_formula (w : Fin (n + 1) → ℝ) (r : ℝ) :
    capped_weight_sum I (reversed_weighted_list Y n w) r = ∑ k, if r ≤ main_entropy_bound_existence I (Y (Fin.rev k : ℕ)) then w k else 0 := by
  rw [capped_weight_sum, reversed_weighted_list, List.map_ofFn, List.sum_ofFn]
  rfl

theorem step_function_additive (w v : Fin (n + 1) → ℝ) (r : ℝ) :
    capped_weight_sum I (reversed_weighted_list Y n (w + v)) r = capped_weight_sum I (reversed_weighted_list Y n w) r + capped_weight_sum I (reversed_weighted_list Y n v) r := by
  rw [reversed_list_cdf_formula, reversed_list_cdf_formula, reversed_list_cdf_formula, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem step_function_homogeneous (c : ℝ) (w : Fin (n + 1) → ℝ) (r : ℝ) :
    capped_weight_sum I (reversed_weighted_list Y n fun k => c * w k) r = c * capped_weight_sum I (reversed_weighted_list Y n w) r := by
  rw [reversed_list_cdf_formula, reversed_list_cdf_formula, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem step_function_nonneg_step_function_inner_product {w : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k) (r : ℝ) :
    0 ≤ capped_weight_sum I (reversed_weighted_list Y n w) r := by
  rw [reversed_list_cdf_formula]
  exact Finset.sum_nonneg fun k _ => by split_ifs <;> simp [hw k]

theorem step_function_le_sum {w : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k) (r : ℝ) :
    capped_weight_sum I (reversed_weighted_list Y n w) r ≤ ∑ k, w k := by
  rw [reversed_list_cdf_formula]
  exact Finset.sum_le_sum fun k _ => by split_ifs <;> simp [hw k]

theorem step_function_measurable_step_function_inner_product (w : Fin (n + 1) → ℝ) :
    Measurable fun r => capped_weight_sum I (reversed_weighted_list Y n w) r := by
  simp_rw [reversed_list_cdf_formula]
  exact Finset.measurable_sum _ fun k _ => Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem step_function_product_integrable {w v : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k) (boolean_component_weight : ∀ k, 0 ≤ v k) (L : ℝ) :
    IntegrableOn (fun r => capped_weight_sum I (reversed_weighted_list Y n w) r * capped_weight_sum I (reversed_weighted_list Y n v) r) (Ioc 0 L) := by
  refine Measure.integrableOn_of_bounded (M := (∑ k, w k) * ∑ k, v k) measure_Ioc_lt_top.ne
    ((step_function_measurable_step_function_inner_product w).mul (step_function_measurable_step_function_inner_product v)).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (step_function_nonneg_step_function_inner_product hw r) (step_function_nonneg_step_function_inner_product boolean_component_weight r))]
  exact mul_le_mul (step_function_le_sum hw r) (step_function_le_sum boolean_component_weight r) (step_function_nonneg_step_function_inner_product boolean_component_weight r)
    (Finset.sum_nonneg fun k _ => hw k)

variable (Y n)

def simple_function_from_weights (w : Fin (n + 1) → ℝ) : A.M.F := A.F (iterative_join (reversed_weighted_list Y n w))

variable {Y n}

theorem inner_product_as_integral_step_function_inner_product (hon : ∀ i, (Y i).is_pull_family I) (anti : Antitone Y) {w v : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k)
    (boolean_component_weight : ∀ k, 0 ≤ v k) : inner_product_form (simple_function_from_weights A Y n w) (simple_function_from_weights A Y n v) =
      ∫ r in Ioc 0 (main_entropy_bound_existence I (rescaled_eta I)), capped_weight_sum I (reversed_weighted_list Y n w) r * capped_weight_sum I (reversed_weighted_list Y n v) r :=
  inner_product_integral_formula_step_function_inner_product A (antitone_range_is_chain anti) (reversed_list_satisfies_property hon anti hw) (reversed_list_satisfies_property hon anti boolean_component_weight) (reversed_list_elements_in_range w)
    (reversed_list_elements_in_range v)

theorem inner_product_additive_right (hon : ∀ i, (Y i).is_pull_family I) (anti : Antitone Y) {u w v : Fin (n + 1) → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hw : ∀ k, 0 ≤ w k) (boolean_component_weight : ∀ k, 0 ≤ v k) :
    inner_product_form (simple_function_from_weights A Y n u) (simple_function_from_weights A Y n (w + v)) = inner_product_form (simple_function_from_weights A Y n u) (simple_function_from_weights A Y n w) + inner_product_form (simple_function_from_weights A Y n u) (simple_function_from_weights A Y n v) := by
  have hwv : ∀ k, 0 ≤ (w + v) k := fun k => add_nonneg (hw k) (boolean_component_weight k)
  rw [inner_product_as_integral_step_function_inner_product A hon anti hu hwv, inner_product_as_integral_step_function_inner_product A hon anti hu hw, inner_product_as_integral_step_function_inner_product A hon anti hu boolean_component_weight,
    ← integral_add (step_function_product_integrable hu hw _) (step_function_product_integrable hu boolean_component_weight _)]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
  simp only [step_function_additive, mul_add]

theorem inner_product_homogeneous_right (hon : ∀ i, (Y i).is_pull_family I) (anti : Antitone Y) {u w : Fin (n + 1) → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hw : ∀ k, 0 ≤ w k) (c : ℝ≥0) :
    inner_product_form (simple_function_from_weights A Y n u) (simple_function_from_weights A Y n fun k => c * w k) = c * inner_product_form (simple_function_from_weights A Y n u) (simple_function_from_weights A Y n w) := by
  have h_aeval_eq_submodule : ∀ k, 0 ≤ c * w k := fun k => mul_nonneg c.2 (hw k)
  rw [inner_product_as_integral_step_function_inner_product A hon anti hu h_aeval_eq_submodule, inner_product_as_integral_step_function_inner_product A hon anti hu hw, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
  simp only [step_function_homogeneous]
  ring

theorem nonneg_sieve_error_offset_bounds_3 {X : Type*} [MetricSpace X] [normed_smul_metric_space X] (x : X) : 0 ≤ norm_from_origin x := by
  unfold norm_from_origin; exact dist_nonneg

theorem inner_product_zero_left {X : Type*} [MetricSpace X] [normed_smul_metric_space X] (p : X) : inner_product_form 0 p = 0 := by
  rw [inner_symm_normed_cone_structure, inner_product_with_zero]

theorem exists_compact_containing_staircase (hon : ∀ i, (Y i).is_pull_family I) (anti : Antitone Y) (stab_u_alpha : ∀ i, n ≤ i → Y i = Y n) :
    ∃ 𝒦 : Set A.M.F, convex_hull_like_set 𝒦 ∧ ∀ i, A.F (path_x.F (Y i)) ∈ 𝒦 := by
  have transformed_process_equals_zeta : ∀ {w v : Fin (n + 1) → ℝ}, (∀ k, 0 ≤ w k) → (∀ k, 0 ≤ v k) →
      simple_function_from_weights A Y n w ⊞₂ simple_function_from_weights A Y n v = simple_function_from_weights A Y n (w + v) := by
    intro w v hw boolean_component_weight
    have hwv : ∀ k, 0 ≤ (w + v) k := fun k => add_nonneg (hw k) (boolean_component_weight k)
    have h_additive := inner_product_additive_right A hon anti hwv hw boolean_component_weight
    have h_inner_additive := inner_product_additive_right A hon anti hw hw boolean_component_weight
    have inner_product_additive_right_2 := inner_product_additive_right A hon anti boolean_component_weight hw boolean_component_weight
    have c₁ := inner_symm_normed_cone_structure (simple_function_from_weights A Y n (w + v)) (simple_function_from_weights A Y n w)
    have c₂ := inner_symm_normed_cone_structure (simple_function_from_weights A Y n (w + v)) (simple_function_from_weights A Y n v)
    have c₃ := inner_symm_normed_cone_structure (simple_function_from_weights A Y n v) (simple_function_from_weights A Y n w)
    have hsq : norm_from_origin (simple_function_from_weights A Y n w ⊞₂ simple_function_from_weights A Y n v) ^ 2 =
        inner_product_form (simple_function_from_weights A Y n (w + v)) (simple_function_from_weights A Y n w) + inner_product_form (simple_function_from_weights A Y n (w + v)) (simple_function_from_weights A Y n v) := by
      rw [norm_sq_expansion, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm]
      linarith
    have hn : norm_from_origin (simple_function_from_weights A Y n (w + v)) ^ 2 = norm_from_origin (simple_function_from_weights A Y n w ⊞₂ simple_function_from_weights A Y n v) ^ 2 := by
      rw [← norm_sq_eq_sq_norm, h_additive, hsq]
    exact (op_characterization ((sq_eq_sq₀ (nonneg_sieve_error_offset_bounds_3 _) (nonneg_sieve_error_offset_bounds_3 _)).1 hn).le hsq.le).symm
  refine ⟨{y | ∃ w : Fin (n + 1) → ℝ, (∀ k, 0 ≤ w k) ∧ y = simple_function_from_weights A Y n w}, ⟨?_, ?_, ?_, ?_⟩, fun i => ?_⟩
  · refine ⟨0, fun _ => le_rfl, eq_of_norm_sum_le_inner ?_ ?_⟩
    · rw [inner_product_zero_left, inner_product_zero_left]
    · rw [inner_product_zero_left, inner_product_as_integral_step_function_inner_product A hon anti (w := 0) (v := 0) (fun _ => le_rfl) (fun _ => le_rfl)]
      simp [reversed_list_cdf_formula]
  · rintro a _ ⟨w, hw, rfl⟩
    have haw : ∀ k, 0 ≤ (a : ℝ) * w k := fun k => mul_nonneg a.2 (hw k)
    refine ⟨fun k => a * w k, haw, eq_of_norm_sum_le_inner ?_ ?_⟩
    · rw [inner_smul_left_nnreal, inner_symm_normed_cone_structure, inner_smul_left_nnreal, inner_smul_left_nnreal, inner_product_homogeneous_right A hon anti hw hw a]
    · rw [inner_product_homogeneous_right A hon anti haw hw a, inner_symm_normed_cone_structure, inner_product_homogeneous_right A hon anti hw hw a, inner_smul_left_nnreal,
        inner_product_homogeneous_right A hon anti hw hw a]
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨v, boolean_component_weight, rfl⟩
    exact ⟨w + v, fun k => add_nonneg (hw k) (boolean_component_weight k), transformed_process_equals_zeta hw boolean_component_weight⟩
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨v, boolean_component_weight, rfl⟩ _ ⟨u, hu, rfl⟩
    rw [transformed_process_equals_zeta hw boolean_component_weight]
    exact inner_product_additive_right A hon anti hu hw boolean_component_weight
  · have hj : min i n < n + 1 := Nat.lt_succ_of_le (min_le_right i n)
    set k : Fin (n + 1) := Fin.rev ⟨min i n, hj⟩ with hk
    have reindexed_eq : Y (Fin.rev k : ℕ) = Y i := by
      rw [hk, Fin.rev_rev]
      rcases le_total i n with h | h
      · simp [min_eq_left h]
      · simp only [min_eq_right h]
        exact (stab_u_alpha i h).symm
    have he : ∀ k', 0 ≤ (Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ) k' := fun k' => by
      rw [Pi.single_apply]; split_ifs <;> norm_num
    refine ⟨Pi.single k 1, he, ?_⟩
    have hl : ∀ r, capped_weight_sum I [(Y i, 1)] r = capped_weight_sum I (reversed_weighted_list Y n (Pi.single k 1)) r := by
      intro r
      rw [reversed_list_cdf_formula, Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp), reindexed_eq]
      simp [capped_weight_sum]
    have hg : good_function_structure_probabilistic_independence_bounds I [(Y i, 1)] := ⟨List.pairwise_singleton _ _, by simp [hon i]⟩
    have hm : ∀ p ∈ [(Y i, (1 : ℝ))], p.1 ∈ Set.range Y := by simp
    have hS := antitone_range_is_chain anti
    have hg' := reversed_list_satisfies_property hon anti he
    rw [F_singleton_fold]
    unfold simple_function_from_weights
    apply eq_of_norm_sum_le_inner
    · rw [inner_product_integral_formula_step_function_inner_product A hS hg hg hm hm, inner_product_integral_formula_step_function_inner_product A hS hg hg' hm (reversed_list_elements_in_range _)]
      simp_rw [hl]
    · rw [inner_product_integral_formula_step_function_inner_product A hS hg' hg' (reversed_list_elements_in_range _) (reversed_list_elements_in_range _), inner_product_integral_formula_step_function_inner_product A hS hg hg' hm (reversed_list_elements_in_range _)]
      simp_rw [hl]

end spectral_character_approximation.sieve_equidistribution.step_function_inner_product
