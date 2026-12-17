module
public import Proofs.cone_measure_decomposition
public import Proofs.step_function_approximation_2
public import Proofs.cone_eval_decomposition
public import Proofs.cone_convex_distance_bounds
public import Proofs.cone_integral_bilinear
public import Proofs.cone_membership_construction
public import Proofs.cone_sum_interleaving
public import Proofs.weighted_measure_properties
public import Proofs.cone_sum_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : product_finite_type → ZMod (p ^ n)}

variable {ι : Type} [Fintype ι]


private theorem cone_measure_symmetry (f g : ℕ → ℝ → ℝ≥0) : cross_sum_p_adic p n f g = cross_sum_p_adic p n g f := by
  unfold cross_sum_p_adic
  exact Finset.sum_congr rfl fun i _ => cone_integral_bounds.cone_dist_symm _ _

private theorem cone_measure_linearity {κ : Type} (t : Finset κ) (w : κ → ℝ≥0) (f : κ → ℕ → ℝ → ℝ≥0)
    {δ F g : ℕ → ℝ → ℝ≥0} (hδ : decreasing_truncated_sequence_prop n δ) (hf : ∀ q ∈ t, decreasing_truncated_sequence_prop n (f q)) (hg : decreasing_truncated_sequence_prop n g)
    (hF : ∀ i, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (F i) = ∑ q ∈ t, w q • additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f q i) + additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (g i)) :
    cross_sum_p_adic p n δ F = ∑ q ∈ t, (w q : ℝ) * cross_sum_p_adic p n δ (f q) + cross_sum_p_adic p n δ g := by
  have hi : ∀ i, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (δ i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (F i)) =
      ∑ q ∈ t, (w q : ℝ) * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (δ i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f q i)) +
        inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (δ i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (g i)) := by
    intro i
    rw [hF i, p_functional_additive_in_second_arg (cone_integral_bounds.cone_sum_closure t _ fun q hq => (measurable_weighted_measure_properties.sieve_construction_is_valid (hf q hq) i).smul (w q))
      (measurable_weighted_measure_properties.sieve_construction_is_valid hg i) (measurable_weighted_measure_properties.sieve_construction_is_valid hδ i),
      cone_integral_bounds.cone_integral_finite_linear_combination t w _ (fun q hq => measurable_weighted_measure_properties.sieve_construction_is_valid (hf q hq) i)
        (measurable_weighted_measure_properties.sieve_construction_is_valid hδ i)]
  unfold cross_sum_p_adic
  rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

private theorem cone_measure_pair_decomposition {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
    {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0} (H : cone_integral_bounds.cone_structure_cone_integral_bounds N n a c U ω) {φ : ℕ → ℝ → ℝ≥0}
    (hφ : decreasing_truncated_sequence_prop n φ) (hA : decreasing_truncated_sequence_prop n (cone_upper_bound N a c)) (hC : decreasing_truncated_sequence_prop n (cone_lower_bound_cone_evaluation_decomposition_2 N a c)) :
    cross_sum_p_adic p n (cone_upper_bound N a c) φ + cross_sum_p_adic p n (cone_lower_bound_cone_evaluation_decomposition_2 N a c) φ = ∑ w ∈ N, (cross_sum_p_adic p n (a w) φ + cross_sum_p_adic p n (c w) φ) := by
  have hi : ∀ i, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (φ i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_upper_bound N a c i)) +
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (φ i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_lower_bound_cone_evaluation_decomposition_2 N a c i)) =
        ∑ w ∈ N, (inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (φ i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a w i)) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (φ i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c w i))) := by
    intro i
    have e1 : ∑ w ∈ N, (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a w i) + additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c w i)) =
        ∑ w ∈ N, (1 : ℝ≥0) • (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a w i) + additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c w i)) := by simp
    rw [← p_functional_additive_in_second_arg (measurable_weighted_measure_properties.sieve_construction_is_valid hA i) (measurable_weighted_measure_properties.sieve_construction_is_valid hC i) (measurable_weighted_measure_properties.sieve_construction_is_valid hφ i),
      cone_integral_bounds.cone_eval_pair_sum_identity H i, e1,
      cone_integral_bounds.cone_integral_finite_linear_combination N _ _ (fun w _ => (measurable_weighted_measure_properties.sieve_construction_is_valid (H.ha w) i).add
        (measurable_weighted_measure_properties.sieve_construction_is_valid (H.hc w) i)) (measurable_weighted_measure_properties.sieve_construction_is_valid hφ i)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [NNReal.coe_one, one_mul, p_functional_additive_in_second_arg (measurable_weighted_measure_properties.sieve_construction_is_valid (H.ha w) i) (measurable_weighted_measure_properties.sieve_construction_is_valid (H.hc w) i)
      (measurable_weighted_measure_properties.sieve_construction_is_valid hφ i)]
  have rhs : ∑ w ∈ N, (cross_sum_p_adic p n (a w) φ + cross_sum_p_adic p n (c w) φ) = ∑ w ∈ N, (cross_sum_p_adic p n φ (a w) + cross_sum_p_adic p n φ (c w)) :=
    Finset.sum_congr rfl fun w _ => by rw [cone_measure_symmetry (a w), cone_measure_symmetry (c w)]
  rw [rhs, cone_measure_symmetry (cone_upper_bound N a c), cone_measure_symmetry (cone_lower_bound_cone_evaluation_decomposition_2 N a c)]
  unfold cross_sum_p_adic
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hi i, Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_add_distrib

theorem cone_main_existence_bound_cone_evaluation_decomposition_2 (hW : prime_interval_and_condition_prop) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, decreasing_truncated_sequence_prop n (a v))
    (hc : ∀ v, decreasing_truncated_sequence_prop n (c v)) (hac : ∀ v i, ∀ μ ∈ open_interval_one_to_p p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (hk : 3 ≤ N.card) (hE : uniform_random_variable (shifted_pair E₁ E₂)) {U : ι → Set ℝ} (h_chi_mul : ∀ i, MeasurableSet (U i))
    (pairwise_disjoint_x : Pairwise (Function.onFun Disjoint U)) (hUc : ⋃ i, U i = open_interval_one_to_p p)
    (hconst : ∀ v ∈ N, ∀ m i, ∃ ω : ℝ≥0, ∀ μ ∈ U i, a v m μ - c v m μ = ω * μ.toNNReal)
    {Δ : Type} {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Indep (shifted_pair E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, stabilizer_of_coloring Z (y v)) :
    ∃ (γ : ℕ → ι → ℝ≥0) (φ : ℕ → ℝ → ℝ≥0), (∀ m, n ≤ m → γ m = 0) ∧ decreasing_truncated_sequence_prop n φ ∧
      (∀ m, ∀ μ ∈ open_interval_one_to_p p, (1 - 2 * (N.card : ℝ≥0)⁻¹) * cone_weighted_sum_def U γ m μ = cone_defect_term N (a - c) m μ ∧
        cone_cumulative_sum_def n U γ φ m μ + (N.card : ℝ≥0)⁻¹ * cone_weighted_sum_def U γ m μ = cone_lower_bound_cone_evaluation_decomposition_2 N a c m μ) ∧
      (cone_measure_def S n N U γ φ E₁ E₂ ⊞₂ cone_element_from_finset N y).martingale_integrable ∧
      (∀ s : OnePoint (ZMod p), (cone_measure_def S n N U γ φ E₁ E₂ ⊞₂ cone_element_from_finset N y).support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s) =
        cone_construction_cone_evaluation_decomposition_2 S n (cone_upper_bound N a c) (cone_lower_bound_cone_evaluation_decomposition_2 N a c) E₁ E₂ s ⊞₂ fibonacci_map_zmod_p p N y s) ∧
      ∀ s : OnePoint (ZMod p), norm_from_origin (cone_construction_cone_evaluation_decomposition_2 S n (cone_upper_bound N a c) (cone_lower_bound_cone_evaluation_decomposition_2 N a c) E₁ E₂ s ⊞₂ fibonacci_map_zmod_p p N y s) ^ 2 ≤
        (∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) * martingale_type_via_monotone_linear_growth.divisibility_relation (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (c (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) E₁ E₂
          (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) ⊞₂ y (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (cone_normalized_average S n N (U q.2) q.1 E₁ E₂)) +
          martingale_type_via_monotone_linear_growth.divisibility_relation (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (c (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) E₁ E₂
          (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) ⊞₂ y (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) (cone_construction_cone_evaluation_decomposition_2 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) +
          martingale_type_via_monotone_linear_growth.divisibility_relation (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (c (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) E₁ E₂
          (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) ⊞₂ y (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (cone_element_from_finset N y) := by
  classical
  obtain ⟨ω, hω⟩ : ∃ ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0,
      ∀ v ∈ N, ∀ m i, ∀ μ ∈ U i, a v m μ - c v m μ = ω v m i * μ.toNNReal := by
    refine ⟨fun v m i => if h : v ∈ N then Classical.choose (hconst v h m i) else 0, ?_⟩
    intro v boolean_component_weight m i μ hμ
    simp only [boolean_component_weight, ↓reduceDIte]
    exact Classical.choose_spec (hconst v boolean_component_weight m i) μ hμ
  have H : cone_integral_bounds.cone_structure_cone_integral_bounds N n a c U ω := ⟨hW, ha, hc, hac, hk, pairwise_disjoint_x, hUc, hω⟩
  set γ := cone_integral_bounds.cone_normalized_defect N n ω with h_gcd_def
  set φ := cone_integral_bounds.cone_corrected_weight N n a c U γ with phi_def
  have hγ : ∀ m, n ≤ m → γ m = 0 := by
    intro m hm
    funext i
    simp [h_gcd_def, cone_integral_bounds.cone_normalized_defect, not_lt.2 hm]
  have hφ : decreasing_truncated_sequence_prop n φ := cone_integral_bounds.cone_convexity_condition H h_chi_mul
  have hUI : ∀ i, U i ⊆ open_interval_one_to_p p := fun i => hUc ▸ Set.subset_iUnion U i
  obtain ⟨hsfin, -, h_cone_bound, -⟩ := cone_main_existence_and_bound S hW hk hE h_chi_mul pairwise_disjoint_x hUI γ hγ hφ
  have hA := cone_upper_sum_in_cone (N := N) hW ha hc hac
  have hC := cone_lower_sum_in_cone (N := N) hW ha hc hac
  have hCA : ∀ i, ∀ μ ∈ open_interval_one_to_p p, cone_lower_bound_cone_evaluation_decomposition_2 N a c i μ ≤ cone_upper_bound N a c i μ := fun i μ hμ =>
    (cone_upper_lower_interleave (N := N) hW ha hc hac i μ hμ).1
  have epsilon_minus_one_mem : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N.card))
  have h_one_le_pow_2 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have h_witt_vector_def : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := by
    rw [le_tsub_iff_right epsilon_minus_one_mem, ← NNReal.coe_le_coe]
    push_cast
    have : (N.card : ℝ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) h_one_le_pow_2
    linarith
  have h_m_ne_zero_2 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), q.1 < n :=
    fun q hq => Finset.mem_range.1 (Finset.mem_product.1 hq).1
  have hoff : ∀ m μ, μ ∉ open_interval_one_to_p p → cone_weighted_sum_def U γ m μ = 0 := by
    intro m μ hμ
    unfold cone_weighted_sum_def
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := congrFun (step_function_approximation.closure_of_indicator (hUI i)) μ
    rw [← h]
    simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]
  have phi_exists : ∀ j μ, μ ∉ open_interval_one_to_p p → φ j μ = 0 := by
    intro j μ hμ
    simp [phi_def, cone_integral_bounds.cone_corrected_weight, cone_lower_bound_cone_evaluation_decomposition_2, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]
  have h_complexity_eq : (fun m μ => cone_cumulative_sum_def n U γ φ m μ + (N.card : ℝ≥0)⁻¹ * cone_weighted_sum_def U γ m μ) = cone_lower_bound_cone_evaluation_decomposition_2 N a c := by
    funext m μ
    by_cases hμ : μ ∈ open_interval_one_to_p p
    · exact cone_integral_bounds.cone_decomposition_cone_integral_bounds H hμ m
    · simp [cone_cumulative_sum_def, hoff _ _ hμ, phi_exists _ _ hμ, cone_lower_bound_cone_evaluation_decomposition_2, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]
  have h_a_2 : (fun m μ => cone_cumulative_sum_def n U γ φ m μ + cone_weighted_sum_def U γ m μ - (N.card : ℝ≥0)⁻¹ * cone_weighted_sum_def U γ m μ) =
      cone_upper_bound N a c := by
    funext m μ
    by_cases hμ : μ ∈ open_interval_one_to_p p
    · have hle : (N.card : ℝ≥0)⁻¹ * cone_weighted_sum_def U γ m μ ≤ cone_cumulative_sum_def n U γ φ m μ + cone_weighted_sum_def U γ m μ :=
        (mul_le_of_le_one_left (by positivity) epsilon_minus_one_mem).trans le_add_self
      have e1 := congrArg (fun x : ℝ≥0 => (x : ℝ)) (cone_integral_bounds.cone_scaling_identity_cone_integral_bounds H m hμ)
      have e2 := congrArg (fun x : ℝ≥0 => (x : ℝ)) (cone_integral_bounds.cone_decomposition_cone_integral_bounds H hμ m)
      simp only [NNReal.coe_mul, NNReal.coe_add, cone_integral_bounds.one_minus_two_over_card_cast N hk, NNReal.coe_inv,
        NNReal.coe_natCast] at e1 e2
      rw [cone_integral_bounds.lower_bound_formula H m hμ] at e2
      apply NNReal.eq
      rw [NNReal.coe_sub hle, cone_integral_bounds.upper_bound_formula H m hμ]
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast]
      linear_combination e2 + e1
    · simp [cone_cumulative_sum_def, hoff _ _ hμ, phi_exists _ _ hμ, cone_upper_bound, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]
  have hT : ∀ s : OnePoint (ZMod p), (cone_measure_def S n N U γ φ E₁ E₂).support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s) =
      cone_construction_cone_evaluation_decomposition_2 S n (cone_upper_bound N a c) (cone_lower_bound_cone_evaluation_decomposition_2 N a c) E₁ E₂ s := by
    intro s
    rw [h_cone_bound s, h_a_2, h_complexity_eq]
  have h_height_bound_3 : ∀ s, stabilizer_of_coloring Z (fibonacci_map_zmod_p p N y s) := fun s => by
    refine norm_interpolation_bounds.interpolation_preserves_vanishing (fun v boolean_component_weight => ?_) _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 boolean_component_weight
    simpa only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point] using hy w hw
  have h_x_eq_four_y_sq : ∀ {b e : ℕ → ℝ → ℝ≥0}, decreasing_truncated_sequence_prop n b → decreasing_truncated_sequence_prop n e → ∀ (t : OnePoint (ZMod p)) (x : W.M.F),
      stabilizer_of_coloring Z x → inner_product_form (cone_construction_cone_evaluation_decomposition_2 S n b e E₁ E₂ t) x = 0 := fun hb he t x hx =>
    inner_indep_families_zero one_point_weighted_sum_probabilistic_independence_bounds (cone_integral_bounds.cone_pair_satisfies_condition S hb he hE t) (cone_integral_insert_and_membership.stabilizer_of_coloring.cone_combined_membership S hb he hE t) hx
  have h_nilpotent_3 : ∀ s : OnePoint (ZMod p), inner_product_form ((cone_measure_def S n N U γ φ E₁ E₂).support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s))
      ((cone_element_from_finset N y).support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s)) ≤ inner_product_form (cone_measure_def S n N U γ φ E₁ E₂) (cone_element_from_finset N y) := by
    intro s
    rw [hT s, cone_max_via_embedding, h_x_eq_four_y_sq hA hC s _ (h_height_bound_3 s), inner_symm_normed_cone_structure]
    have hpc : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
        0 ≤ inner_product_form (γ q.1 q.2 • cone_normalized_average S n N (U q.2) q.1 E₁ E₂) (cone_element_from_finset N y) := by
      intro q hq
      rw [inner_symm_normed_cone_structure, inner_smul_right_normed_cone_structure, cone_normalized_average, inner_smul_right_normed_cone_structure]
      refine mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (NNReal.coe_nonneg _) ?_)
      refine le_trans (le_of_eq ?_) (cone_sum_distance_inequality N y _)
      refine (Finset.sum_eq_zero fun v boolean_component_weight => Finset.sum_eq_zero fun w _ => ?_).symm
      rw [inner_symm_normed_cone_structure]
      exact h_x_eq_four_y_sq (step_function_approximation.cone_unit_satisfies (h_chi_mul q.2) (hUI q.2) (h_m_ne_zero_2 q hq))
        (step_function_approximation.cone_unit_satisfies (h_chi_mul q.2) (hUI q.2) (h_m_ne_zero_2 q hq).le) w _ (hy v boolean_component_weight)
    have hcc : 0 ≤ inner_product_form (cone_element_from_finset N y) (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) (cone_construction_cone_evaluation_decomposition_2 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) := by
      rw [inner_symm_normed_cone_structure]
      refine le_trans (le_of_eq ?_) (cone_sum_bound_via_projection N y _)
      refine (Finset.sum_eq_zero fun w hw => ?_).symm
      rw [inner_symm_normed_cone_structure]
      exact h_x_eq_four_y_sq hφ hφ _ _ (hy w hw)
    have height_product_bound_height_invariance_and_dependence := cone_integral_bounds.norm_finset_sum_lower_bound (Finset.range n ×ˢ Finset.univ)
      (fun q : ℕ × ι => γ q.1 q.2 • cone_normalized_average S n N (U q.2) q.1 E₁ E₂) (cone_element_from_finset N y)
    unfold cone_measure_def
    refine le_trans (add_nonneg ?_ hcc) (additive_pairing _ _ _)
    rw [inner_symm_normed_cone_structure]
    exact (Finset.sum_nonneg hpc).trans height_product_bound_height_invariance_and_dependence
  refine ⟨γ, φ, hγ, hφ, fun m μ hμ => ⟨cone_integral_bounds.cone_scaling_identity_cone_integral_bounds H m hμ, cone_integral_bounds.cone_decomposition_cone_integral_bounds H hμ m⟩,
    hsfin.box (cone_map_composition_cone_evaluation_decomposition N y).fin, fun s => ?_, fun s => ?_⟩
  · rw [martingale_type_via_monotone_linear_growth.map_add_under_bound _ _ _ (h_nilpotent_3 s), hT s, cone_max_via_embedding]
  have hn : norm_from_origin (cone_construction_cone_evaluation_decomposition_2 S n (cone_upper_bound N a c) (cone_lower_bound_cone_evaluation_decomposition_2 N a c) E₁ E₂ s ⊞₂ fibonacci_map_zmod_p p N y s) ^ 2 =
      norm_from_origin (cone_construction_cone_evaluation_decomposition_2 S n (cone_upper_bound N a c) (cone_lower_bound_cone_evaluation_decomposition_2 N a c) E₁ E₂ s) ^ 2 + norm_from_origin (fibonacci_map_zmod_p p N y s) ^ 2 :=
    cone_integral_bounds.pythagorean_addition_for_independent one_point_weighted_sum_probabilistic_independence_bounds (cone_integral_bounds.cone_pair_satisfies_condition S hA hC hE s)
      (cone_integral_insert_and_membership.stabilizer_of_coloring.cone_combined_membership S hA hC hE s) (h_height_bound_3 s)
  have h_indep_family_2 : norm_from_origin (cone_construction_cone_evaluation_decomposition_2 S n (cone_upper_bound N a c) (cone_lower_bound_cone_evaluation_decomposition_2 N a c) E₁ E₂ s) ^ 2 =
      cross_sum_p_adic p n (cone_upper_bound N a c) (cone_upper_bound N a c) + cross_sum_p_adic p n (cone_lower_bound_cone_evaluation_decomposition_2 N a c) (cone_lower_bound_cone_evaluation_decomposition_2 N a c) := by
    rw [← norm_sq_eq_sq_norm]
    exact cross_entropy_additivity_same_point S hA hA hC hC hCA hCA hE s
  have theta_in_nonunits : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), decreasing_truncated_sequence_prop n (cone_split_complement (U q.2) q.1 (N.card : ℝ≥0)⁻¹) :=
    fun q hq => step_function_approximation.admissible_approximation (h_chi_mul q.2) (hUI q.2) (h_m_ne_zero_2 q hq)
  have h_one_le_prod_2 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), decreasing_truncated_sequence_prop n (cone_split_remainder (U q.2) q.1 (N.card : ℝ≥0)⁻¹) :=
    fun q hq => step_function_approximation.admissible_refined_approximation (h_chi_mul q.2) (hUI q.2) (h_m_ne_zero_2 q hq) epsilon_minus_one_mem
  have h_finite_set_3 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (γ q.1 q.2 : ℝ) * (cross_sum_p_adic p n (cone_upper_bound N a c) (cone_split_complement (U q.2) q.1 (N.card : ℝ≥0)⁻¹) +
        cross_sum_p_adic p n (cone_lower_bound_cone_evaluation_decomposition_2 N a c) (cone_split_remainder (U q.2) q.1 (N.card : ℝ≥0)⁻¹)) ≤
      (γ q.1 q.2 : ℝ) * martingale_type_via_monotone_linear_growth.divisibility_relation (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (c (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) E₁ E₂
          (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) ⊞₂ y (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (cone_normalized_average S n N (U q.2) q.1 E₁ E₂) := by
    intro q hq
    by_cases h0 : γ q.1 q.2 = 0
    · simp [h0]
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    rw [← cross_entropy_additivity_same_point S hA (theta_in_nonunits q hq) hC (h_one_le_prod_2 q hq) hCA (fun i μ _ => step_function_approximation.refined_approx_le_approx h_witt_vector_def i μ) hE s]
    refine cone_independent_family_bound S hW (h_chi_mul q.2) (hUI q.2) (h_m_ne_zero_2 q hq) hk hE ha hc hac (fun v => ω v q.1 q.2)
      (fun v boolean_component_weight μ hμ => hω v boolean_component_weight q.1 q.2 μ hμ) ?_ one_point_weighted_sum_probabilistic_independence_bounds hy s
    intro μ hμ
    have hμ0 : 0 < μ := lt_trans one_pos (cone_integral_bounds.measure_gt_one hW (hUI q.2 hμ))
    rw [cone_integral_bounds.cone_weight_identity N hω q.1 q.2 hμ0 hμ]
    have hg : cone_integral_bounds.cone_defect_function N ω q.1 q.2 ≠ 0 := by
      intro hg0
      apply h0
      simp only [h_gcd_def, cone_integral_bounds.cone_normalized_defect, hg0, zero_div, ite_self]
    exact mul_pos (pos_iff_ne_zero.2 hg) (Real.toNNReal_pos.2 hμ0)
  have hsum := Finset.sum_le_sum h_finite_set_3
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  have hdc_2 : ∑ w ∈ N, (cross_sum_p_adic p n (a w) φ + cross_sum_p_adic p n (c w) φ) ≤ martingale_type_via_monotone_linear_growth.divisibility_relation (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (c (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) E₁ E₂
          (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) ⊞₂ y (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v))
      (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) (cone_construction_cone_evaluation_decomposition_2 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) := by
    rw [martingale_type_via_monotone_linear_growth.energy_of_embedded, Finset.sum_map]
    simp only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point]
    refine Finset.sum_le_sum fun w hw => ?_
    rw [inner_symm_normed_cone_structure, ← cone_image_diagonal_constancy S hφ hE w]
    refine le_trans (le_of_eq ?_) (additive_pairing _ _ _)
    rw [inner_symm_normed_cone_structure (cone_construction_cone_evaluation_decomposition_2 S n φ φ E₁ E₂ w), cross_entropy_additivity_same_point S (ha w) hφ (hc w) hφ (fun i μ hμ => (hac w i μ hμ).1)
      (fun _ _ _ => le_rfl) hE w, h_x_eq_four_y_sq hφ hφ w _ (hy w hw), add_zero]
  have h_d_eq_eval : norm_from_origin (fibonacci_map_zmod_p p N y s) ^ 2 ≤ martingale_type_via_monotone_linear_growth.divisibility_relation (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (c (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) E₁ E₂
          (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) ⊞₂ y (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (cone_element_from_finset N y) := by
    have h1 : norm_from_origin (cone_element_from_finset N y) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, inner_product_form (y w) (cone_construction_cone_evaluation_decomposition_2 S n (a v) (c v) E₁ E₂ v) ≤
        martingale_type_via_monotone_linear_growth.divisibility_relation (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v => y (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) ⊞₂
          cone_construction_cone_evaluation_decomposition_2 S n (a (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (c (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) E₁ E₂
            (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (cone_element_from_finset N y) :=
      cone_squared_plus_double_sum_bound N y fun w => cone_construction_cone_evaluation_decomposition_2 S n (a w) (c w) E₁ E₂ w
    have h0 : ∑ v ∈ N, ∑ w ∈ N, inner_product_form (y w) (cone_construction_cone_evaluation_decomposition_2 S n (a v) (c v) E₁ E₂ v) = 0 :=
      Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w hw => by
        rw [inner_symm_normed_cone_structure]
        exact h_x_eq_four_y_sq (ha v) (hc v) v _ (hy w hw)
    have almost_every : (fun v => y (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) ⊞₂
          cone_construction_cone_evaluation_decomposition_2 S n (a (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (c (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) E₁ E₂
            (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) = (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (c (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) E₁ E₂
          (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) ⊞₂ y (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) := funext fun v => op_commutativity _ _
    have h_red : norm_from_origin (fibonacci_map_zmod_p p N y s) = norm_from_origin (cone_element_from_finset N y) := by rw [← cone_max_via_embedding N y s, martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3]
    rw [almost_every, h0, add_zero, ← h_red] at h1
    exact h1
  have h_cone_measure_linearity := cone_measure_linearity (Finset.range n ×ˢ Finset.univ) (fun q => γ q.1 q.2)
    (fun q => cone_split_complement (U q.2) q.1 (N.card : ℝ≥0)⁻¹) hA theta_in_nonunits hφ (fun i => cone_integral_bounds.cone_eval_recursive_step_a H i)
  have h_complexity_le_iter := cone_measure_linearity (Finset.range n ×ˢ Finset.univ) (fun q => γ q.1 q.2)
    (fun q => cone_split_remainder (U q.2) q.1 (N.card : ℝ≥0)⁻¹) hC h_one_le_prod_2 hφ (fun i => cone_integral_bounds.cone_eval_recursive_step_b H i)
  beta_reduce at h_cone_measure_linearity h_complexity_le_iter
  have h_cone_measure_decomp := cone_measure_pair_decomposition H hφ hA hC
  rw [hn, h_indep_family_2]
  linarith

end additive_combinatorics_sieve.Cone
