module

public import Proofs.modular_form_convolution_2
public import Proofs.cone_defect_measurable
public import Proofs.cone_eval_mod_p
public import Proofs.cone_support_smoothness
public import Proofs.measurable_indicator_sets
public import Proofs.foldr_sum_distributes
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.group_action_independence
public import Proofs.uniform_random_var_equiv
public import Proofs.independent_family_props
public import Proofs.good_regime_eventual_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions.cone_foldr_summability

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds spectral_character_approximation.lattice_approximation_constructions

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

private theorem summability_closed_under_addition {a b : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a) (hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n b) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (a + b) := by
  obtain ⟨ham, ⟨galois_orbit_integer_forms, h_sq_eq⟩, integrality_from_condition, hza⟩ := ha
  obtain ⟨main_result_assembled_ultrametric_germ_davenport, ⟨q_expansion_image_ball, h_extra_bound_3⟩, hmb, hzb⟩ := hb
  refine ⟨fun m => (ham m).add (main_result_assembled_ultrametric_germ_davenport m), ⟨galois_orbit_integer_forms + q_expansion_image_ball, fun m μ => add_le_add (h_sq_eq m μ) (h_extra_bound_3 m μ)⟩,
    fun m μ => add_le_add (integrality_from_condition m μ) (hmb m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, hza m hm, hzb m hm, add_zero]

private theorem zero_is_summable : all_satisfy_predicate n (0 : mono_data r) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem list_map_sum_summable {κ : Type} (l : List κ) (m : κ → mono_data r) (hm : ∀ k, all_satisfy_predicate n (m k)) :
    all_satisfy_predicate n (l.map m).sum := by
  induction l with
  | nil => exact zero_is_summable
  | cons k l ih => exact fun i => summability_closed_under_addition (hm k i) (ih i)

private theorem eval_zero_is_zero_cone_foldr_summability {Z' : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (hZ' : uniform_random_variable Z') (v : option_int_type) :
    cone_family_by_option_int S n (0 : mono_data r) Z' v = 0 := by
  have h0 : (0 : mono_data r) = (0 : ℝ≥0) • (0 : mono_data r) := (_root_.zero_smul ℝ≥0 (0 : mono_data r)).symm
  rw [h0, linear_in_first_arg S zero_is_summable 0 hZ' v, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]

private theorem eval_sum_decomposition_cone_foldr_summability {Z' : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (hZ' : uniform_random_variable Z') {κ : Type}
    (l : List κ) (m : κ → mono_data r) (hm : ∀ k, all_satisfy_predicate n (m k)) (hc : ∀ k i, m k i = m k 0) (v : option_int_type)
    (u : κ → option_int_type) :
    cone_family_by_option_int S n (l.map m).sum Z' v = (l.map fun k => cone_family_by_option_int S n (m k) Z' (u k)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simpa using eval_zero_is_zero_cone_foldr_summability S hZ' v
  | cons k l ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    rw [cone_eval_additive S (hm k) (list_map_sum_summable l m hm) hZ' v, ih, cone_eval_constant_poly S (hm k) (hc k) hZ' v,
      cone_eval_constant_poly S (hm k) (hc k) hZ' (u k)]

private theorem membership_monotone_in_interval {Z' : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} {I J : Set ℝ} (hIJ : I ⊆ J)
    {x : W.M.F} (hx : modal_closure_inductive (solution_set_definition S n Z' I) x) : modal_closure_inductive (solution_set_definition S n Z' J) x := by
  induction hx with
  | pt h =>
    obtain ⟨t, v, ht, hI, rfl⟩ := h
    exact modal_closure_inductive.pt ⟨t, v, ht, fun i j μ hμ => hI i j μ fun h => hμ (hIJ h), rfl⟩
  | box _ _ ihx ihy => exact modal_closure_inductive.box ihx ihy

private theorem foldr_preserves_interval_membership {Z' : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (hZ' : uniform_random_variable Z') {I : Set ℝ}
    (l : List W.M.F) (hl : ∀ x ∈ l, modal_closure_inductive (solution_set_definition S n Z' I) x) :
    modal_closure_inductive (solution_set_definition S n Z' I) (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact modal_closure_inductive.pt ⟨0, none, zero_is_summable, fun _ _ _ _ => rfl, (eval_zero_is_zero_cone_foldr_summability S hZ' none).symm⟩
  | cons x l ih =>
    exact modal_closure_inductive.box (hl x List.mem_cons_self) (ih fun y hy => hl y (List.mem_cons_of_mem x hy))

private theorem foldr_preserves_predicate {Γ : Type} {Z' : product_finite_type → Γ} (l : List W.M.F) (hl : ∀ x ∈ l, stabilizer_of_coloring Z' x) :
    stabilizer_of_coloring Z' (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds Z'
  | cons x l ih =>
    exact weighted_triple_approximation.indep_add_mem (hl x List.mem_cons_self) (ih fun y hy => hl y (List.mem_cons_of_mem x hy))

private theorem disjoint_level_sets (a : ℝ) (B : Set ℝ) {e e' : ℕ} (kernel_nonzero_2 : e ≠ e') :
    Disjoint (exceptional_mu_set a B e) (exceptional_mu_set a B e') := by
  rw [Set.disjoint_left]
  intro μ h h'
  have h1 : |a - e * μ| < μ / 3 := h.2
  have h2 : |a - e' * μ| < μ / 3 := h'.2
  obtain ⟨h1l, h1r⟩ := abs_lt.mp h1
  obtain ⟨h_pow_ne_zero, radius_bound_2⟩ := abs_lt.mp h2
  have hμ : 0 < μ := by linarith
  rcases Nat.lt_or_gt_of_ne kernel_nonzero_2 with hl | hl
  · have hc : (e : ℝ) + 1 ≤ e' := by exact_mod_cast hl
    have := mul_le_mul_of_nonneg_right hc hμ.le
    linarith
  · have hc : (e' : ℝ) + 1 ≤ e := by exact_mod_cast hl
    have := mul_le_mul_of_nonneg_right hc hμ.le
    linarith

theorem eval_sum_expansion (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (L : tensor_parameter_structure p n) {B : Set ℝ} (hB : measurable_set_condition_lattice_approximation_constructions L B)
    {involution_properties : mono_data r} (m_eq_n_mul_two_t : all_satisfy_predicate n involution_properties) (combined_geometry_hyp : ∀ i j μ, μ ∉ large_mu_set L.a → involution_properties i j μ = involution_properties 0 j μ)
    {Z₁ : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (h_proper_analytic_50 : uniform_random_variable fun ω => (Z ω, Z₁ ω)) (s : option_int_type) (u : ℕ → option_int_type) :
    mf_triple_convolution S L B Z s u ⊞₂ cone_family_by_option_int S n involution_properties Z₁ s =
      ((cone_family_by_option_int S n (tensor_entry_construction r L.a L.b L.c) Z s ⊞₂ cone_family_by_option_int S n (indicator_restrict_matrix (large_mu_set L.a) involution_properties) Z₁ s) ⊞₂
          span_of_finset_pairwise (odd_range_filter L.a L.lo) (fun e => cone_family_by_option_int S n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) Z (u e) ⊞₂
            cone_family_by_option_int S n (indicator_restrict_matrix (exceptional_mu_set L.a B e) involution_properties) Z₁ (u e))) ⊞₂
        (cone_family_by_option_int S n (complement_indicator_function r L.a L.lo L.b L.c B) Z s ⊞₂ cone_family_by_option_int S n (indicator_restrict_matrix (complement_union_sets L.a L.lo B) involution_properties) Z₁ s) := by
  classical
  have b_le_approximation : MeasurableSet B := hB.1
  have finite_reindex_prop : uniform_random_variable Z₁ := h_proper_analytic_50.snd
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := h_proper_analytic_50.fst_2
  have hI : Indep Z₁ Z := (uniform_random_variable.indep_2 h_proper_analytic_50).symm
  set E := odd_range_filter L.a L.lo with hE
  have h_chi_mul : MeasurableSet (⋃ e ∈ E, exceptional_mu_set L.a B e) :=
    Finset.measurableSet_biUnion _ fun e _ => measurable_set_transform b_le_approximation e
  have h_log_height_bound_3 : MeasurableSet (large_mu_set L.a) := is_measurable_cone_foldr_summability_2 _
  have quadratic_fourier_bound : MeasurableSet (complement_union_sets L.a L.lo B) := complement_union_sets_measurable b_le_approximation
  have h_sub_map_le_sub : Disjoint (large_mu_set L.a) (⋃ e ∈ E, exceptional_mu_set L.a B e) := by
    rw [Set.disjoint_left]
    intro μ h1 h2
    simp only [Set.mem_iUnion] at h2
    obtain ⟨e, _, he⟩ := h2
    exact he.1.2 h1
  have h_last_10 : all_satisfy_predicate n (indicator_restrict_matrix (large_mu_set L.a) involution_properties) := indicator_preserves_property h_log_height_bound_3 m_eq_n_mul_two_t
  have hMU : all_satisfy_predicate n (indicator_restrict_matrix (⋃ e ∈ E, exceptional_mu_set L.a B e) involution_properties) := indicator_preserves_property h_chi_mul m_eq_n_mul_two_t
  have norm_sum_eq_m : ∀ e, all_satisfy_predicate n (indicator_restrict_matrix (exceptional_mu_set L.a B e) involution_properties) := fun e => indicator_preserves_property (measurable_set_transform b_le_approximation e) m_eq_n_mul_two_t
  have hMr : all_satisfy_predicate n (indicator_restrict_matrix (complement_union_sets L.a L.lo B) involution_properties) := indicator_preserves_property quadratic_fourier_bound m_eq_n_mul_two_t
  have h_all_satisfy_predicate : all_satisfy_predicate n (indicator_restrict_matrix (large_mu_set L.a) involution_properties + indicator_restrict_matrix (⋃ e ∈ E, exceptional_mu_set L.a B e) involution_properties) :=
    fun i => summability_closed_under_addition (h_last_10 i) (hMU i)
  have indicator_eq_zero_x : ∀ e (i : Fin (r + 1)), indicator_restrict_matrix (exceptional_mu_set L.a B e) involution_properties i = indicator_restrict_matrix (exceptional_mu_set L.a B e) involution_properties 0 := by
    intro e i
    funext j μ
    simp only [indicator_restrict_matrix]
    by_cases h : μ ∈ exceptional_mu_set L.a B e
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      exact combined_geometry_hyp i j μ h.1.2
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  have valuation_bound_estimate_discriminant_solution_decomposition : involution_properties = indicator_restrict_matrix (large_mu_set L.a) involution_properties + indicator_restrict_matrix (⋃ e ∈ E, exceptional_mu_set L.a B e) involution_properties + indicator_restrict_matrix (complement_union_sets L.a L.lo B) involution_properties := by
    funext i j μ
    simp only [Pi.add_apply, indicator_restrict_matrix]
    show involution_properties i j μ = (large_mu_set L.a).indicator (involution_properties i j) μ + (⋃ e ∈ E, exceptional_mu_set L.a B e).indicator (involution_properties i j) μ +
      (large_mu_set L.a ∪ ⋃ e ∈ E, exceptional_mu_set L.a B e)ᶜ.indicator (involution_properties i j) μ
    by_cases h1 : μ ∈ large_mu_set L.a
    · have h2 : μ ∉ ⋃ e ∈ E, exceptional_mu_set L.a B e := fun h => Set.disjoint_left.mp h_sub_map_le_sub h1 h
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
        Set.indicator_of_notMem (show μ ∉ (large_mu_set L.a ∪ ⋃ e ∈ E, exceptional_mu_set L.a B e)ᶜ from fun h => h (Or.inl h1)),
        add_zero, add_zero]
    · by_cases h2 : μ ∈ ⋃ e ∈ E, exceptional_mu_set L.a B e
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          Set.indicator_of_notMem (show μ ∉ (large_mu_set L.a ∪ ⋃ e ∈ E, exceptional_mu_set L.a B e)ᶜ from fun h => h (Or.inr h2)),
          zero_add, add_zero]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_mem (show μ ∈ (large_mu_set L.a ∪ ⋃ e ∈ E, exceptional_mu_set L.a B e)ᶜ from fun h => h.elim h1 h2),
          zero_add, zero_add]
  have abs_norm_sum_le : indicator_restrict_matrix (⋃ e ∈ E, exceptional_mu_set L.a B e) involution_properties = (E.toList.map fun e => indicator_restrict_matrix (exceptional_mu_set L.a B e) involution_properties).sum := by
    funext i j μ
    rw [Finset.sum_map_toList]
    simp only [Finset.sum_apply, indicator_restrict_matrix]
    exact Finset.indicator_biUnion_apply E (fun e => exceptional_mu_set L.a B e)
      (fun e _ e' _ kernel_nonzero_2 => disjoint_level_sets L.a B kernel_nonzero_2) μ
  have hM : cone_family_by_option_int S n involution_properties Z₁ s = (cone_family_by_option_int S n (indicator_restrict_matrix (large_mu_set L.a) involution_properties) Z₁ s ⊞₂
      cone_family_by_option_int S n (indicator_restrict_matrix (⋃ e ∈ E, exceptional_mu_set L.a B e) involution_properties) Z₁ s) ⊞₂ cone_family_by_option_int S n (indicator_restrict_matrix (complement_union_sets L.a L.lo B) involution_properties) Z₁ s := by
    calc cone_family_by_option_int S n involution_properties Z₁ s
        = cone_family_by_option_int S n (indicator_restrict_matrix (large_mu_set L.a) involution_properties + indicator_restrict_matrix (⋃ e ∈ E, exceptional_mu_set L.a B e) involution_properties + indicator_restrict_matrix (complement_union_sets L.a L.lo B) involution_properties) Z₁ s :=
          congrArg (fun t : mono_data r => cone_family_by_option_int S n t Z₁ s) valuation_bound_estimate_discriminant_solution_decomposition
      _ = _ := by rw [cone_eval_additive S h_all_satisfy_predicate hMr finite_reindex_prop s, cone_eval_additive S h_last_10 hMU finite_reindex_prop s]
  have h_cone_family_decomp : cone_family_by_option_int S n (indicator_restrict_matrix (large_mu_set L.a) involution_properties) Z₁ s ⊞₂ cone_family_by_option_int S n (indicator_restrict_matrix (⋃ e ∈ E, exceptional_mu_set L.a B e) involution_properties) Z₁ s =
      cone_family_by_option_int S n (indicator_restrict_matrix (large_mu_set L.a) involution_properties + indicator_restrict_matrix (⋃ e ∈ E, exceptional_mu_set L.a B e) involution_properties) Z₁ s :=
    (cone_eval_additive S h_last_10 hMU finite_reindex_prop s).symm
  have h_mem_nhds : cone_family_by_option_int S n (indicator_restrict_matrix (⋃ e ∈ E, exceptional_mu_set L.a B e) involution_properties) Z₁ s =
      span_of_finset_pairwise E (fun e => cone_family_by_option_int S n (indicator_restrict_matrix (exceptional_mu_set L.a B e) involution_properties) Z₁ (u e)) := by
    rw [abs_norm_sum_le, eval_sum_decomposition_cone_foldr_summability S finite_reindex_prop _ _ norm_sum_eq_m indicator_eq_zero_x s u]
    rfl
  have h_f_prop : stabilizer_of_coloring Z (cone_family_by_option_int S n (tensor_entry_construction r L.a L.b L.c) Z s) := cone_eval_is_nonneg S (cone_scaled_decomposition.from_L L) one_point_weighted_sum_probabilistic_independence_bounds s
  have hFc : stabilizer_of_coloring Z (cone_family_by_option_int S n (complement_indicator_function r L.a L.lo L.b L.c B) Z s) := cone_eval_is_nonneg S (cone_scaled_decomposition.measurable_set_measure_bound L b_le_approximation) one_point_weighted_sum_probabilistic_independence_bounds s
  have hFE : stabilizer_of_coloring Z (span_of_finset_pairwise E fun e => cone_family_by_option_int S n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) Z (u e)) := by
    refine foldr_preserves_predicate _ fun x hx => ?_
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact cone_eval_is_nonneg S (cone_scaled_decomposition.from_L_with_set L b_le_approximation e) one_point_weighted_sum_probabilistic_independence_bounds (u e)
  have h_nonneg_mul := cone_eval_is_integral S h_last_10 finite_reindex_prop s
  have h_param_bound_7 := cone_eval_is_integral S hMU finite_reindex_prop s
  have term_cyqaoq := cone_eval_is_integral S hMr finite_reindex_prop s
  have h_nonpositive_cone : is_nonpositive_on_special_set (cone_family_by_option_int S n (indicator_restrict_matrix (large_mu_set L.a) involution_properties) Z₁ s ⊞₂ cone_family_by_option_int S n (indicator_restrict_matrix (⋃ e ∈ E, exceptional_mu_set L.a B e) involution_properties) Z₁ s) := by
    rw [h_cone_family_decomp]; exact cone_eval_is_integral S h_all_satisfy_predicate finite_reindex_prop s
  have h_nonpositive_on_special_2 : is_nonpositive_on_special_set ((cone_family_by_option_int S n (indicator_restrict_matrix (large_mu_set L.a) involution_properties) Z₁ s ⊞₂ cone_family_by_option_int S n (indicator_restrict_matrix (⋃ e ∈ E, exceptional_mu_set L.a B e) involution_properties) Z₁ s) ⊞₂
      cone_family_by_option_int S n (indicator_restrict_matrix (complement_union_sets L.a L.lo B) involution_properties) Z₁ s) := by
    rw [← hM]; exact cone_eval_is_integral S m_eq_n_mul_two_t finite_reindex_prop s
  have h_nonvanishing_result := cone_eval_is_nonneg S h_last_10 finite_reindex_prop s
  have h_x_le_u := cone_eval_is_nonneg S hMU finite_reindex_prop s
  have x_le_shift := cone_eval_is_nonneg S hMr finite_reindex_prop s
  have h_convex_bound := (pythagorean_indep_families hI h_nonpositive_cone term_cyqaoq h_nonpositive_on_special_2 (weighted_triple_approximation.indep_add_mem h_nonvanishing_result h_x_le_u) x_le_shift (weighted_triple_approximation.indep_add_mem h_f_prop hFE) hFc).2.2
  have submean_ineq := (pythagorean_indep_families hI h_nonneg_mul h_param_bound_7 h_nonpositive_cone h_nonvanishing_result h_x_le_u h_f_prop hFE).2.2
  have h_quadratic_bound_2 := sum_distributes_over_addition S hW hn h_proper_analytic_50 E (fun e => exceptional_mu_set L.a B e) (fun e => measurable_set_transform b_le_approximation e)
    (fun e _ e' _ kernel_nonzero_2 => disjoint_level_sets L.a B kernel_nonzero_2) (fun e => indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e)
    (fun e => indicator_restrict_matrix (exceptional_mu_set L.a B e) involution_properties) (fun e => cone_scaled_decomposition.from_L_with_set L b_le_approximation e) norm_sum_eq_m
    (fun e i j μ h => Set.indicator_of_notMem h _) (fun e i j μ h => Set.indicator_of_notMem h _) u
  simp only [mf_triple_convolution]
  rw [hM, op_commutativity _ (_ ⊞₂ cone_family_by_option_int S n (indicator_restrict_matrix (complement_union_sets L.a L.lo B) involution_properties) Z₁ s), ← h_convex_bound, ← submean_ineq,
    op_commutativity (cone_family_by_option_int S n (indicator_restrict_matrix (large_mu_set L.a) involution_properties) Z₁ s), op_commutativity (cone_family_by_option_int S n (indicator_restrict_matrix (complement_union_sets L.a L.lo B) involution_properties) Z₁ s),
    op_commutativity (cone_family_by_option_int S n (indicator_restrict_matrix (⋃ e ∈ E, exceptional_mu_set L.a B e) involution_properties) Z₁ s), h_mem_nhds, h_quadratic_bound_2]

end spectral_character_approximation.lattice_approximation_constructions.cone_foldr_summability
