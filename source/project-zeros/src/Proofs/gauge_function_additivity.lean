module
public import Proofs.cone_eval_mod_p
public import Proofs.normalized_coefficient_cover
public import Proofs.cone_set_integrability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.binomial_matrix_interpolation_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n r : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

def sum_of_weighted_gauge_functions {ι : Type} (l : List ι) (c : ι → Fin (r + 1) → ℕ → ℝ≥0) (U : ι → Set ℝ) : mono_data r :=
  (l.map fun k => scalar_multiple_of_set_sequence (c k) (U k)).sum

private theorem cone_base_case : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (0 : ℕ → ℝ → ℝ≥0) := by
  refine ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem sum_preserves_gauge_condition {a b : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a) (hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n b) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (a + b) := by
  obtain ⟨ham, ⟨A, hA⟩, h_aux_property, h_z_prop⟩ := ha
  obtain ⟨main_result_assembled_ultrametric_germ_davenport, ⟨B, hB⟩, h_germ_bound, hbz⟩ := hb
  refine ⟨fun m => (ham m).add (main_result_assembled_ultrametric_germ_davenport m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (h_aux_property m μ) (h_germ_bound m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, h_z_prop m hm, hbz m hm, add_zero]

private theorem functional_additivity (f g : ℝ → ℝ≥0) : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f + g) = additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f + additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g :=
  Set.indicator_add' _ _ _

private theorem pairing_additive_in_first_argument_fold_sum_and_gauge_properties {γ γ' δ : ℝ → ℝ≥0} (h : measurable_bdd_above_on_Ico p γ) (h' : measurable_bdd_above_on_Ico p γ') (hδ : measurable_bdd_above_on_Ico p δ) :
    inner_product_module_map_teichmuller p (γ + γ') δ = inner_product_module_map_teichmuller p γ δ + inner_product_module_map_teichmuller p γ' δ := by
  unfold inner_product_module_map_teichmuller
  rw [← integral_add (additive_combinatorics_sieve.Cone.rep_mul_integrable h hδ) (additive_combinatorics_sieve.Cone.rep_mul_integrable h' hδ)]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

private theorem pairing_additive_in_second_argument {γ γ' δ : ℝ → ℝ≥0} (h : measurable_bdd_above_on_Ico p γ) (h' : measurable_bdd_above_on_Ico p γ') (hδ : measurable_bdd_above_on_Ico p δ) :
    inner_product_module_map_teichmuller p δ (γ + γ') = inner_product_module_map_teichmuller p δ γ + inner_product_module_map_teichmuller p δ γ' := by
  unfold inner_product_module_map_teichmuller
  rw [← integral_add (additive_combinatorics_sieve.Cone.rep_mul_integrable hδ h) (additive_combinatorics_sieve.Cone.rep_mul_integrable hδ h')]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

private theorem measure_additivity_in_gamma {γ γ' : ℝ → ℝ≥0} (h : measurable_bdd_above_on_Ico p γ) (h' : measurable_bdd_above_on_Ico p γ') :
    integral_single p (γ + γ') = integral_single p γ + integral_single p γ' := by
  unfold integral_single
  rw [← integral_add (additive_combinatorics_sieve.Cone.cone_function_integrable h) (additive_combinatorics_sieve.Cone.cone_function_integrable h')]
  congr 1

private theorem list_sum_cons_decompose {ι : Type} (k : ι) (l : List ι) (c : ι → Fin (r + 1) → ℕ → ℝ≥0) (U : ι → Set ℝ) :
    sum_of_weighted_gauge_functions (k :: l) c U = scalar_multiple_of_set_sequence (c k) (U k) + sum_of_weighted_gauge_functions l c U := by
  simp [sum_of_weighted_gauge_functions]

theorem single_term_is_good {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : antitone_finitely_supported n c) {U : Set ℝ} (hU : MeasurableSet U)
    (hUI : U ⊆ open_interval_one_to_p p) : all_satisfy_predicate n (scalar_multiple_of_set_sequence c U) := by
  intro i
  have hg : Measurable (entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U) := measurable_real_toNNReal.indicator hU
  have hgb : ∀ μ, entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U μ ≤ (p : ℝ).toNNReal := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp only [entropy_decomposition_determinant.module_map_teichmuller.combined_subspace, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (hUI hμ).2.le
    · simp [entropy_decomposition_determinant.module_map_teichmuller.combined_subspace, Set.indicator_of_notMem hμ]
  refine ⟨fun m => hg.const_smul (c i m), ⟨c i 0 * (p : ℝ).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · show c i m * entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U μ ≤ _
    exact mul_le_mul' (hc.1 i (Nat.zero_le m)) (hgb μ)
  · show c i (m + 1) * entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U μ ≤ c i m * entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U μ
    exact mul_le_mul_of_nonneg_right (hc.1 i (Nat.le_succ m)) (by positivity)
  · show c i m • entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U = 0
    rw [hc.2 i m hm, _root_.zero_smul]

theorem list_sum_is_good {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, antitone_finitely_supported n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ open_interval_one_to_p p) :
    all_satisfy_predicate n (sum_of_weighted_gauge_functions l c U) := by
  induction l with
  | nil =>
    intro i
    have e : sum_of_weighted_gauge_functions ([] : List ι) c U = 0 := by simp [sum_of_weighted_gauge_functions]
    rw [e]
    exact cone_base_case
  | cons k l ih =>
    rw [list_sum_cons_decompose]
    intro i
    exact sum_preserves_gauge_condition (single_term_is_good (hc k (by simp)) (hU k (by simp)) (hUI k (by simp)) i)
      (ih (fun k' hk' => hc k' (by simp [hk'])) (fun k' hk' => hU k' (by simp [hk']))
        (fun k' hk' => hUI k' (by simp [hk'])) i)

private theorem zero_is_good : all_satisfy_predicate n (0 : mono_data r) := fun _ => cone_base_case

private theorem additive_map_list_sum {ι : Type} (F : mono_data r → ℝ) (h0 : F 0 = 0)
    (bound_add_diophantine_approximation_bounds_7 : ∀ b b' : mono_data r, all_satisfy_predicate n b → all_satisfy_predicate n b' → F (b + b') = F b + F b') (l : List ι)
    {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, antitone_finitely_supported n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ open_interval_one_to_p p) :
    F (sum_of_weighted_gauge_functions l c U) = (l.map fun k => F (scalar_multiple_of_set_sequence (c k) (U k))).sum := by
  induction l with
  | nil => simp [sum_of_weighted_gauge_functions, h0]
  | cons k l ih =>
    have hc' : ∀ k' ∈ l, antitone_finitely_supported n (c k') := fun k' hk' => hc k' (by simp [hk'])
    have hU' : ∀ k' ∈ l, MeasurableSet (U k') := fun k' hk' => hU k' (by simp [hk'])
    have h_support_subset_2 : ∀ k' ∈ l, U k' ⊆ open_interval_one_to_p p := fun k' hk' => hUI k' (by simp [hk'])
    rw [list_sum_cons_decompose, bound_add_diophantine_approximation_bounds_7 _ _ (single_term_is_good (hc k (by simp)) (hU k (by simp)) (hUI k (by simp)))
      (list_sum_is_good l hc' hU' h_support_subset_2), ih hc' hU' h_support_subset_2]
    simp

private theorem pairing_right_additivity {a b b' : mono_data r} (ha : all_satisfy_predicate n a) (hb : all_satisfy_predicate n b) (hb' : all_satisfy_predicate n b') :
    cone_pairing_sum p n a (b + b') = cone_pairing_sum p n a b + cone_pairing_sum p n a b' := by
  unfold cone_pairing_sum additive_combinatorics_sieve.Cone.cross_sum_p_adic
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (b + b') i j = b i j + b' i j from rfl, functional_additivity]
  exact pairing_additive_in_second_argument (additive_combinatorics_sieve.Cone.cone_vanishing_at_index (hb i) j).1 (additive_combinatorics_sieve.Cone.cone_vanishing_at_index (hb' i) j).1
    (additive_combinatorics_sieve.Cone.cone_vanishing_at_index (ha i) j).1

private theorem pairing_left_additivity {a b b' : mono_data r} (ha : all_satisfy_predicate n a) (hb : all_satisfy_predicate n b) (hb' : all_satisfy_predicate n b') :
    cone_pairing_sum p n (b + b') a = cone_pairing_sum p n b a + cone_pairing_sum p n b' a := by
  unfold cone_pairing_sum additive_combinatorics_sieve.Cone.cross_sum_p_adic
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (b + b') i j = b i j + b' i j from rfl, functional_additivity]
  exact pairing_additive_in_first_argument_fold_sum_and_gauge_properties (additive_combinatorics_sieve.Cone.cone_vanishing_at_index (hb i) j).1 (additive_combinatorics_sieve.Cone.cone_vanishing_at_index (hb' i) j).1
    (additive_combinatorics_sieve.Cone.cone_vanishing_at_index (ha i) j).1

private theorem bilinear_additivity_fold_sum_and_gauge_properties {b b' : mono_data r} (hb : all_satisfy_predicate n b) (hb' : all_satisfy_predicate n b') :
    cone_self_pairing_sum p n (b + b') = cone_self_pairing_sum p n b + cone_self_pairing_sum p n b' := by
  unfold cone_self_pairing_sum additive_combinatorics_sieve.Cone.top_val
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (b + b') i j = b i j + b' i j from rfl, functional_additivity]
  exact measure_additivity_in_gamma (additive_combinatorics_sieve.Cone.cone_vanishing_at_index (hb i) j).1 (additive_combinatorics_sieve.Cone.cone_vanishing_at_index (hb' i) j).1

private theorem to_nnreal_satisfies_condition : measurable_bdd_above_on_Ico p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ : ℝ => μ.toNNReal) := by
  refine ⟨measurable_real_toNNReal.indicator additive_combinatorics_sieve.Cone.cone_set_is_measurable, ⟨(p : ℝ).toNNReal, ?_⟩⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (Real.toNNReal_le_toNNReal hμ.2.le)

private theorem additivity_fold_sum_and_gauge_properties {b b' : mono_data r} (hb : all_satisfy_predicate n b) (hb' : all_satisfy_predicate n b') :
    weighted_cone_sum_cone_evaluation_bounds_3 p n (b + b') = weighted_cone_sum_cone_evaluation_bounds_3 p n b + weighted_cone_sum_cone_evaluation_bounds_3 p n b' := by
  have key : ∀ i, ∑ j ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((b + b') i j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => μ.toNNReal) =
      ∑ j ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => μ.toNNReal) +
      ∑ j ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b' i j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => μ.toNNReal) := by
    intro i
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (b + b') i j = b i j + b' i j from rfl, functional_additivity]
    exact pairing_additive_in_first_argument_fold_sum_and_gauge_properties (additive_combinatorics_sieve.Cone.cone_vanishing_at_index (hb i) j).1 (additive_combinatorics_sieve.Cone.cone_vanishing_at_index (hb' i) j).1 to_nnreal_satisfies_condition
  simp only [weighted_cone_sum_cone_evaluation_bounds_3, key, mul_add, Finset.sum_add_distrib]

theorem list_sum_decompose_fold_sum_and_gauge_properties (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, antitone_finitely_supported n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ open_interval_one_to_p p)
    (v : option_int_type) :
    cone_family_by_option_int S n (sum_of_weighted_gauge_functions l c U) Z v = (l.map fun k => cone_family_by_option_int S n (scalar_multiple_of_set_sequence (c k) (U k)) Z v).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    have h0 := linear_in_first_arg S (zero_is_good (n := n) (r := r)) 0 one_point_weighted_sum_probabilistic_independence_bounds v
    rw [_root_.smul_zero, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3] at h0
    have e : sum_of_weighted_gauge_functions ([] : List ι) c U = 0 := by simp [sum_of_weighted_gauge_functions]
    rw [e, h0]
    simp
  | cons k l ih =>
    have hc' : ∀ k' ∈ l, antitone_finitely_supported n (c k') := fun k' hk' => hc k' (by simp [hk'])
    have hU' : ∀ k' ∈ l, MeasurableSet (U k') := fun k' hk' => hU k' (by simp [hk'])
    have h_support_subset_2 : ∀ k' ∈ l, U k' ⊆ open_interval_one_to_p p := fun k' hk' => hUI k' (by simp [hk'])
    rw [list_sum_cons_decompose, cone_eval_additive S (single_term_is_good (hc k (by simp)) (hU k (by simp)) (hUI k (by simp)))
      (list_sum_is_good l hc' hU' h_support_subset_2) one_point_weighted_sum_probabilistic_independence_bounds v, ih hc' hU' h_support_subset_2]
    simp

theorem pairing_disjoint_supports_zero {U U' : Set ℝ} (h : Disjoint U U') (c d : Fin (r + 1) → ℕ → ℝ≥0) :
    cone_pairing_sum p n (scalar_multiple_of_set_sequence c U) (scalar_multiple_of_set_sequence d U') = 0 := by
  unfold cone_pairing_sum additive_combinatorics_sieve.Cone.cross_sum_p_adic
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have hz : ∀ (e : ℝ≥0) (V : Set ℝ) (μ : ℝ), μ ∉ V → additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (e • entropy_decomposition_determinant.module_map_teichmuller.combined_subspace V) μ = 0 := by
    intro e V μ hV
    simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_apply, entropy_decomposition_determinant.module_map_teichmuller.combined_subspace, hV]
  unfold inner_product_module_map_teichmuller
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [scalar_multiple_of_set_sequence, Pi.zero_apply]
  by_cases hμ : μ ∈ U
  · rw [hz _ _ μ (Set.disjoint_left.1 h hμ)]
    simp
  · rw [hz _ _ μ hμ]
    simp

theorem pairing_right_list_sum {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, antitone_finitely_supported n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ open_interval_one_to_p p)
    {a : mono_data r} (ha : all_satisfy_predicate n a) :
    cone_pairing_sum p n a (sum_of_weighted_gauge_functions l c U) = (l.map fun k => cone_pairing_sum p n a (scalar_multiple_of_set_sequence (c k) (U k))).sum := by
  exact additive_map_list_sum (fun b => cone_pairing_sum p n a b)
    (by simp [cone_pairing_sum, additive_combinatorics_sieve.Cone.cross_sum_p_adic, inner_product_module_map_teichmuller, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps])
    (fun b b' hb hb' => pairing_right_additivity ha hb hb') l hc hU hUI

theorem pairing_left_list_sum {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, antitone_finitely_supported n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ open_interval_one_to_p p)
    {a : mono_data r} (ha : all_satisfy_predicate n a) :
    cone_pairing_sum p n (sum_of_weighted_gauge_functions l c U) a = (l.map fun k => cone_pairing_sum p n (scalar_multiple_of_set_sequence (c k) (U k)) a).sum := by
  exact additive_map_list_sum (fun b => cone_pairing_sum p n b a)
    (by simp [cone_pairing_sum, additive_combinatorics_sieve.Cone.cross_sum_p_adic, inner_product_module_map_teichmuller, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps])
    (fun b b' hb hb' => pairing_left_additivity ha hb hb') l hc hU hUI

theorem list_sum_commutes_with_fin_rev {ι : Type} (l : List ι) (c : ι → Fin (r + 1) → ℕ → ℝ≥0) (U : ι → Set ℝ) :
    sum_of_weighted_gauge_functions l c U ∘ Fin.rev = sum_of_weighted_gauge_functions l (fun k => c k ∘ Fin.rev) U := by
  induction l with
  | nil =>
    funext i
    simp [sum_of_weighted_gauge_functions]
  | cons k l ih =>
    rw [list_sum_cons_decompose, list_sum_cons_decompose, ← ih]
    rfl

theorem integral_sum_decomposition {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, antitone_finitely_supported n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ open_interval_one_to_p p) :
    cone_self_pairing_sum p n (sum_of_weighted_gauge_functions l c U) = (l.map fun k => cone_self_pairing_sum p n (scalar_multiple_of_set_sequence (c k) (U k))).sum := by
  exact additive_map_list_sum (fun b => cone_self_pairing_sum p n b) (by simp [cone_self_pairing_sum, additive_combinatorics_sieve.Cone.top_val, integral_single, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps])
    (fun b b' hb hb' => bilinear_additivity_fold_sum_and_gauge_properties hb hb') l hc hU hUI

theorem measure_sum_decomposition_fold_sum_and_gauge_properties {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, antitone_finitely_supported n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ open_interval_one_to_p p) :
    weighted_cone_sum_cone_evaluation_bounds_3 p n (sum_of_weighted_gauge_functions l c U) = (l.map fun k => weighted_cone_sum_cone_evaluation_bounds_3 p n (scalar_multiple_of_set_sequence (c k) (U k))).sum := by
  exact additive_map_list_sum (fun b => weighted_cone_sum_cone_evaluation_bounds_3 p n b) (by simp [weighted_cone_sum_cone_evaluation_bounds_3, inner_product_module_map_teichmuller, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps])
    (fun b b' hb hb' => additivity_fold_sum_and_gauge_properties hb hb') l hc hU hUI

theorem preservation_of_property_fold_sum_and_gauge_properties_2 {a : mono_data r} (ha : nondecreasing_with_shifted_j p a) {μ : ℝ} (hμ : μ ∈ open_interval_one_to_p p) (U : Set ℝ) :
    nondecreasing_with_shifted_j p (scalar_multiple_of_set_sequence (normalized_coefficient a μ) U) := by
  refine ⟨fun i j ν _ => ?_, fun i j ν _ => ?_⟩
  · have h := ha.1 i j μ hμ
    show a i.succ j μ / μ.toNNReal * entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U ν ≤ a i.castSucc j μ / μ.toNNReal * entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U ν
    gcongr
  · have h := ha.2 i j μ hμ
    show a i.castSucc (j + 1) μ / μ.toNNReal * entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U ν ≤ a i.succ j μ / μ.toNNReal * entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U ν
    gcongr

theorem preservation_of_property_fold_sum_and_gauge_properties_3 {a : mono_data r} (ha : modulus_growth_condition_sieve_constructions p a) {μ : ℝ} (hμ : μ ∈ open_interval_one_to_p p) (U : Set ℝ) :
    modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence (normalized_coefficient a μ) U) := by
  intro i j ν _
  have h := ha i j μ hμ
  show a i.succ j μ / μ.toNNReal * entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U ν ≤ a i.castSucc j μ / μ.toNNReal * entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U ν
  gcongr

theorem bound_preservation_under_transformation {a : mono_data r} {μ : ℝ} (hμ : μ ∈ open_interval_one_to_p p)
    (h : ∀ (i : Fin r) (l : ℕ), a i.castSucc l μ ≤ a i.succ l μ + μ.toNNReal) (U : Set ℝ) :
    approximate_nondecreasing p (combined_subspace U) (scalar_multiple_of_set_sequence (normalized_coefficient a μ) U) := by
  intro i j ν _
  have hμ' : 0 < μ.toNNReal := Real.toNNReal_pos.2 (by linarith [hμ.1])
  have h1 : a i.castSucc j μ / μ.toNNReal ≤ a i.succ j μ / μ.toNNReal + 1 := by
    rw [div_le_iff₀ hμ', add_mul, div_mul_cancel₀ _ hμ'.ne', one_mul]
    exact h i j
  show a i.castSucc j μ / μ.toNNReal * entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U ν ≤
    a i.succ j μ / μ.toNNReal * entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U ν + entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U ν
  calc a i.castSucc j μ / μ.toNNReal * entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U ν
      ≤ (a i.succ j μ / μ.toNNReal + 1) * entropy_decomposition_determinant.module_map_teichmuller.combined_subspace U ν := by gcongr
    _ = _ := by rw [add_mul, one_mul]

end spectral_character_approximation.cone_evaluation_bounds.binomial_matrix_interpolation_properties
