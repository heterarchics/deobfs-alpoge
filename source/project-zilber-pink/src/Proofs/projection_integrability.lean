module
public import Proofs.cone_convolution_energy
public import Proofs.cone_measurable_integral
public import Proofs.measurable_weighted_measure
public import Proofs.norm_midpoint_interpolation
public import Proofs.finset_sum_pair_ops
public import Proofs.gaussian_moment_valuation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.difference_operator_inequalities
open additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone.cone_convolution_energy

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : saturation_set → ZMod (p ^ n)}

omit [W.IsDense] in
theorem projection_idempotent_on_subset {U : Set ℝ} (hUI : U ⊆ support_interval p) : additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (indicator_nnreal_module_map_teichmuller U) = indicator_nnreal_module_map_teichmuller U := by
  funext μ
  by_cases hμ : μ ∈ U
  · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem (hUI hμ), Set.indicator_of_mem hμ]
  · by_cases hμ' : μ ∈ support_interval p
    · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem hμ', Set.indicator_of_notMem hμ]
    · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, indicator_nnreal_module_map_teichmuller, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ]

theorem integrability_of_bounded_measurable {γ : ℝ → ℝ≥0} (hm : Measurable γ) (hb : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) :
    decreasing_truncated_sequence_prop n (truncate_at_j n γ) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨fun i => ?_, ⟨B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [truncate_at_j]
    split_ifs
    exacts [hm, measurable_const]
  · simp only [truncate_at_j]
    split_ifs
    exacts [hB μ, zero_le]
  · simp only [truncate_at_j]
    split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · simp [truncate_at_j, show ¬i < n by omega]

omit [W.IsDense] in
theorem both_lines_satisfy_property {v : OnePoint (ZMod p)} {L L' : saturation_set → ZMod (p ^ n)} (hF : cone_relation E₁ E₂ v L L') :
    measurable_wrt L (pair_height_add E₁ E₂) ∧ measurable_wrt L' (pair_height_add E₁ E₂) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  constructor <;> intro ω ω' h <;> simp only [pair_height_add, Prod.mk.injEq] at h <;> simp [linear_combination_of_evaluations, Fin.sum_univ_two, h.1, h.2]

omit [W.IsDense] in
theorem scalar_mul_commutes_with_operator {U : Set ℝ} (c : ℝ≥0) : integral_single p (c • indicator_nnreal_module_map_teichmuller U) = c * integral_single p (indicator_nnreal_module_map_teichmuller U) := by
  unfold integral_single
  rw [← integral_const_mul]
  congr 1

theorem nonnegativity_of_scaled_pairing {Δ' : Type} {Z' : saturation_set → Δ'} (hZ' : Loc Z') (c : ℝ≥0) {b e : ℕ → ℝ → ℝ≥0}
    (hb : decreasing_truncated_sequence_prop n b) (he : decreasing_truncated_sequence_prop n e) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (w : OnePoint (ZMod p)) :
    0 ≤ fin_sum_inclusion (c • gamma_condition W Z') (cone_construction_cone_evaluation_decomposition_2 S n b e E₁ E₂ w) := by
  have hl := (single_update_comb_eq (p := p) hE w).1
  have hu : exists_coloring_stabilizer_probabilistic_independence_bounds_3 (gamma_condition W Z') := (W_Z_satisfies_predicate hZ').coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hZ'
  have h1 := additive_pairing (c • gamma_condition W Z') (mollifier_function_construction S n b (one_point_linear_combo E₁ E₂ w)) (mollifier_function_construction S n e (one_point_swap_combo E₁ E₂ w))
  have h2 := cone_inner_product_nonneg S hb hl.prod_fst_x hu
  have h3 := cone_inner_product_nonneg S he hl.snd hu
  rw [hermitian_trace_form_symmetric] at h2 h3
  rw [inner_smul_left_nnreal, inner_smul_left_nnreal] at h1
  have hc : (0 : ℝ) ≤ c := c.2
  have : 0 ≤ (c : ℝ) * fin_sum_inclusion (gamma_condition W Z') (mollifier_function_construction S n b (one_point_linear_combo E₁ E₂ w)) +
      c * fin_sum_inclusion (gamma_condition W Z') (mollifier_function_construction S n e (one_point_swap_combo E₁ E₂ w)) := by positivity
  exact this.trans h1

theorem membership_in_module_structure {M : finite_strict_complete_distance (positive_valuation_set p)} (u : M.F) : (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (chain_threshold_structure.main_conclusion_under_induction (positive_valuation_set p) p) u).martingale_integrable := by
  unfold martingale_type_via_monotone_linear_growth.martingale_integrable
  simp [martingale_type_via_monotone_linear_growth.principal_norm_zero]

theorem reduction_map_composed_with_eval_is_identity (E : saturation_set → ZMod (p ^ n)) : truncated_composition_in_kernel p n ∘ E = E := by
  funext ω
  simp [truncated_composition_in_kernel]

theorem evaluation_satisfies_independence {a : ℕ → ℝ → ℝ≥0} {E : saturation_set → ZMod (p ^ n)} (ha : decreasing_truncated_sequence_prop n a) (hE : proper_analytic_action_data E) :
    stabilizer_of_coloring E (mollifier_function_construction S n a E) := by
  have h := (cone_level_compatibility S ha le_rfl hE).1
  rwa [reduction_map_composed_with_eval_is_identity] at h

theorem difference_operator_nonneg {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (v : OnePoint (ZMod p)) : stabilizer_of_coloring (pair_height_add E₁ E₂) (cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ v) := by
  have hl := (single_update_comb_eq (p := p) hE v).1
  have h1 : measurable_wrt (one_point_linear_combo E₁ E₂ v) (pair_height_add E₁ E₂) := by
    intro ω ω' h
    simp only [pair_height_add, Prod.mk.injEq] at h
    cases v with
    | infty => simp [one_point_linear_combo, h.2]
    | coe s => simp [one_point_linear_combo, h.1, h.2]
  have h2 : measurable_wrt (one_point_swap_combo (p := p) E₁ E₂ v) (pair_height_add E₁ E₂) := by
    intro ω ω' h
    simp only [pair_height_add, Prod.mk.injEq] at h
    cases v with
    | infty => simp [one_point_swap_combo, h.1]
    | coe s => simp [one_point_swap_combo, h.2]
  exact (fixed_set_of_cocycle_nonempty_closed _).1.box _ ((evaluation_satisfies_independence S ha hl.prod_fst_x).mono h1) _ ((evaluation_satisfies_independence S hc hl.snd).mono h2)

theorem difference_operator_dependence_bound (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) {m : ℕ}
    (hm : m < n) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) {I J : Finset pair_index_type_entropy_decomposition_determinant} (hI : DependsOn (pair_height_add E₁ E₂) (I : Set pair_index_type_entropy_decomposition_determinant))
    (hIJ : Disjoint I J) (w : OnePoint (ZMod p)) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (partition_block.top W (partition_block.image_finset_under_embedding_dense_module_evaluation J)) (partition_block.neg_2 W (partition_block.image_finset_under_embedding_dense_module_evaluation J))
      (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ w) := by
  have hb := cone_measure_is_fejer_kernel_sequence (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := cone_measure_is_fejer_kernel_sequence (n := n) hW hU hUI (j := m) (by omega)
  apply partition_block.implies_block_move_decomposition
  rw [modular_pair_constructions.second_membership_iff]
  exact ((difference_operator_nonneg S hb he hE w).indep_implies_determined hI).identity_lift_in_equivalence_class hIJ.symm

def averaged_difference_with_noise (S : zeta_measure_structure D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (U : Set ℝ) (m : ℕ)
    (E₁ E₂ : saturation_set → ZMod (p ^ n)) (c : ℝ≥0) {M : ℕ} (Z : saturation_set → Fin M → ZMod (p ^ n)) : linear_recurrence_and_polynomial_bounds p W.M :=
  (N.card : ℝ≥0)⁻¹ • cone_element_from_finset N fun w =>
    cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ w ⊞₂ c • gamma_condition W Z

theorem averaged_difference_decomposition (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) {m : ℕ}
    (hm : m < n) (hk : 3 ≤ N.card) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (c : ℝ≥0) {I J : Finset pair_index_type_entropy_decomposition_determinant} {M : ℕ}
    {Z : saturation_set → Fin M → ZMod (p ^ n)} (h_proper_analytic_11 : proper_analytic_action_data Z) (divisibility_prop : (partition_block.image_finset_under_embedding_dense_module_evaluation J).Is Z) (hI : DependsOn (pair_height_add E₁ E₂) (I : Set pair_index_type_entropy_decomposition_determinant))
    (hIJ : Disjoint I J) :
    averaged_difference_with_noise S n N U m E₁ E₂ c Z = cone_normalized_average S n N U m E₁ E₂ ⊞₂ martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (c • gamma_condition W Z) := by
  classical
  have transition_matrix_existence : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  unfold averaged_difference_with_noise cone_normalized_average cone_element_from_finset
  rw [← divisibility_prop.top (W := W)]
  rw [circumcenter_scaled_sum_decomposition p (N.map (proportional_entries_from (K := positive_valuation_set p) p)) _ (partition_block.weight_inverse_exists (partition_block.image_finset_under_embedding_dense_module_evaluation J))
    (fun v _ => difference_operator_dependence_bound S hW hU hUI hm hE hI hIJ _) (fun _ => c)]
  rw [box_equivariant, Finset.sum_const, Finset.card_map, ← martingale_type_via_monotone_linear_growth.principal_smul_compat, smul_smul, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ transition_matrix_existence, one_mul]



theorem smul_zmod_shear_convolutions {f : ℕ → ℝ → ℝ≥0} (θ : ℝ≥0) (hf : decreasing_truncated_sequence_prop n f) : decreasing_truncated_sequence_prop n (θ • f) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := hf
  refine ⟨fun i => (hm i).const_smul θ, ⟨θ * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · simp [hz i hi]

theorem growth_condition_addition {f g : ℕ → ℝ → ℝ≥0} (hf : decreasing_truncated_sequence_prop n f) (hg : decreasing_truncated_sequence_prop n g) : decreasing_truncated_sequence_prop n (f + g) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := hf
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hg
  refine ⟨fun i => (hm i).add (hm' i), ⟨B + B', fun i μ => add_le_add (hB i μ) (hB' i μ)⟩,
    fun i μ => add_le_add (hd i μ) (hd' i μ), fun i hi => ?_⟩
  simp [hz i hi, hz' i hi]

omit [W.IsDense] in
theorem scaled_noise_nonneg (c : ℝ≥0) {Γ : Type} [Fintype Γ] {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data Z) :
    stabilizer_of_coloring Z (c • gamma_condition W Z) :=
  (fixed_set_of_cocycle_nonempty_closed Z).1.smul c _ (W_is_equiv.span_implies one_point_weighted_sum_probabilistic_independence_bounds)

theorem averaged_difference_eval_nonneg (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) {m : ℕ}
    (hm : m < n) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (c : ℝ≥0) {M : ℕ} {Z : saturation_set → Fin M → ZMod (p ^ n)}
    (hT : proper_analytic_action_data (pair_height_add (pair_height_add E₁ E₂) Z)) (s' : OnePoint (positive_valuation_set p)) :
    stabilizer_of_coloring (pair_height_add (pair_height_add E₁ E₂) Z) ((averaged_difference_with_noise S n N U m E₁ E₂ c Z).box_sum_over_finite_set s') := by
  classical
  have h_mem_z_2 : proper_analytic_action_data Z := (indep_pair_iff_probabilistic_independence_bounds_3.1 hT).2.1
  have hb := cone_measure_is_fejer_kernel_sequence (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := cone_measure_is_fejer_kernel_sequence (n := n) hW hU hUI (j := m) (by omega)
  have h_iterate_sum_bound : measurable_wrt (pair_height_add E₁ E₂) (pair_height_add (pair_height_add E₁ E₂) Z) := fun ω ω' h => congrArg Prod.fst h
  have h_torus : measurable_wrt Z (pair_height_add (pair_height_add E₁ E₂) Z) := fun ω ω' h => congrArg Prod.snd h
  have hl : ∀ w, stabilizer_of_coloring (pair_height_add (pair_height_add E₁ E₂) Z)
      (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ w ⊞₂ c • gamma_condition W Z) := by
    intro w
    have h_log_height_7 := single_update_comb_eq (p := p) hE w
    have h1 : measurable_wrt (one_point_linear_combo E₁ E₂ w) (pair_height_add (pair_height_add E₁ E₂) Z) := fun ω ω' h =>
      congrArg Prod.fst (h_log_height_7.2.1 ω ω' (h_iterate_sum_bound ω ω' h))
    have h2 : measurable_wrt (one_point_swap_combo (p := p) E₁ E₂ w) (pair_height_add (pair_height_add E₁ E₂) Z) := fun ω ω' h =>
      congrArg Prod.snd (h_log_height_7.2.1 ω ω' (h_iterate_sum_bound ω ω' h))
    have f1 := ((cone_construction_is_cone S hb).eqv.span_implies h_log_height_7.1.prod_fst_x).mono h1
    have f2 := ((cone_construction_is_cone S he).eqv.span_implies h_log_height_7.1.snd).mono h2
    have l_fixes_vector_c : stabilizer_of_coloring (pair_height_add (pair_height_add E₁ E₂) Z) (c • gamma_condition W Z) :=
      ((scaled_noise_nonneg c h_mem_z_2)).mono h_torus
    unfold cone_construction_cone_evaluation_decomposition_2 scaled_ker_projection
    exact (fixed_set_of_cocycle_nonempty_closed _).1.box _ ((fixed_set_of_cocycle_nonempty_closed _).1.box _ f1 _ f2) _ l_fixes_vector_c
  unfold averaged_difference_with_noise cone_element_from_finset
  rw [martingale_type_via_monotone_linear_growth.smul_eq_filtration_winding_number_lattice, limit_component_identity]
  exact (fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ (entropy_decomposition_determinant.module_map_teichmuller.norm_interpolation_bounds.interpolation_preserves_vanishing (fun v _ => hl _) s')

theorem main_inequality_bound_difference_operator_inequalities_3 (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) {lo hi : ℝ}
    (h_ideal_factor : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    {v : OnePoint (ZMod p)} {L L' : saturation_set → ZMod (p ^ n)} (hF : cone_relation E₁ E₂ v L L') {t θ : ℝ≥0}
    (h_obtained_12 : (θ : ℝ) * hi = t) {Δ : Type} {T : saturation_set → Δ} (hT : Loc T) (h_le_smul_symm : measurable_wrt L T) (h_meas_wrapped : measurable_wrt L' T)
    (η : linear_recurrence_and_polynomial_bounds p W.M) (hη : ∀ s', stabilizer_of_coloring T (η.box_sum_over_finite_set s')) :
    martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p v)
        (θ • cone_construction_cone_evaluation_decomposition_2 S n (cone_split_complement U m (N.card : ℝ≥0)⁻¹) (cone_split_remainder U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) η ≤
      martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p v) (t • mollifier_function_construction S n (truncate_at_j n (U.indicator 1)) L ⊞₂
        θ • mollifier_function_construction S n (cone_split_remainder U m (N.card : ℝ≥0)⁻¹) L') η := by
  classical
  set ε : ℝ≥0 := (N.card : ℝ≥0)⁻¹ with set_eps
  have transition_matrix_existence : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have epsilon_minus_one_mem : ε ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hε2 : ε ≤ 1 - ε := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sub epsilon_minus_one_mem, set_eps, NNReal.coe_inv, NNReal.coe_natCast]
    have : (N.card : ℝ)⁻¹ ≤ 1 / 3 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) transition_matrix_existence
    push_cast
    linarith
  have h_not_in_ball := cone_upper_shift_is_fejer_kernel_sequence hW hU hUI hm ε
  have h_mul_ne_zero_2 := cone_lower_shift_is_fejer_kernel_sequence hW hU hUI hm epsilon_minus_one_mem
  have hint : ∀ i, ∀ μ ∈ support_interval p, cone_split_remainder U m ε i μ ≤ cone_split_complement U m ε i μ ∧
      cone_split_complement U m ε (i + 1) μ ≤ cone_split_remainder U m ε i μ := by
    intro i μ _
    simp only [cone_split_complement, cone_split_remainder]
    constructor <;> split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first
      | exact le_rfl
      | exact zero_le
      | omega
      | exact mul_le_mul_of_nonneg_right hε2 zero_le
      | exact mul_le_of_le_one_left zero_le tsub_le_self
  have h_reg_cond := cone_relation.lin_indep_pair_nonzero hE hF
  have hL : proper_analytic_action_data L := proper_analytic_action_data.prod_fst_x h_reg_cond
  have hL' : proper_analytic_action_data L' := proper_analytic_action_data.snd h_reg_cond
  have subfield_gen_canonical_le : Indep L L' := proper_analytic_action_data.indep_2 h_reg_cond
  have h_witness_39 : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have h_reindex := integrability_of_bounded_measurable (n := n) h_witness_39 h1b
  have h_prod_sq_in_b := smul_zmod_shear_convolutions θ h_not_in_ball
  have theta_exp_identity := smul_zmod_shear_convolutions θ h_mul_ne_zero_2
  have h_teichmuller_zero := smul_zmod_shear_convolutions t h_reindex
  have key : ∀ μ ∈ U, θ * μ.toNNReal ≤ t := by
    intro μ hμ
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, ← h_obtained_12]
    have mu_second := (h_ideal_factor hμ).2
    rcases le_total μ 0 with h | h
    · rw [Real.toNNReal_of_nonpos h]
      have : (0 : ℝ) ≤ θ * hi := by rw [h_obtained_12]; exact t.2
      simpa using this
    · rw [Real.coe_toNNReal _ h]
      exact mul_le_mul_of_nonneg_left mu_second θ.2
  have hle : ∀ i, ∀ μ ∈ support_interval p, (θ • cone_split_complement U m ε) i μ ≤ (t • truncate_at_j n (U.indicator 1)) i μ := by
    intro i μ _
    simp only [Pi.smul_apply, smul_eq_mul, cone_split_complement, truncate_at_j]
    by_cases hμ : μ ∈ U
    · have hg : indicator_nnreal_module_map_teichmuller U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      have hk' := key μ hμ
      split_ifs with h1 h2 h3 h4
      · simp only [hg, Set.indicator_of_mem hμ, Pi.one_apply, mul_one]; exact hk'
      · omega
      · simp only [Pi.smul_apply, smul_eq_mul, hg, Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
        calc θ * ((1 - ε) * μ.toNNReal) ≤ θ * μ.toNNReal :=
              mul_le_mul_of_nonneg_left (mul_le_of_le_one_left zero_le tsub_le_self) zero_le
          _ ≤ t := hk'
      · omega
      · simp
      · simp
    · have hg : indicator_nnreal_module_map_teichmuller U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp [hg]
  have hxR : eqv_and_measurable_structure fun E => mollifier_function_construction S n (θ • cone_split_complement U m ε) E ⊞₂ mollifier_function_construction S n (t • truncate_at_j n (U.indicator 1)) E := by
    refine eqv_and_measurable_structure.mk (Eqv.box (cone_construction_is_cone S h_prod_sq_in_b).eqv (cone_construction_is_cone S h_teichmuller_zero).eqv) fun E hE => ?_
    rw [← P_additive_on_kernel S h_prod_sq_in_b h_teichmuller_zero hE]
    exact (cone_construction_is_cone S (growth_condition_addition h_prod_sq_in_b h_teichmuller_zero)).valid_implies_well_formed E hE
  rw [cone_decomposition_additive S h_not_in_ball h_mul_ne_zero_2 hint hE hF, box_equivariant, ← cone_construction_smul S h_not_in_ball θ hL, ← cone_construction_smul S h_mul_ne_zero_2 θ hL',
    ← cone_construction_smul S h_reindex t hL]
  exact cone_eval_monotone_infiltration η _ hT hη hL subfield_gen_canonical_le h_le_smul_symm h_meas_wrapped (cone_construction_is_cone S h_prod_sq_in_b) (cone_construction_is_cone S h_teichmuller_zero) hxR (cone_monotonicity_cone_evaluation_decomposition S h_prod_sq_in_b h_teichmuller_zero hle)
    (cone_monotonicity_cone_evaluation_decomposition S h_teichmuller_zero h_teichmuller_zero fun _ _ _ => le_rfl) ((cone_construction_is_cone S theta_exp_identity).valid_implies_well_formed L' hL') ((cone_construction_is_cone S theta_exp_identity).eqv.span_implies hL')

theorem noise_averaged_bound (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) {m : ℕ}
    (hm : m < n) (hk : 3 ≤ N.card) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) {v : OnePoint (ZMod p)} (boolean_component_weight : v ∉ N)
    {L L' : saturation_set → ZMod (p ^ n)} (hF : cone_relation E₁ E₂ v L L') (c t : ℝ≥0) {I J : Finset pair_index_type_entropy_decomposition_determinant} {M : ℕ}
    {Z : saturation_set → Fin M → ZMod (p ^ n)} (h_mem_z_2 : proper_analytic_action_data Z) (divisibility_prop : (partition_block.image_finset_under_embedding_dense_module_evaluation J).Is Z)
    (hI : DependsOn (pair_height_add E₁ E₂) (I : Set pair_index_type_entropy_decomposition_determinant)) (hIJ : Disjoint I J) :
    martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p v) (t • mollifier_function_construction S n (truncate_at_j n (U.indicator 1)) L) (averaged_difference_with_noise S n N U m E₁ E₂ c Z) ≤
      martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p v) (t • mollifier_function_construction S n (truncate_at_j n (U.indicator 1)) L) (cone_normalized_average S n N U m E₁ E₂) := by
  classical
  have transition_matrix_existence : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  set B := partition_block.image_finset_under_embedding_dense_module_evaluation J with b_def
  set x := t • mollifier_function_construction S n (truncate_at_j n (U.indicator 1)) L with h_x_def
  set ξ := cone_normalized_average S n N U m E₁ E₂ with h_xi_def
  have hF' : averaged_difference_with_noise S n N U m E₁ E₂ c Z = ξ ⊞₂ martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (c • partition_block.top W B) := by
    rw [averaged_difference_decomposition S hW hU hUI hm hk hE c h_mem_z_2 divisibility_prop hI hIJ, divisibility_prop.top (W := W)]
  have h_frobenius_defect_eq : ξ = averaged_difference_with_noise S n N U m E₁ E₂ c Z ⊞₂ martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (c • partition_block.neg_2 W B) := by
    have base_result_concludes_main_package := partition_block.weight_inverse_exists (W := W) B
    have h_weyl_norm := fun w => difference_operator_dependence_bound S hW hU hUI hm hE hI hIJ (J := J) w
    have almost_every : ∀ w, cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ w =
        (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ w ⊞₂ c • partition_block.top W B) ⊞₂
          c • partition_block.neg_2 W B := fun w =>
      ((base_result_concludes_main_package.smul c).between_add_n_identity (base_result_concludes_main_package.mirror_smul_pair (h_weyl_norm w) c)).symm
    have h_orthogonal_all : ∀ w, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (partition_block.neg_2 W B) (partition_block.top W B)
        (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ w ⊞₂ c • partition_block.top W B) := fun w =>
      (base_result_concludes_main_package.between_add_closed (h_weyl_norm w) (base_result_concludes_main_package.mirror_smul_x base_result_concludes_main_package.mirror_point_n c)).symm
    rw [h_xi_def]
    unfold averaged_difference_with_noise cone_normalized_average cone_element_from_finset
    rw [← divisibility_prop.top (W := W)]
    conv_lhs => rw [show (fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂
        (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) = fun v =>
        (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v) ⊞₂
          c • partition_block.top W B) ⊞₂ (fun _ => c) v • partition_block.neg_2 W B from funext fun v => almost_every _]
    rw [circumcenter_scaled_sum_decomposition p (N.map (proportional_entries_from (K := positive_valuation_set p) p)) _ base_result_concludes_main_package.symm (fun v _ => h_orthogonal_all _) (fun _ => c)]
    rw [box_equivariant, Finset.sum_const, Finset.card_map, ← martingale_type_via_monotone_linear_growth.principal_smul_compat, smul_smul, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ transition_matrix_existence, one_mul]
  have hfin : ξ.martingale_integrable := cone_measurable_set_property S hW hU hUI hm hk hE
  have conjugate_orbit_finite : (averaged_difference_with_noise S n N U m E₁ E₂ c Z).martingale_integrable := by
    rw [hF']
    exact hfin.box (membership_in_module_structure _)
  have hD := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.superadditive {proportional_entries_from (K := positive_valuation_set p) p v} (fun _ => x) conjugate_orbit_finite (membership_in_module_structure (c • partition_block.neg_2 W B))
  rw [← h_frobenius_defect_eq] at hD
  have hD0 := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.superadditive (∅ : Finset (OnePoint (positive_valuation_set p))) (fun _ => x) hfin (membership_in_module_structure (c • partition_block.top W B))
  rw [← hF'] at hD0
  rw [martingale_type_via_monotone_linear_growth.energy_of_embedded] at hD hD0
  unfold martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration at hD hD0
  simp at hD hD0
  have h_l_exists : DependsOn L (I : Set pair_index_type_entropy_decomposition_determinant) := by
    obtain ⟨g, hg, rfl, rfl, -⟩ := hF
    intro ω ω' h
    have h2 := hI h
    simp only [pair_height_add, Prod.mk.injEq] at h2
    simp [linear_combination_of_evaluations, Fin.sum_univ_two, h2.1, h2.2]
  have hL : proper_analytic_action_data L := proper_analytic_action_data.prod_fst_x (cone_relation.lin_indep_pair_nonzero hE hF)
  have h_witness_39 : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have hx := integrability_of_bounded_measurable (n := n) h_witness_39 h1b
  have hoff : all_steps_in_complement_family W J (mollifier_function_construction S n (truncate_at_j n (U.indicator 1)) L) :=
    ((evaluation_satisfies_independence S hx hL).indep_implies_determined h_l_exists).identity_lift_in_equivalence_class hIJ.symm
  have hon : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J (partition_block.neg_2 W B) := modular_pair_constructions.membership_iff_modular_pair_constructions.1 (partition_block.top_tree_pullback_submodule (W := W) B).2
  have h0 : fin_sum_inclusion (partition_block.neg_2 W B) (mollifier_function_construction S n (truncate_at_j n (U.indicator 1)) L) = 0 :=
    bilinear_form_vanishes_property_span (partition_block.valid_implies_well_formed (W := W) B).2 hon hoff
  have hip : fin_sum_inclusion x (c • partition_block.neg_2 W B) = 0 := by
    rw [h_x_def, inner_smul_right_normed_cone_structure, inner_smul_left_nnreal, hermitian_trace_form_symmetric, h0]
    simp
  linarith

end additive_combinatorics_sieve.difference_operator_inequalities
