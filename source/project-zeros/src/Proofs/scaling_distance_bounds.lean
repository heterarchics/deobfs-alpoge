module
public import Proofs.decomposition_strategy_data
public import Proofs.additive_energy_zmod
public import Proofs.pairing_convexity_zmod
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.admissible_density_projection
public import Proofs.group_action_independence
public import Proofs.inner_product_boxplus_ops

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {to_onnf_abbrev : Parameters} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

namespace measure_step_function

theorem cone_property_additive {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a) (hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n b) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (a + b) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, h_bound_exists, hz'⟩ := hb
  refine ⟨fun j => (hm j).add (hm' j), ⟨B + B', fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.add_apply]; exact add_le_add (hB j μ) (hB' j μ)
  · simp only [Pi.add_apply]; exact add_le_add (hanti j μ) (h_bound_exists j μ)
  · funext μ; simp [hz j hj, hz' j hj]

theorem scalar_mul_preserves_bound {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a) (t : ℝ≥0) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem add_closed_closure_and_scaling_lemmas_3 {to_onnf_abbrev : Parameters} {a b : ℕ → ℝ → ℝ≥0} (ha : to_onnf_abbrev.consistent_weighting a) (hb : to_onnf_abbrev.consistent_weighting b) :
    to_onnf_abbrev.consistent_weighting (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

theorem scaling_preserves_property_b {to_onnf_abbrev : Parameters} {a : ℕ → ℝ → ℝ≥0} (ha : to_onnf_abbrev.consistent_weighting a) (t : ℝ≥0) :
    to_onnf_abbrev.consistent_weighting (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

theorem half_sum_bounded_by_top {a b top : ℕ → ℝ → ℝ≥0} (ha : ∀ j μ, a j μ ≤ top j μ) (hb : ∀ j μ, b j μ ≤ top j μ) :
    ∀ j μ, ((1 / 2 : ℝ≥0) • (a + b)) j μ ≤ top j μ := by
  intro j μ
  have h := add_le_add (ha j μ) (hb j μ)
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  calc (1 / 2 : ℝ≥0) * (a j μ + b j μ) ≤ (1 / 2 : ℝ≥0) * (top j μ + top j μ) := by gcongr
    _ = top j μ := by rw [← two_mul, ← mul_assoc]; norm_num

theorem weight_formula_mid_range (H : mirror_pair_structure w sc to_onnf_abbrev q q' p g g' top lam) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have eval_sum_result : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have iterated_tower_bounds_2 : (2 : ℝ) ≤ sc.T := le_trans (show (2 : ℝ) ≤ 10 by norm_num) (eval_sum_result.trans H.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1)
  have valuation_subring_integral : 0 < sc.T := by linarith
  set M : ℝ := max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) with hM
  have hM1 : 1 ≤ M := le_trans (Real.one_le_exp (by positivity)) (le_max_right _ _)
  have hcM : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have hpos : (0 : ℝ) < ⌈M⌉₊ := by linarith
  refine ⟨⌈M⌉₊, by exact_mod_cast hpos, le_trans (le_max_left _ _) hcM, ?_, ?_⟩
  · calc sc.T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (sc.T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log ⌈M⌉₊ := Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hcM)
  · have hc : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
      have := Nat.ceil_lt_add_one (show 0 ≤ M by linarith); linarith
    have zero_character_bounded_denominator : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
    have h_log_nonneg_16 : Real.log M ≤ sc.T ^ (1 / 2000 : ℝ) + 10 * Real.log sc.T := by
      rcases max_cases ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [hM, h, Real.log_mul zero_character_bounded_denominator (pow_pos valuation_subring_integral 10).ne', Real.log_pow]; push_cast; linarith [H.nonzero_label]
      · rw [hM, h, Real.log_exp]; linarith
    have h_log_two_nonneg : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) iterated_tower_bounds_2
    calc Real.log ⌈M⌉₊ ≤ Real.log (2 * M) := Real.log_le_log hpos hc
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) (by linarith)
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [H.beta_T_bounds]

end measure_step_function

open measure_step_function

theorem distance_bound_three_times (H : mirror_pair_structure w sc to_onnf_abbrev q q' p g g' top lam)
    {ζ₁ : structure_with_cell_distance_bound w sc q (p + (1 - lam) • g')} {ζ₂ : structure_with_cell_distance_bound w sc q' g} {h_height_fn : structure_with_cell_distance_bound w sc q p}
    {special_elem : structure_with_cell_distance_bound w sc q ((1 - lam) • g')} {h_cell_distance_bound : structure_with_cell_distance_bound w sc q' ((1 - lam) • g)}
    (hζ₁ : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ₁) (hζ₂ : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ₂) (h_rank_bound_2 : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_height_fn) (special_elements : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main special_elem) (hbound_2 : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_cell_distance_bound)
    {Z : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} (h_subset_4 : uniform_random_variable fun o => (Z o, X' o)) :
    dist ((ζ₁.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂ lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X')
      ((h_height_fn.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') ⊞₂ (special_elem.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_cell_distance_bound.Y X')) ≤
      3 * zmod_equidistribution_main.sieve_decay_power sc 2 := by
  classical
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := independent_family_measure.indep_fst h_subset_4
  have hX' : uniform_random_variable X' := independent_family_measure.pair_independent_snd h_subset_4
  have h_indep_z_x : Indep Z X' := ((indep_pair_iff_probabilistic_independence_bounds_3).1 h_subset_4).2.2
  obtain ⟨hermitian_diag_result, hYX⟩ := Indep.rel_update one_point_weighted_sum_probabilistic_independence_bounds h_indep_z_x (fun x : ZMod q' => Equiv.subRight (((x.val : ℕ)) : ZMod q))
  change uniform_random_variable (fun o => Z o - ((X' o).val : ZMod q)) at hermitian_diag_result
  change Indep (fun o => Z o - ((X' o).val : ZMod q)) X' at hYX
  set Y : product_finite_type → ZMod q := fun o => Z o - ((X' o).val : ZMod q) with hY
  set W := w.A.toadmissible_structure_entropy_decomposition_determinant with hW
  have hc1 : (1 - lam) ≤ 1 := tsub_le_self
  obtain ⟨Q, h_log_height_nonneg_2, h_mem_3, hq_bound, h_log_bound_24⟩ := weight_formula_mid_range H
  haveI : NeZero Q := ⟨h_log_height_nonneg_2.ne'⟩
  have eval_sum_result : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (show (1 : ℝ) ≤ 10 by norm_num) (eval_sum_result.trans H.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1)
  have h_cov_2 : (q' : ℝ) * sc.T ^ 10 ≤ Q :=
    H.qq.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg q) (one_le_pow₀ analytic_approx)) h_mem_3)
  obtain ⟨sp, sg, h_witness_32, -⟩ := H.iterative_join
  obtain ⟨constant_x_pow_p_minus_1, tg, tg', -⟩ := H.tiles
  have hu : ∀ j μ, (p + (1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using H.le_top j μ
  have hp : ∀ j μ, p j μ ≤ top j μ := fun j μ =>
    le_trans (by simp only [Pi.add_apply]; exact le_add_of_nonneg_right (by positivity)) (hu j μ)
  have hf : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ =>
    le_trans (by simp only [Pi.add_apply]; exact le_add_of_nonneg_left (by positivity)) (hu j μ)
  have h_g_le_top : ∀ j μ, g' j μ ≤ top j μ := fun j μ => by
    rcases H.g_binary_valued j μ with h0 | h1
    · rw [h0]; positivity
    · have h := H.le_top j μ
      rw [H.intersection_equals_adjoint_range j μ (by rw [h1]; exact one_ne_zero), h1, mul_one, add_tsub_cancel_of_le H.node_weight_log_bound] at h
      rw [h1]; exact h
  have hgtop : ∀ j μ, g j μ ≤ top j μ := fun j μ => (H.g_le_b j μ).trans (h_g_le_top j μ)
  have hcg : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ =>
    le_trans (by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_of_le_one_left (by positivity) hc1) (hgtop j μ)
  have sup : ∀ a : ℕ → ℝ → ℝ≥0, additive_combinatorics_sieve.decreasing_truncated_sequence_prop sc.n a → to_onnf_abbrev.consistent_weighting a → (∀ j μ, a j μ ≤ top j μ) →
      Nonempty (w.field_sieve_data sc Q a) ∧ (∃ ζ : structure_with_cell_distance_bound w sc q a, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ) ∧ (∃ ζ : structure_with_cell_distance_bound w sc q' a, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ) :=
    fun a property_B_monotone_in_R ta ha => ⟨(H.theorem_sieve_with_prime_q0 a property_B_monotone_in_R ta ha).1 Q hq_bound h_log_bound_24, (H.theorem_sieve_with_prime_q0 a property_B_monotone_in_R ta ha).2.1, (H.theorem_sieve_with_prime_q0 a property_B_monotone_in_R ta ha).2.2⟩
  have value_group_s := cone_property_additive sp (scalar_mul_preserves_bound h_witness_32 (1 - lam))
  have unit_type_decidable := add_closed_closure_and_scaling_lemmas_3 constant_x_pow_p_minus_1 (scaling_preserves_property_b tg' (1 - lam))
  have h_sup_bound_2 := sup p sp constant_x_pow_p_minus_1 hp
  have h_smul_sup_bound := sup _ (scalar_mul_preserves_bound h_witness_32 (1 - lam)) (scaling_preserves_property_b tg' (1 - lam)) hf
  have h_sup_value := sup _ value_group_s unit_type_decidable hu
  have sup_bound := sup _ (scalar_mul_preserves_bound value_group_s _) (scaling_preserves_property_b unit_type_decidable _) (half_sum_bounded_by_top hp hf)
  have h_sup_bound := sup _ (scalar_mul_preserves_bound (cone_property_additive value_group_s sp) _) (scaling_preserves_property_b (add_closed_closure_and_scaling_lemmas_3 unit_type_decidable constant_x_pow_p_minus_1) _) (half_sum_bounded_by_top hu hp)
  have S_2 := sup _ (scalar_mul_preserves_bound (cone_property_additive value_group_s (scalar_mul_preserves_bound h_witness_32 (1 - lam))) _)
    (scaling_preserves_property_b (add_closed_closure_and_scaling_lemmas_3 unit_type_decidable (scaling_preserves_property_b tg' (1 - lam))) _) (half_sum_bounded_by_top hu hf)
  have h_sup_bound_4 := sup g sg tg hgtop
  have smul_sup_bound := sup _ (scalar_mul_preserves_bound sg (1 - lam)) (scaling_preserves_property_b tg (1 - lam)) hcg
  have h_sup_approx := sup _ (scalar_mul_preserves_bound (cone_property_additive sg (scalar_mul_preserves_bound sg (1 - lam))) _)
    (scaling_preserves_property_b (add_closed_closure_and_scaling_lemmas_3 tg (scaling_preserves_property_b tg (1 - lam))) _) (half_sum_bounded_by_top hgtop hcg)
  have hA := zmod_equidistribution_main.additive_energy_bound_zmod_equidistribution_main h_mem_3 h_log_bound_24 H.main_hypothesis_implies_conclusion_main_hypothesis_bundle h_sup_bound_2.1.some h_smul_sup_bound.1.some h_sup_value.1.some sup_bound.1.some sup_bound.2.1.choose_spec
    h_sup_bound.1.some h_sup_bound.2.1.choose_spec S_2.1.some S_2.2.1.choose_spec h_rank_bound_2 special_elements hζ₁ Y hermitian_diag_result
  change dist (h_height_fn.Y Y ⊞₂ special_elem.Y Y) (ζ₁.Y Y) ≤ zmod_equidistribution_main.sieve_decay_power sc 2 at hA
  have hS := zmod_equidistribution_main.convex_combination_bound_zmod_equidistribution_main (1 - lam) h_cov_2 h_log_bound_24 H.main_hypothesis_implies_conclusion_main_hypothesis_bundle h_sup_bound_4.1.some smul_sup_bound.1.some h_sup_approx.1.some h_sup_approx.2.2.choose_spec hζ₂ hbound_2 X' hX'
  change dist ((1 - lam) • ζ₂.Y X') (h_cell_distance_bound.Y X') ≤ _ at hS
  have upper_half_digit : (h_height_fn.Y Y).step_mean = 0 := h_height_fn.mean Y hermitian_diag_result
  have reduction_maps_element_into_image : (special_elem.Y Y).step_mean = 0 := special_elem.mean Y hermitian_diag_result
  have intermediate_submodule_existence : (h_height_fn.Y Y ⊞₂ special_elem.Y Y).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, upper_half_digit, reduction_maps_element_into_image, add_zero]
  have fa : stabilizer_of_coloring Y (h_height_fn.Y Y) := h_height_fn.fix Y hermitian_diag_result
  have fb : stabilizer_of_coloring Y (special_elem.Y Y) := special_elem.fix Y hermitian_diag_result
  have paired_weight_bracket_h_e_op_o : stabilizer_of_coloring X' (h_cell_distance_bound.Y X') := h_cell_distance_bound.fix X' hX'
  have mF : (lam • kernel_quotient_path_construction W X').step_mean = 0 := spectral_character_approximation.approximation_data_field_sieve_construction.mean_zero_smul_tower lam X' hX'
  have main_upper_bound_expression : stabilizer_of_coloring X' (lam • kernel_quotient_path_construction W X') := weighted_triple_approximation.scalar_mul_preserves_vanishing (W_Z_satisfies_predicate hX'.1) lam
  have e1 := (pythagorean_indep_families (W := W) hYX (zero_norm_implies_special_property upper_half_digit) (zero_norm_implies_special_property reduction_maps_element_into_image) (zero_norm_implies_special_property intermediate_submodule_existence) fa fb main_upper_bound_expression paired_weight_bracket_h_e_op_o).2.2
  have e2 := (dist_add_indep_eq (W := W) hYX (zero_norm_implies_special_property intermediate_submodule_existence) (weighted_triple_approximation.indep_add_mem fa fb) paired_weight_bracket_h_e_op_o main_upper_bound_expression).2
  have key : (h_height_fn.Y Y ⊞₂ lam • kernel_quotient_path_construction W X') ⊞₂ (special_elem.Y Y ⊞₂ h_cell_distance_bound.Y X') =
      ((h_height_fn.Y Y ⊞₂ special_elem.Y Y) ⊞₂ h_cell_distance_bound.Y X') ⊞₂ lam • kernel_quotient_path_construction W X' := by
    rw [e1, op_commutativity (lam • kernel_quotient_path_construction W X') (h_cell_distance_bound.Y X'), e2]
  rw [key]
  have valuation_subring_integral : (0 : ℝ) ≤ sc.T := by linarith
  have he0 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 2 := Real.rpow_nonneg valuation_subring_integral _
  have h_geom_decay_ne_zero : ((1 - lam : ℝ≥0) : ℝ) ≤ 1 := by simpa using NNReal.coe_le_coe.2 hc1
  calc _ ≤ dist (ζ₁.Y Y ⊞₂ (1 - lam) • ζ₂.Y X') ((h_height_fn.Y Y ⊞₂ special_elem.Y Y) ⊞₂ h_cell_distance_bound.Y X') := weighted_triple_approximation.binary_op_lipschitz_left _ _ _
    _ ≤ dist (ζ₁.Y Y) (h_height_fn.Y Y ⊞₂ special_elem.Y Y) + dist ((1 - lam) • ζ₂.Y X') (h_cell_distance_bound.Y X') := op_lipschitz _ _ _ _
    _ ≤ zmod_equidistribution_main.sieve_decay_power sc 2 + (1 + ((1 - lam : ℝ≥0) : ℝ)) * zmod_equidistribution_main.sieve_decay_power sc 2 := add_le_add (by rw [dist_comm]; exact hA) hS
    _ ≤ 3 * zmod_equidistribution_main.sieve_decay_power sc 2 := by nlinarith [mul_nonneg (sub_nonneg.2 h_geom_decay_ne_zero) he0]

end spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation
