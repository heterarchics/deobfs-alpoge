module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.sieve_main_estimate_3
public import Proofs.locality_smoothed_measure
public import Proofs.approximation_transfer_2
public import Proofs.box_reduction_bounds
public import Proofs.union_measure_bounds
public import Proofs.main_distance_bound_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

def main_approximation_prop : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure Q q_one_2 Q₂ select_dimension : ℕ} [NeZero integral_fixed_point_structure] [NeZero Q] [NeZero q_one_2] [NeZero Q₂] [NeZero select_dimension],
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q ≤ integral_fixed_point_structure → 4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q₂ ≤ q_one_2 →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h * sc.T ^ 2 * Q ≤ Q₂ →
    h_real_value ≤ Real.log integral_fixed_point_structure → Real.log integral_fixed_point_structure ≤ US → h_real_value ≤ Real.log q_one_2 → Real.log q_one_2 + 10 * Real.log sc.T ≤ US →
    ∀ J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η), ∀ J₂ : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc q_one_2 ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η),
      ∀ (v : Fin 3) (A : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂) (B' : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q)
          (Z : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension), uniform_random_variable (fun o => (A o, (B' o, Z o))) →
          dist (((half_sum_def (some (three_point_finset v)) Q₂ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J₂ x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y A) ⊞₂ ((half_sum_def (some (three_point_finset v)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => zmod_shift_add (B' o) (Z o)))) (((half_sum_def (some (three_point_finset v)) Q₂ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J₂ x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y A) ⊞₂ ((half_sum_def (some (three_point_finset v)) Q₂ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J₂ x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => zmod_shift_add (A o) (zmod_shift_add (B' o) (Z o))))) ≤ C * zmod_equidistribution_main.sieve_decay_power sc 5 * Real.sqrt (Fintype.card (integral_section_main Φ β r) : ℝ)

set_option maxHeartbeats 800000 in
theorem rel_update : main_approximation_prop := by
  obtain ⟨large_bound_formula, hK⟩ := spectral_character_approximation.main_sieve_estimate.main_approximation_existence.v_exists_c_main_estimate
  obtain ⟨conditional_weight_function, CP, hP⟩ := depth_congruence.main_distance_bound_proof
  refine ⟨max large_bound_formula conditional_weight_function, 4 + |CP|, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc integral_fixed_point_structure Q q_one_2 Q₂ select_dimension _ _ _ _ _ hN hR bounded_section_degree term_cvlogn hY h_transpose_mul_inv hl h_remaining_38 hl₂ h_fixed_point
    J J₂ v A B' Z hU
  have hRK := hR.mono (le_max_left large_bound_formula conditional_weight_function)
  have algebra_map_injective_2 := hR.mono (le_max_right large_bound_formula conditional_weight_function)
  have eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc := hR.env.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have log_bound_us : Real.log q_one_2 ≤ US := by linarith
  set B : product_finite_type → canonical_submodule_pair.Box (fun _ : integral_section_main Φ β r => Q) := fun o => zmod_shift_add (B' o) (Z o) with b_def
  have hAB : uniform_random_variable fun o => (A o, B o) := by
    let e : (canonical_submodule_pair.Box (fun _ : integral_section_main Φ β r => Q₂)) × ((canonical_submodule_pair.Box (fun _ : integral_section_main Φ β r => Q)) ×
        (canonical_submodule_pair.Box (fun _ : integral_section_main Φ β r => select_dimension))) ≃
        ((canonical_submodule_pair.Box (fun _ : integral_section_main Φ β r => Q₂)) × (canonical_submodule_pair.Box (fun _ : integral_section_main Φ β r => Q))) ×
          (canonical_submodule_pair.Box (fun _ : integral_section_main Φ β r => select_dimension)) :=
      { toFun := fun p => ((p.1, zmod_shift_add p.2.1 p.2.2), p.2.2)
        invFun := fun p => (p.1.1, (fun α => p.1.2 α - ((p.2 α).val : ZMod Q), p.2))
        left_inv := fun p => Prod.ext rfl (Prod.ext (funext fun α => by simp [zmod_shift_add]) rfl)
        right_inv := fun p => Prod.ext (Prod.ext rfl (funext fun α => by simp [zmod_shift_add])) rfl }
    have h2 : uniform_random_variable fun o => ((A o, B o), Z o) := uniform_random_variable.comp hU (probabilistic_independence_bounds.equiv_is_valid e)
    exact ((indep_pair_iff_probabilistic_independence_bounds_3 (E := fun o => (A o, B o)) (E' := Z)).1 h2).1
  have hA : uniform_random_variable A := ((indep_pair_iff_probabilistic_independence_bounds_3 (E := A) (E' := B)).1 hAB).1
  have hB : uniform_random_variable B := ((indep_pair_iff_probabilistic_independence_bounds_3 (E := A) (E' := B)).1 hAB).2.1
  have hAB' : uniform_random_variable fun o => zmod_shift_add (A o) (B o) :=
    pairwise_independent_sum hAB (fun b : canonical_submodule_pair.Box (fun _ : integral_section_main Φ β r => Q) => fun α => ((b α).val : ZMod Q₂))
  by_cases omega1_relation : Fintype.card (integral_section_main Φ β r) = 0
  · haveI : IsEmpty (integral_section_main Φ β r) := Fintype.card_eq_zero_iff.mp omega1_relation
    rw [weighted_indicator_approximation.subsingleton_index_vanishes _ A hA, weighted_indicator_approximation.subsingleton_index_vanishes _ B hB,
      weighted_indicator_approximation.subsingleton_index_vanishes _ _ hAB', dist_self]
    simp [omega1_relation]
  have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr omega1_relation)
  obtain ⟨h_approx_field, h_step_mean⟩ := hK hN hRK hl h_remaining_38 J
  obtain ⟨sieve_mono_result, mono_result_3⟩ := hK hN hRK hl₂ log_bound_us J₂
  clear hK
  have hρ : ((total_step_count β r : ℝ≥0) : ℝ) ≠ 0 := by
    have : total_step_count β r ≠ 0 := by
      unfold total_step_count
      have := hN.h_r_ge_one_2
      omega
    exact_mod_cast this
  have box_extension_bound : ∀ {q q_var : ℕ} [NeZero q] [NeZero q_var]
      (matrix_bundle_2 : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc q_var ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η))
      (approx_conditions_holds : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc q_var (spectral_character_approximation.main_sieve_estimate.main_approximation_existence.matrix_to_function_main_approximation_existence h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))),
      matrix_word_data.corner_distance_structure (approximation_data_field_sieve_construction.smul (total_step_count β r : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun x => (matrix_bundle_2 x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) approx_conditions_holds)
          ((total_step_count β r : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r))) →
        matrix_word_data.corner_distance_structure (half_sum_def (Φ := Φ) (β := β) (r := r) (some (three_point_finset v)) q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (matrix_bundle_2 x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
          (approximation_data_field_sieve_construction.smul ((total_step_count β r : ℝ≥0)⁻¹)
            (sieve_equidistribution.indicator_map (fun _ : integral_section_main Φ β r => q) (some (three_point_finset v)) (2 * r : ℝ≥0) (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) approx_conditions_holds)))
          (zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r))) := by
    intro q q_var _ _ matrix_bundle_2 approx_conditions_holds h_mem_10 X hX
    have hn := matrix_word_data.corner_distance_structure.smul ((total_step_count β r : ℝ≥0)⁻¹)
      (sieve_equidistribution.transform_preserves_approximation (q' := fun _ : integral_section_main Φ β r => q) (some (three_point_finset v)) (2 * r : ℝ≥0) h_mem_10)
    have rho_pow_pos : (total_step_count β r : ℝ) ≠ 0 := by exact_mod_cast hρ
    refine (hn X hX).trans (le_of_eq ?_)
    rw [NNReal.coe_inv, NNReal.coe_natCast, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ rho_pow_pos, one_mul]
  have hS := hP hN algebra_map_injective_2 bounded_section_degree term_cvlogn hY h_transpose_mul_inv hl h_remaining_38 hl₂ log_bound_us h_approx_field sieve_mono_result v A B hAB
  clear hP
  set ring_hom_comp : ℝ≥0 := (total_step_count β r : ℝ≥0)⁻¹ with h_roots_2
  set x₂ := (sieve_equidistribution.indicator_map (fun _ : integral_section_main Φ β r => Q₂) (some (three_point_finset v)) (2 * r : ℝ≥0) (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) sieve_mono_result)).Y A
  set y₁ := (sieve_equidistribution.indicator_map (fun _ : integral_section_main Φ β r => Q) (some (three_point_finset v)) (2 * r : ℝ≥0) (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) h_approx_field)).Y B
  set y₂ := (sieve_equidistribution.indicator_map (fun _ : integral_section_main Φ β r => Q₂) (some (three_point_finset v)) (2 * r : ℝ≥0)
    (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) sieve_mono_result)).Y (fun o => zmod_shift_add (A o) (B o))
  have rho_cont_diff : (ring_hom_comp : ℝ) ≤ 1 := by
    rw [h_roots_2, NNReal.coe_inv]
    refine inv_le_one_of_one_le₀ ?_
    have : 1 ≤ total_step_count β r := by
      unfold total_step_count
      have := hN.h_r_ge_one_2
      omega
    exact_mod_cast this
  have hmid : dist (ring_hom_comp • x₂ ⊞₂ ring_hom_comp • y₁) (ring_hom_comp • x₂ ⊞₂ ring_hom_comp • y₂) ≤ |CP| * zmod_equidistribution_main.sieve_decay_power sc 5 := by
    rw [← normed_smul_metric_space.smul_dist_add, ← normed_smul_metric_space.smul_dist_add, normed_smul_metric_space.dist_smul_eq_mul_dist_v2]
    have h0 : 0 ≤ dist (x₂ ⊞₂ y₁) (x₂ ⊞₂ y₂) := dist_nonneg
    calc (ring_hom_comp : ℝ) * dist (x₂ ⊞₂ y₁) (x₂ ⊞₂ y₂) ≤ 1 * dist (x₂ ⊞₂ y₁) (x₂ ⊞₂ y₂) :=
          mul_le_mul_of_nonneg_right rho_cont_diff h0
      _ ≤ CP * zmod_equidistribution_main.sieve_decay_power sc 5 := by rw [one_mul]; exact hS
      _ ≤ |CP| * zmod_equidistribution_main.sieve_decay_power sc 5 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by linarith) _)
  have h_tail_sum_le_3 : zmod_equidistribution_main.sieve_decay_power sc 1 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_e_sq_le_iterate : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := Real.rpow_nonneg (by linarith) _
  set M := Real.sqrt (Fintype.card (integral_section_main Φ β r) : ℝ) with hM
  set a := (half_sum_def (Φ := Φ) (β := β) (r := r) (some (three_point_finset v)) Q₂ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J₂ x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y A
    with ha
  set b := (half_sum_def (Φ := Φ) (β := β) (r := r) (some (three_point_finset v)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y B
    with hb
  set c := (half_sum_def (Φ := Φ) (β := β) (r := r) (some (three_point_finset v)) Q₂ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J₂ x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y
    (fun o => zmod_shift_add (A o) (B o)) with hc
  have n₁ : dist b (ring_hom_comp • y₁) ≤ zmod_equidistribution_main.sieve_decay_power sc 1 * M := box_extension_bound J h_approx_field h_step_mean B hB
  have n₂ : dist a (ring_hom_comp • x₂) ≤ zmod_equidistribution_main.sieve_decay_power sc 1 * M := box_extension_bound J₂ sieve_mono_result mono_result_3 A hA
  have n₃ : dist c (ring_hom_comp • y₂) ≤ zmod_equidistribution_main.sieve_decay_power sc 1 * M := box_extension_bound J₂ sieve_mono_result mono_result_3 _ hAB'
  have h_e_le_m : zmod_equidistribution_main.sieve_decay_power sc 1 * M ≤ zmod_equidistribution_main.sieve_decay_power sc 5 * M := mul_le_mul_of_nonneg_right h_tail_sum_le_3 (Real.sqrt_nonneg _)
  have valuation_integrality_spectral_2 : |CP| * zmod_equidistribution_main.sieve_decay_power sc 5 ≤ |CP| * (zmod_equidistribution_main.sieve_decay_power sc 5 * M) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h_e_sq_le_iterate hM1) (abs_nonneg _)
  have hsplit : (4 + |CP|) * zmod_equidistribution_main.sieve_decay_power sc 5 * M = 4 * (zmod_equidistribution_main.sieve_decay_power sc 5 * M) + |CP| * (zmod_equidistribution_main.sieve_decay_power sc 5 * M) := by ring
  calc dist (a ⊞₂ b) (a ⊞₂ c)
      ≤ dist (a ⊞₂ b) (ring_hom_comp • x₂ ⊞₂ ring_hom_comp • y₁) + dist (ring_hom_comp • x₂ ⊞₂ ring_hom_comp • y₁) (ring_hom_comp • x₂ ⊞₂ ring_hom_comp • y₂) +
          dist (ring_hom_comp • x₂ ⊞₂ ring_hom_comp • y₂) (a ⊞₂ c) := dist_triangle4 _ _ _ _
    _ ≤ (dist a (ring_hom_comp • x₂) + dist b (ring_hom_comp • y₁)) + |CP| * zmod_equidistribution_main.sieve_decay_power sc 5 +
          (dist (ring_hom_comp • x₂) a + dist (ring_hom_comp • y₂) c) :=
        add_le_add_three (normed_smul_metric_space.op_lipschitz _ _ _ _) hmid (normed_smul_metric_space.op_lipschitz _ _ _ _)
    _ ≤ (4 + |CP|) * zmod_equidistribution_main.sieve_decay_power sc 5 * M := by
        rw [dist_comm (ring_hom_comp • x₂) a, dist_comm (ring_hom_comp • y₂) c, hsplit]
        linarith

end spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds
