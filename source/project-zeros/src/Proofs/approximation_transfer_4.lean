module

public import Proofs.box_approximation_construction
public import Proofs.sieve_hypothesis_bundle
public import Proofs.sieve_main_estimate_3
public import Proofs.good_point_box_construction
public import Proofs.monotone_approximability_radius
public import Proofs.tower_measure_compatibility
public import Proofs.locality_smoothed_measure
public import Proofs.sieve_equidistribution_estimate
public import Proofs.sieve_approximation_bounds_5
public import Proofs.crt_foldr_sum_identity
public import Proofs.multicomplex_approximation
public import Proofs.approximation_transfer_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.main_approximation_existence.approximation_transitivity_and_smul

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem distance_triangle {Γ : Type} [Fintype Γ] {y y' y'' : approximation_data_field_sieve_construction w Γ} {e e' : ℝ} (h : corner_distance_structure y y' e)
    (h' : corner_distance_structure y' y'' e') : corner_distance_structure y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem approx_error_monotone {Γ : Type} [Fintype Γ] {y y' : approximation_data_field_sieve_construction w Γ} {e e' : ℝ} (h : corner_distance_structure y y' e) (he : e ≤ e') :
    corner_distance_structure y y' e' := fun X hX => (h X hX).trans he

theorem scalar_mul_sum_commutes {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • span_of_finset_pairwise s x = span_of_finset_pairwise s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3 c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [normed_smul_metric_space.smul_dist_add, ih]

theorem smul_product_swap {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)] {Γ' : Type}
    [Fintype Γ'] (c : ℝ≥0) (f : Γ' → ∀ α, Γ α) (hf : uniform_fiber_cardinality f) (G : ∀ α, approximation_data_field_sieve_construction w (Γ α)) :
    corner_distance_structure (approximation_data_field_sieve_construction.smul c (preimage_2 f hf (approximation_data_field_sieve_construction.iInf_mem_x G))) (preimage_2 f hf (approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.smul c (G α))) 0 := by
  intro X _
  show dist (c • span_of_finset_pairwise Finset.univ fun α => (G α).Y fun o => f (X o) α)
    (span_of_finset_pairwise Finset.univ fun α => c • (G α).Y fun o => f (X o) α) ≤ 0
  rw [scalar_mul_sum_commutes, dist_self]

theorem injective_map_pi_approximation {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) (f : Γ' → Γ) (hf : uniform_fiber_cardinality f) (z : Fin k → approximation_data_field_sieve_construction w Γ) :
    corner_distance_structure (matrix_word_data.to_multilinear_map hν pt t R fun v => preimage_2 f hf (z v)) (preimage_2 f hf (matrix_word_data.to_multilinear_map hν pt t R z)) 0 := by
  intro X _
  exact (dist_self _).le

end spectral_character_approximation.main_sieve_estimate.main_approximation_existence.approximation_transitivity_and_smul

namespace spectral_character_approximation.main_sieve_estimate.main_approximation_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

theorem main_approximation_existence_2 : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure Q : ℕ} [NeZero integral_fixed_point_structure] [NeZero Q] {R₀ : ℕ},
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 → parameter_structure_modular_frame_parameters β r sc h_real_value US integral_fixed_point_structure Q →
    scaled_height h * total_step_count β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ (J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η))
      (h_approx_field : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure (matrix_to_function_main_approximation_existence h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))),
      corner_distance_structure (approximation_data_field_sieve_construction.smul (total_step_count β r : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) h_approx_field)
          ((total_step_count β r : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r))) →
        corner_distance_structure (combine_box_elements h Q R₀ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
          (matrix_word_data.preimage_2 (zmod_product_reindex β r Φ Q) (matrix_word_data.equiv_is_valid _)
            (approximation_data_field_sieve_construction.iInf_mem_x fun α => block_diagonal_matrix_house_bound_infrastructure h η β r k₀ Q h_approx_field α)) (zmod_equidistribution_main.sieve_decay_power sc 6) := by
  obtain ⟨vec_to_int, height_sum_bound_5⟩ := v_exists_c_extended_estimate
  refine ⟨max vec_to_int 1, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc integral_fixed_point_structure Q _ _ R₀ hN hR hS hR₀ h_last_11 J h_approx_field left_kernel_of_one_minus_eps
  obtain ⟨-, -, -, h_coeff_filter⟩ := height_sum_bound_5 hN (hR.mono (le_max_left vec_to_int 1)) hS J
  have eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc := hR.env.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_pow_bound_13 : (2 : ℝ) ≤ (total_step_count β r : ℝ) := by
    have : 2 ≤ total_step_count β r := by unfold total_step_count; have := hN.h_r_ge_one_2; omega
    exact_mod_cast this
  have height_product_bound : sc.T ≤ h := by
    have h1 : sc.T ^ (max vec_to_int 1) ≤ h := hR.env.t_upper_bound
    have h2 : sc.T ≤ sc.T ^ (max vec_to_int 1) := le_self_pow₀ analytic_approx (by omega)
    linarith
  have height_of_finite_family_nonneg : 0 ≤ scaled_height h * total_step_count β r := by unfold scaled_height; have := hN.h_pos; positivity
  have pred_trace : ((Real.toNNReal (scaled_height h * total_step_count β r) : ℝ≥0) : ℝ) = scaled_height h * total_step_count β r := Real.coe_toNNReal _ height_of_finite_family_nonneg
  have h_tendsto_2 : sc.T ≤ ((Real.toNNReal (scaled_height h * total_step_count β r) : ℝ≥0) : ℝ) := by
    rw [pred_trace]; unfold scaled_height; nlinarith
  have h_t_pos : (0 : ℝ≥0) < Real.toNNReal (scaled_height h * total_step_count β r) := by
    have : (0 : ℝ) < ((Real.toNNReal (scaled_height h * total_step_count β r) : ℝ≥0) : ℝ) := by linarith
    exact_mod_cast this
  set t : ℝ≥0 := Real.toNNReal (scaled_height h * total_step_count β r) with t_def
  have log_bound_32 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast h_t_pos
  have hG₀ : sc.G ^ 2 ≤ (R₀ : ℝ) / t := by
    rw [le_div_iff₀ log_bound_32, pred_trace]; nlinarith [sq_nonneg sc.G]
  have hGK : sc.G ^ 2 ≤ (ceiling_bound_plus_two h β r sc : ℝ) / t := by
    rw [le_div_iff₀ log_bound_32, pred_trace]
    have hc := Nat.le_ceil (scaled_height h * total_step_count β r * sc.G ^ 2)
    have : (ceiling_bound_plus_two h β r sc : ℝ) = (⌈scaled_height h * total_step_count β r * sc.G ^ 2⌉₊ : ℝ) + 2 := by
      unfold ceiling_bound_plus_two; push_cast; ring
    rw [this]; nlinarith
  set M : ℕ := Fintype.card (integral_section_main Φ β r) with matrix_def_proof
  have kt_bound : (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.size_le_t_pow
  have hK1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow analytic_approx (by norm_num)
  have b_mul_m_eq_one : Fintype.card (Φ × Fin (r + 1)) ≤ M :=
    Fintype.card_le_of_surjective Prod.fst fun a => ⟨(a, 0), rfl⟩
  have hz : ∀ (v : Fin 3) (α : Φ × Fin (r + 1)), approximable_by_ball (approximation_data_field_sieve_construction.smul ((total_step_count β r : ℝ≥0)⁻¹)
      (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (ceiling_step_count β r + 1) => Q) (some (three_point_finset v)) (2 * r : ℝ≥0)
        (sieve_equidistribution.scaled_zmod_module (Q := fun _ : Unit × Fin (ceiling_step_count β r + 1) => integral_fixed_point_structure) (2 * r : ℝ≥0) fun b => h_approx_field (α, b.2))))
      ((ceiling_bound_plus_two h β r sc : ℝ) / t) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
    intro v α
    haveI : Nonempty Φ := ⟨α.1⟩
    have h_card_bound_51 : ceiling_step_count β r + 2 * r + 1 ≤ M := by
      have e : M = Fintype.card Φ * (r + 1) * (ceiling_step_count β r + 1) := by
        rw [matrix_def_proof]; simp only [integral_section_main, Fintype.card_prod, Fintype.card_fin]
      have h1 : 1 ≤ Fintype.card Φ := Fintype.card_pos
      have h2 : 1 ≤ ceiling_step_count β r := Nat.ceil_pos.2 (by have := hN.beta_pos_x; have := hN.h_r_ge_one_2; positivity)
      rw [e]
      calc ceiling_step_count β r + 2 * r + 1 ≤ (r + 1) * (ceiling_step_count β r + 1) := by
            nlinarith [Nat.le_mul_of_pos_right r h2]
        _ ≤ Fintype.card Φ * (r + 1) * (ceiling_step_count β r + 1) := by
            rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ h1
    have h_card_bound_43 : ((ceiling_step_count β r : ℝ) + 2 * r + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have : ((ceiling_step_count β r : ℝ) + 2 * r + 1) ≤ (M : ℝ) := by exact_mod_cast h_card_bound_51
      linarith
    have boolean_component_weight : ∀ u : ℤ, some (three_point_finset v) = some u → |u| ≤ 2 := by
      intro u hu
      fin_cases v <;> simp [three_point_finset] at hu <;> subst hu <;> norm_num
    have h_inv_self_eq_eval : (((total_step_count β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      have : (1 : ℝ≥0) ≤ (total_step_count β r : ℝ≥0) := by
        have : (2 : ℝ≥0) ≤ (total_step_count β r : ℝ≥0) := by exact_mod_cast h_pow_bound_13
        exact le_trans (by norm_num) this
      exact_mod_cast inv_le_one_of_one_le₀ this
    have hρ : (((total_step_count β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) + (ceiling_step_count β r : ℕ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      push_cast at h_inv_self_eq_eval ⊢
      linarith
    have hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
      have hs := hS.2.2.2.2
      have h_tau_2 : 0 ≤ sc.τ * Q := mul_nonneg sc.tau_positive_2.le (Nat.cast_nonneg _)
      rcases le_or_gt 0 (10 * sc.Y ^ sc.n) with ha | ha
      · nlinarith
      · nlinarith
    have h_transpose_mul_inv : (Q : ℝ) ≤ integral_fixed_point_structure := by
      have hs := hS.1
      have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ ceiling_step_count β r := one_le_pow₀ (by norm_num)
      have h5 : (1 : ℝ) ≤ (ceiling_step_count β r + 1 : ℝ) := by linarith [(Nat.cast_nonneg (ceiling_step_count β r) : (0 : ℝ) ≤ _)]
      have reduction_coordinate_height_dichotomy : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
      have h7 : (1 : ℝ) ≤ (4 : ℝ) ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h4 h5) reduction_coordinate_height_dichotomy
      nlinarith
    have nonvanishing_log_representation : Real.log integral_fixed_point_structure + Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have q_pos_3 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
      have := Real.log_le_log q_pos_3 h_transpose_mul_inv
      linarith [hS.2.2.2.1]
    have hnm : (Fintype.card (Unit × Fin (ceiling_step_count β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
      have : (0 : ℝ) ≤ 2 * r := by positivity
      linarith
    exact main_sieve_estimate.monotone_approximability_radius.bounded_coeff_monotone_increasing
      (sieve_equidistribution.secondary_sieve_bound (Q := fun _ : Unit × Fin (ceiling_step_count β r + 1) => integral_fixed_point_structure)
        (Q' := fun _ : Unit × Fin (ceiling_step_count β r + 1) => Q) eval2_homogeneous_scaling_compatible_embedding_lifting (some (three_point_finset v)) boolean_component_weight (2 * r : ℝ≥0)
        ((total_step_count β r : ℝ≥0)⁻¹) hρ (fun b => h_approx_field (α, b.2)) (fun _ => hQ') (fun _ => nonvanishing_log_representation) hnm) hGK
  have h_witness_5 : ∀ i : Fin 3, corner_distance_structure (half_sum_def (Φ := Φ) (β := β) (r := r) (some (three_point_finset i)) Q
      (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
      (preimage_2 (zmod_product_reindex β r Φ Q) (matrix_word_data.equiv_is_valid _) (approximation_data_field_sieve_construction.iInf_mem_x fun α =>
        approximation_data_field_sieve_construction.smul ((total_step_count β r : ℝ≥0)⁻¹)
          (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (ceiling_step_count β r + 1) => Q) (some (three_point_finset i)) (2 * r : ℝ≥0)
            (sieve_equidistribution.scaled_zmod_module (Q := fun _ : Unit × Fin (ceiling_step_count β r + 1) => integral_fixed_point_structure) (2 * r : ℝ≥0) fun b => h_approx_field (α, b.2)))))
      (zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt M) := by
    intro i
    have e1 := corner_distance_structure.smul ((total_step_count β r : ℝ≥0)⁻¹)
      (sieve_equidistribution.transform_preserves_approximation (q' := fun _ : integral_section_main Φ β r => Q) (some (three_point_finset i)) (2 * r : ℝ≥0) left_kernel_of_one_minus_eps)
    have e2 := sieve_equidistribution.transform_preserves_approximation (q' := fun _ : integral_section_main Φ β r => Q) (some (three_point_finset i)) (2 * r : ℝ≥0)
      (normalization_structure.approximation_algebraic_identities.chinese_remainder_product_identity (q := fun _ : integral_section_main Φ β r => integral_fixed_point_structure)
        (fun x => approximation_data_field_sieve_construction.smul (((ceiling_step_count β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) (h_approx_field x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
    have eval_rename_sum_inr_eq_aeval_map := sieve_equidistribution.tower_compatibility_across_q_qprime (q := fun _ : integral_section_main Φ β r => integral_fixed_point_structure) (q' := fun _ : integral_section_main Φ β r => Q)
      (some (three_point_finset i)) (2 * r : ℝ≥0) (fun α => approximation_data_field_sieve_construction.iInf_mem_x fun b : Unit × Fin (ceiling_step_count β r + 1) =>
        approximation_data_field_sieve_construction.smul (((ceiling_step_count β r - (b.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) (h_approx_field (α, b.2)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
    have bounded_rational_projection_from_linear_map := corner_distance_structure.smul ((total_step_count β r : ℝ≥0)⁻¹) (approximation_transitivity_and_smul.distance_triangle e2 eval_rename_sum_inr_eq_aeval_map)
    have bounded_height_and_index_main_implication := approximation_transitivity_and_smul.smul_product_swap ((total_step_count β r : ℝ≥0)⁻¹) _
      (matrix_word_data.equiv_is_valid (sieve_equidistribution.zmod_product_reindex fun _ : integral_section_main Φ β r => Q))
      (fun α => sieve_equidistribution.indicator_map (fun _ : Unit × Fin (ceiling_step_count β r + 1) => Q) (some (three_point_finset i)) (2 * r : ℝ≥0)
        (sieve_equidistribution.scaled_zmod_module (Q := fun _ : Unit × Fin (ceiling_step_count β r + 1) => integral_fixed_point_structure) (2 * r : ℝ≥0) fun b => h_approx_field (α, b.2)))
    refine approximation_transitivity_and_smul.approx_error_monotone (approximation_transitivity_and_smul.distance_triangle (approximation_transitivity_and_smul.distance_triangle e1 bounded_rational_projection_from_linear_map) bounded_height_and_index_main_implication) ?_
    have h_delta_bound_3 : (0 : ℝ) < (total_step_count β r : ℝ) := by linarith
    push_cast
    field_simp
    simp
  have c1 := approximation_bound_monotone_predicate_height_bounds coefficient_vector_injective good_point_condition_base_case_main_sieve_estimate (by norm_num) h_t_pos
    (le_max_left R₀ (Fintype.card (Φ × Fin (r + 1)) * ceiling_bound_plus_two h β r sc))
    (fun i => half_sum_def (Φ := Φ) (β := β) (r := r) (some (three_point_finset i)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
    (o := 2 * zmod_equidistribution_main.sieve_decay_power sc 5) fun i => main_sieve_estimate.monotone_approximability_radius.bounded_coeff_monotone_increasing (h_coeff_filter i) hG₀
  have c2 := corner_distance_structure.to_multilinear_map coefficient_vector_injective good_point_condition_base_case_main_sieve_estimate (by norm_num) h_t_pos
    (max R₀ (Fintype.card (Φ × Fin (r + 1)) * ceiling_bound_plus_two h β r sc)) h_witness_5
  have matrix_divisibility_implies_subspace_preservation := approximation_transitivity_and_smul.injective_map_pi_approximation coefficient_vector_injective (0, 1) t
    (max R₀ (Fintype.card (Φ × Fin (r + 1)) * ceiling_bound_plus_two h β r sc)) (zmod_product_reindex β r Φ Q) (matrix_word_data.equiv_is_valid _)
    fun i => approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.smul ((total_step_count β r : ℝ≥0)⁻¹)
      (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (ceiling_step_count β r + 1) => Q) (some (three_point_finset i)) (2 * r : ℝ≥0)
        (sieve_equidistribution.scaled_zmod_module (Q := fun _ : Unit × Fin (ceiling_step_count β r + 1) => integral_fixed_point_structure) (2 * r : ℝ≥0) fun b => h_approx_field (α, b.2)))
  have four_element_fin_vector := corner_distance_structure.preimage_2 (matrix_word_data.equiv_is_valid (zmod_product_reindex β r Φ Q))
    (approximation_bound_composite coefficient_vector_injective good_point_condition_base_case_main_sieve_estimate (by norm_num) h_t_pos
      (le_max_right R₀ (Fintype.card (Φ × Fin (r + 1)) * ceiling_bound_plus_two h β r sc)) _ hz)
  refine approximation_transitivity_and_smul.approx_error_monotone
    (approximation_transitivity_and_smul.distance_triangle c1 (approximation_transitivity_and_smul.distance_triangle c2 (approximation_transitivity_and_smul.distance_triangle matrix_divisibility_implies_subspace_preservation four_element_fin_vector))) ?_
  obtain ⟨le_two_pow_T, choice_2_aI1_n1_le_k0_2T, -, -, -, -⟩ := sieve_equidistribution.approximation_bounds.chain_of_inequalities_approximation_bounds_3 eval2_homogeneous_scaling_compatible_embedding_lifting
  have h_exp_identity : zmod_equidistribution_main.sieve_decay_power sc 1 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
    rw [sieve_equidistribution.approximation_bounds.auxiliary_expression_equals_decay_power, sieve_equidistribution.approximation_bounds.auxiliary_expression_equals_decay_power]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_tail_sum : 1 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
    rw [sieve_equidistribution.approximation_bounds.auxiliary_expression_equals_decay_power, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_e_sq_le_iterate : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by rw [sieve_equidistribution.approximation_bounds.auxiliary_expression_equals_decay_power]; exact Real.rpow_nonneg (by linarith) _
  have is_match_at : 1 / (t : ℝ) ≤ 1 / sc.T := one_div_le_one_div_of_le valuation_subring_integral h_tendsto_2
  set K := sc.T ^ (1 / 1000 : ℝ) with h_k_def_2
  have hsq : Real.sqrt M ≤ K := by
    have hs0 := Real.sqrt_nonneg (M : ℝ)
    have pfaffian_as_determinant_of_submatrix := Real.sq_sqrt (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
    nlinarith
  have hB : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ K := by
    have : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ M := by exact_mod_cast b_mul_m_eq_one
    linarith
  have hB0 : (0 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := Nat.cast_nonneg _
  have h_tail_bound_2 : zmod_equidistribution_main.sieve_decay_power sc 5 ≤ K * zmod_equidistribution_main.sieve_decay_power sc 5 := by
    have := mul_le_mul_of_nonneg_right hK1 h_e_sq_le_iterate
    linarith
  have ceiling_quotient_formula : zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt M ≤ zmod_equidistribution_main.sieve_decay_power sc 6 / 200 :=
    calc zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt M ≤ zmod_equidistribution_main.sieve_decay_power sc 5 * K := mul_le_mul h_exp_identity hsq (Real.sqrt_nonneg _) h_e_sq_le_iterate
      _ = K * zmod_equidistribution_main.sieve_decay_power sc 5 := mul_comm _ _
      _ ≤ zmod_equidistribution_main.sieve_decay_power sc 6 / 200 := le_two_pow_T
  have degree_formula_local_embedding_approximation : 2 * zmod_equidistribution_main.sieve_decay_power sc 5 * Fintype.card (Φ × Fin (r + 1)) ≤ 2 * (zmod_equidistribution_main.sieve_decay_power sc 6 / 200) := by
    have h1 : zmod_equidistribution_main.sieve_decay_power sc 5 * Fintype.card (Φ × Fin (r + 1)) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 * K := mul_le_mul_of_nonneg_left hB h_e_sq_le_iterate
    have h2 : zmod_equidistribution_main.sieve_decay_power sc 5 * K = K * zmod_equidistribution_main.sieve_decay_power sc 5 := mul_comm _ _
    have h3 : 2 * zmod_equidistribution_main.sieve_decay_power sc 5 * Fintype.card (Φ × Fin (r + 1)) =
        2 * (zmod_equidistribution_main.sieve_decay_power sc 5 * Fintype.card (Φ × Fin (r + 1))) := by ring
    rw [h3]
    linarith
  have unit_shift_lemma : 22 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) ≤ 22 * (zmod_equidistribution_main.sieve_decay_power sc 6 / 200) := by
    have h1 : 1 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 * K :=
      mul_le_mul (is_match_at.trans h_tail_sum) hB hB0 h_e_sq_le_iterate
    have h2 : zmod_equidistribution_main.sieve_decay_power sc 5 * K = K * zmod_equidistribution_main.sieve_decay_power sc 5 := mul_comm _ _
    have h3 : 22 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) =
        22 * (1 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1))) := by ring
    rw [h3]
    linarith
  have pair_four_eq_neg_2 : 4 * (2 * zmod_equidistribution_main.sieve_decay_power sc 5) ≤ 8 * (zmod_equidistribution_main.sieve_decay_power sc 6 / 200) := by linarith
  have pair_five_eq_inv : 4 / (t : ℝ) + 2 / (t : ℝ) ≤ 6 * (zmod_equidistribution_main.sieve_decay_power sc 6 / 200) := by
    have h3 : 4 / (t : ℝ) + 2 / (t : ℝ) = 6 * (1 / (t : ℝ)) := by ring
    rw [h3]
    linarith
  have hfin : 4 * (2 * zmod_equidistribution_main.sieve_decay_power sc 5) + (4 / (t : ℝ) + 2 / (t : ℝ)) + zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt M +
      2 * zmod_equidistribution_main.sieve_decay_power sc 5 * Fintype.card (Φ × Fin (r + 1)) + 22 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) ≤
      zmod_equidistribution_main.sieve_decay_power sc 6 := by
    linarith
  refine le_trans (le_of_eq ?_) hfin
  ring

end spectral_character_approximation.main_sieve_estimate.main_approximation_existence
