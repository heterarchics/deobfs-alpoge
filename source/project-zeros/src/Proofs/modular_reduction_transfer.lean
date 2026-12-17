module
public import Proofs.modular_gauss_sum_operations
public import Proofs.siegel_lemma_core

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace modular_reduction_counting_independence

theorem transfer : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (c : ι → bounded_measurable_function L) (s : bounded_measurable_function L) (G : Matrix ι ι ℤ)
      (q q' bounded_rat_expr : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (bounded_rat_expr i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (W : ∀ i, product_finite_type → vec_mod_q E.w.D (q' i)) (D : ∀ i, product_finite_type → vec_mod_q E.w.D (bounded_rat_expr i))
      (H : ι → product_finite_type → vec_mod_q E.w.D (E.complement_power r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m s (q i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m s (bounded_rat_expr i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (c i) (q' i)) →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (c i) E.top) → E.closeness_condition m r (E.Z ^ k')⁻¹ s → (∀ i, E.closeness_condition m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.good_norm_condition m r (q i)) → (∀ i, E.good_norm_condition m r (q' i)) → (∀ i, E.good_norm_condition m r (bounded_rat_expr i)) → (∀ i, E.P ^ r ∣ bounded_rat_expr i) →
      E.family_independence X → E.family_independence W → uniform_random_variable (fun ω => ((fun i => D i ω), (fun i => H i ω))) →
      (∀ i, probability_x (fun ω => E.lift_to_power r (W i) ω ≠ E.matrix_transformed_family G r X i ω) ≤ E.sc.τ / 16) →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr D)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) (modular_linear_combination E G r D H))) ≤
        inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h_intro_14⟩ := stability_under_perturbation (L := L) κ (k + κ + 2)
  obtain ⟨c₂, h_intro_var_3⟩ := siegel_lemma_core.nonempty_realization (L := L) κ
  obtain ⟨c₃, hN⟩ := siegel_lemma_core.sum_bound_by_Z_pow (L := L) κ
  obtain ⟨c₄, h_intro_50⟩ := siegel_lemma_core.pairing_invariance_under_D_H_swap (L := L)
  refine ⟨k', max c₁ (max c₂ (max c₃ c₄)), ?_⟩
  intro E hE ι _ _ m r c s G q q' bounded_rat_expr _ _ _ X W D H hcard hr h_intro_24 det_bound_divisibility hFs h_condition_4 hFc hypothesis_name hRs h_transform_set h_bilinear_bound_2 h_extra_hypothesis_6 h_det_bound_3
    log_height_division_bound hX hW h_divisor_exists hres
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_max_left _ _)
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have w_unipotent : E.valid_encoding_structure_conditional_midpoint_protocol c₃ := hE.mono (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have h_e4_ne_zero : E.valid_encoding_structure_conditional_midpoint_protocol c₄ := hE.mono (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have h_log_height_le : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h3 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact_mod_cast (le_trans hr h3).trans (Nat.le_ceil _)
  obtain ⟨approximation_admissibility, entropy_height_bounds, h_transcendence_witness, h_log_height_bound_7⟩ := h_intro_var_3 E h_prob_indep_bound_5 r q bounded_rat_expr X D H hcard hr (fun i => (h_bilinear_bound_2 i).2.1) log_height_division_bound hX h_divisor_exists
  rw [h_intro_50 E h_e4_ne_zero m r G s c bounded_rat_expr D approximation_admissibility H entropy_height_bounds h_condition_4 hypothesis_name det_bound_divisibility h_log_height_le log_height_division_bound h_divisor_exists h_transcendence_witness]
  have h_family_indep : E.family_independence approximation_admissibility := entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.fst_2 h_transcendence_witness
  have h_mul_le_succ : E.family_independence (modular_linear_combination E G r approximation_admissibility entropy_height_bounds) := siegel_lemma_core.siegel_lemma_main_conclusion E G r approximation_admissibility entropy_height_bounds h_log_height_le log_height_division_bound det_bound_divisibility h_transcendence_witness
  have h_kappa_ge_one : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have h1 : dist (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr approximation_admissibility)) ≤
      (E.Z ^ (k + κ + 2))⁻¹ := by
    refine h_intro_14 E h_approx_condition m r (fun _ => s) q bounded_rat_expr X approximation_admissibility hcard hFs h_condition_4 (fun _ => hRs) h_bilinear_bound_2 h_det_bound_3 hX h_family_indep ?_
    intro i
    have hp := h_log_height_bound_7 i
    have hτ : 0 ≤ E.sc.τ := by
      by_contra h_not_ge
      have hneg := lt_of_not_ge h_not_ge
      have : E.sc.τ / (32 * E.Z ^ κ) < 0 := div_neg_of_neg_of_pos hneg (by positivity)
      linarith [entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.nonneg_modular_update_probability (fun ω => E.lift_to_power r (approximation_admissibility i) ω ≠ E.lift_to_power r (X i) ω)]
    calc probability_x (fun o => E.lift_to_power r (X i) o ≠ E.lift_to_power r (approximation_admissibility i) o)
        = probability_x (fun ω => E.lift_to_power r (approximation_admissibility i) ω ≠ E.lift_to_power r (X i) ω) := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.probability_congr (fun ω => ne_comm)
      _ ≤ E.sc.τ / (32 * E.Z ^ κ) := hp
      _ ≤ E.sc.τ / 8 := div_le_div_of_nonneg_left hτ (by norm_num) (by nlinarith)
  have h2 : dist (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) (modular_linear_combination E G r approximation_admissibility entropy_height_bounds))) ≤
      (E.Z ^ (k + κ + 2))⁻¹ := by
    refine h_intro_14 E h_approx_condition m r c q' (fun _ => E.top) W (modular_linear_combination E G r approximation_admissibility entropy_height_bounds) hcard hFc hypothesis_name h_transform_set h_extra_hypothesis_6
      (fun i => siegel_lemma_core.monotone_top E (h_det_bound_3 i)) hW h_mul_le_succ ?_
    intro i
    rw [siegel_lemma_core.siegel_lemma_evaluation E G r approximation_admissibility entropy_height_bounds h_log_height_le log_height_division_bound i]
    exact siegel_lemma_core.siegel_lemma_measure_bound E κ G r X W approximation_admissibility hcard hres h_log_height_bound_7 i
  have hn1 : norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q X)) ≤ E.Z ^ (κ + 1) := hN E w_unipotent m (fun _ => s) q X hcard hFs hX
  have hn2 : norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) (modular_linear_combination E G r approximation_admissibility entropy_height_bounds))) ≤ E.Z ^ (κ + 1) :=
    hN E w_unipotent m c (fun _ => E.top) (modular_linear_combination E G r approximation_admissibility entropy_height_bounds) hcard hypothesis_name h_mul_le_succ
  have alg_hom_result := siegel_lemma_core.bilinear_form_perturbation_bound (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr approximation_admissibility))
    (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) (modular_linear_combination E G r approximation_admissibility entropy_height_bounds)))
    (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W))
  rw [dist_comm] at h1
  rw [dist_comm] at h2
  have moller_column_decomposition := dist_nonneg (x := E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr approximation_admissibility)) (y := E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q X))
  have modular_difference_expression_derivative := dist_nonneg (x := E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) (modular_linear_combination E G r approximation_admissibility entropy_height_bounds)))
    (y := E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q' W))
  have h_w_bound_2 : 0 ≤ norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q X)) := dist_nonneg
  have h_n_sq_le_d_sq : 0 ≤ norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) (modular_linear_combination E G r approximation_admissibility entropy_height_bounds))) := dist_nonneg
  have v_le_bound_expr : (E.Z ^ (k + κ + 2))⁻¹ * E.Z ^ (κ + 1) * 2 ≤ (E.Z ^ k)⁻¹ := by
    have house_pow_le_pow_house : E.Z ^ (k + κ + 2) = E.Z ^ k * E.Z ^ (κ + 1) * E.Z := by ring
    rw [house_pow_le_pow_house]
    have transition_matrix_existence : 0 < E.Z ^ k := pow_pos h_z_nonneg _
    have h_nonneg_expression : 0 < E.Z ^ (κ + 1) := pow_pos h_z_nonneg _
    field_simp
    nlinarith
  have e1 := mul_le_mul h1 hn2 h_n_sq_le_d_sq (by positivity)
  have e2 := mul_le_mul hn1 h2 modular_difference_expression_derivative (by positivity)
  nlinarith [alg_hom_result, e1, e2, v_le_bound_expr]

end modular_reduction_counting_independence

end spectral_character_approximation.main_structure_spectral_character_approximation

end
