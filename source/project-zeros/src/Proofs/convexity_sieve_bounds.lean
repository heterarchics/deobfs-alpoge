module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.bijective_pairing_hypotheses
public import Proofs.pigeonhole_mod_lift
public import Proofs.zmod_equidistribution_projection
public import Proofs.sieve_zeta_extension
public import Proofs.pairing_convexity_zmod
public import Proofs.approximation_transfer_2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.bijective_pairing_existence.convexity_scaling_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' Q : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)]

def scale_j_by_nonneg_real {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {Q : ℕ} [NeZero Q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc Q a) (c : ℝ≥0) (hc : c ≤ 1) : w.field_sieve_data sc Q (c • a) where
  Y X := c • J.Y X
  eqv := (approximation_data_field_sieve_construction.smul c J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).eqv
  mean := (approximation_data_field_sieve_construction.smul c J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).mean
  fix := (approximation_data_field_sieve_construction.smul c J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).fix
  approx X hX := w.scalar_mult_preserves_additive_combinatorics_sieve (J.approx X hX) hc (by linarith [sc.sc_T_lower_bound, sc.t_upper_bound])
  names X hX := by
    have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (J.names X hX) le_rfl fun P _ hP E hE => ?_
    rw [matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul]
    show dist (c • w.A.field_map P (J.Y X)) (w.parallel_set P sc.n (fun m μ => c * a m μ) E) ≤ sc.e
    rw [w.scalar_mul_rational_approximation_construction P J.iterative_join c hE.1, normed_smul_metric_space.dist_smul_nnreal]
    exact (mul_le_of_le_one_left dist_nonneg hc').trans (hP E hE)
  iterative_join := J.iterative_join.smul c
  le_one m μ := (mul_le_of_le_one_left (by positivity) hc).trans (J.le_one m μ)
  supp m μ h := J.supp m μ fun h0 => h (by rw [Pi.smul_apply, Pi.smul_apply, h0, _root_.smul_zero])
  hat := J.hat
  log_q_le_t := J.log_q_le_t

theorem smul_prod_commute (c : ℝ≥0) {Γ : σ → Type} [∀ α, Fintype (Γ α)] (F : ∀ α, approximation_data_field_sieve_construction w (Γ α))
    (X : product_finite_type → ∀ α, Γ α) : (approximation_data_field_sieve_construction.smul c (approximation_data_field_sieve_construction.iInf_mem_x F)).Y X = (approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.smul c (F α)).Y X := by
  show c • span_of_finset_pairwise Finset.univ (fun α => (F α).Y fun o => X o α) =
    span_of_finset_pairwise Finset.univ (fun α => c • (F α).Y fun o => X o α)
  unfold span_of_finset_pairwise
  induction (Finset.univ : Finset σ).toList with
  | nil => exact normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3 c
  | cons α l ih => rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons, normed_smul_metric_space.smul_dist_add, ih]

theorem sqrt_sum_const (e : ℝ) (he : 0 ≤ e) :
    Real.sqrt (∑ _α : σ, e ^ 2) = e * Real.sqrt (Fintype.card σ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he,
    mul_comm]

theorem dimension_bound_3_2_plus_3_le_4 (hT : sieve_condition sc) : 3 * sieve_decay_power sc 2 + sieve_decay_power sc 3 ≤ sieve_decay_power sc 4 := by
  have valuation_subring_integral : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) valuation_subring_integral
  have h_cd_positive : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have h23 : sieve_decay_power sc 2 ≤ sieve_decay_power sc 3 := by
    unfold sieve_decay_power
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_ramsey_bound : (2 : ℝ) ^ 81 ≤ sc.T := le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 81)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) valuation_subring_integral
  have h4 : (4 : ℝ) ≤ sc.T ^ ((2 : ℝ) / 81) := by
    have bounded_rational_projection_from_linear_map : ((2 : ℝ) ^ 81) ^ ((2 : ℝ) / 81) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← bounded_rational_projection_from_linear_map]
    exact Real.rpow_le_rpow (by positivity) h_ramsey_bound (by norm_num)
  have hsplit : sieve_decay_power sc 3 = sieve_decay_power sc 4 * (sc.T ^ ((2 : ℝ) / 81))⁻¹ := by
    unfold sieve_decay_power
    rw [← Real.rpow_neg h_cd_positive.le, ← Real.rpow_add h_cd_positive]
    norm_num
  have kronecker_delta_pos : (0 : ℝ) < sieve_decay_power sc 4 := by unfold sieve_decay_power; positivity
  have hinv : (sc.T ^ ((2 : ℝ) / 81))⁻¹ ≤ 1 / 4 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h4
  have h3 : sieve_decay_power sc 3 ≤ sieve_decay_power sc 4 / 4 := by
    rw [hsplit]
    calc sieve_decay_power sc 4 * (sc.T ^ ((2 : ℝ) / 81))⁻¹ ≤ sieve_decay_power sc 4 * (1 / 4) :=
          mul_le_mul_of_nonneg_left hinv kronecker_delta_pos.le
      _ = sieve_decay_power sc 4 / 4 := by ring
  linarith

theorem main_convexity_bound {a : σ → ℕ → ℝ → ℝ≥0} (hT : sieve_condition sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (ζ : ∀ α, structure_with_cell_distance_bound w sc (q α) (a α)) (ζ' : ∀ α, structure_with_cell_distance_bound w sc (q' α) (a α)) (hζ : ∀ α, approximation_structure_zmod_equidistribution_main (ζ α))
    (hζ' : ∀ α, approximation_structure_zmod_equidistribution_main (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (pair_second_component : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : ∀ α, w.field_sieve_data sc (Q α) (a α))
    (matrix_bundle_2 : ∀ α, w.field_sieve_data sc (q α) (a α)) (approx_cond_transform_2 : ∀ α, w.field_sieve_data sc (q' α) (a α)) :
    corner_distance_structure (lift_to_product_zmod (1 / 2) q' (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle (1 / 2)) (approximation_data_field_sieve_construction.smul (1 / 2) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction))))
      (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.scaled_cycle (1 / 2)) (approximation_data_field_sieve_construction.smul (1 / 2) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction)))
      (sieve_decay_power sc 4 * √(Fintype.card σ)) := by
  have valuation_subring_integral : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) valuation_subring_integral
  have h_cd_positive : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have cumulative_implication : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ analytic_approx
  have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
  have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hc1 : (1 / 2 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_one]; norm_num
  have binom_double_le_succ_inst : (3 / 4 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_div]; norm_num
  have h_case : (sc.T)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [hc]
    have h2 : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) valuation_subring_integral
    calc (sc.T)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
      _ = 1 / 2 := by norm_num
  have im_lower_bound_relaxation : ∀ α, (3 / 4 : ℝ≥0) • a α = (1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α) := fun α => by
    funext m μ
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [← NNReal.coe_inj]
    push_cast
    ring
  have h_approx_action : ∀ α, w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • a α) := fun α => scale_j_by_nonneg_real (_J α) _ hc1
  have h_approx_conditions : ∀ α, w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α)) := fun α =>
    im_lower_bound_relaxation α ▸ scale_j_by_nonneg_real (_J α) _ binom_double_le_succ_inst
  have h_approximation_10 : ∀ α, w.field_sieve_data sc (q α) ((1 / 2 : ℝ≥0) • a α) := fun α => scale_j_by_nonneg_real (matrix_bundle_2 α) _ hc1
  have approx_cond_gl_transform : ∀ α, w.field_sieve_data sc (q α) ((1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α)) := fun α =>
    im_lower_bound_relaxation α ▸ scale_j_by_nonneg_real (matrix_bundle_2 α) _ binom_double_le_succ_inst
  have approx_cond : ∀ α, w.field_sieve_data sc (q' α) ((1 / 2 : ℝ≥0) • a α) := fun α => scale_j_by_nonneg_real (approx_cond_transform_2 α) _ hc1
  have h_approximation_cond : ∀ α, w.field_sieve_data sc (q' α) ((1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α)) := fun α =>
    im_lower_bound_relaxation α ▸ scale_j_by_nonneg_real (approx_cond_transform_2 α) _ binom_double_le_succ_inst
  have h_mem_3 : ∀ α, (q α : ℝ) ≤ Q α := fun α =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) t_plus_s1_ne) (hQ α)
  have approximation_bound_4 : ∀ α, (q' α : ℝ) ≤ q α := fun α =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) cumulative_implication) (hq α)
  have hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α =>
    le_trans (Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos _)) (h_mem_3 α)) (pair_second_component α)
  have h_l_eq_q : ∀ α, Real.log (q' α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α =>
    le_trans (Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos _)) (approximation_bound_4 α)) (hlq α)
  have pi_eq_q : ∀ α, (q' α : ℝ) * sc.T ^ 10 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (approximation_bound_4 α) (by positivity)) (hQ α)
  choose h_frontier_max _ choose_last using fun α => exists_zeta_with_given_properties hT (hlq α) (h_approximation_10 α)
  choose h_zeta_7 _ zeta_in_ball using fun α => exists_zeta_with_given_properties hT (hlq α) (approx_cond_gl_transform α)
  choose zeta_properties _ h_zeta_props using fun α => exists_zeta_with_given_properties hT (h_l_eq_q α) (approx_cond α)
  choose zeta_props _ h_zeta_8 using fun α => exists_zeta_with_given_properties hT (h_l_eq_q α) (h_approximation_cond α)
  have hA := fun α => convex_combination_bound_zmod_equidistribution_main (1 / 2) (hQ α) (pair_second_component α) hT (_J α) (h_approx_action α) (h_approx_conditions α) (zeta_in_ball α) (hζ α) (choose_last α)
  have hA' := fun α => convex_combination_bound_zmod_equidistribution_main (1 / 2) (pi_eq_q α) (pair_second_component α) hT (_J α) (h_approx_action α) (h_approx_conditions α) (h_zeta_8 α) (hζ' α) (h_zeta_props α)
  have valuation_product_bound : 0 ≤ sieve_decay_power sc 2 := by unfold sieve_decay_power; positivity
  set E2 := (1 + ((1 / 2 : ℝ≥0) : ℝ)) * sieve_decay_power sc 2 with implies_euclidean_plane
  have h_e2_ne_zero : 0 ≤ E2 := by rw [implies_euclidean_plane, hc]; positivity
  have h_witt_congruence_2 : corner_distance_structure (approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.smul (1 / 2) (ζ α).toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_frontier_max α).toapproximation_data_field_sieve_construction)
      (E2 * √(Fintype.card σ)) := by
    have h := matrix_word_data.corner_distance_structure.iInf_mem_x (e := fun _ => E2) hA
    beta_reduce at h
    rwa [sqrt_sum_const E2 h_e2_ne_zero] at h
  have h_witt_pair : corner_distance_structure (approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.smul (1 / 2) (ζ' α).toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (zeta_properties α).toapproximation_data_field_sieve_construction)
      (E2 * √(Fintype.card σ)) := by
    have h := matrix_word_data.corner_distance_structure.iInf_mem_x (e := fun _ => E2) hA'
    beta_reduce at h
    rwa [sqrt_sum_const E2 h_e2_ne_zero] at h
  have hB := existence_of_good_zeta (q := q) (q' := q') (Q := Q) (a := fun α => (1 / 2 : ℝ≥0) • a α)
    (θ := 1 / 2) h_case hc1 hT hσ h_frontier_max zeta_properties choose_last h_zeta_props hq hQ pair_second_component h_approx_action
  have box_extension_bound : corner_distance_structure (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle (1 / 2)) (approximation_data_field_sieve_construction.smul (1 / 2) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)))
      (perturbed_element_construction (1 / 2) id (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_frontier_max α).toapproximation_data_field_sieve_construction)) (E2 * √(Fintype.card σ)) := by
    intro X hX
    have e1 : (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle (1 / 2)) (approximation_data_field_sieve_construction.smul (1 / 2) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction))).Y X =
        (1 / 2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X ⊞₂ (approximation_data_field_sieve_construction.smul (1 / 2) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)).Y X := rfl
    have e2 : (perturbed_element_construction (1 / 2) id (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_frontier_max α).toapproximation_data_field_sieve_construction)).Y X =
        (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_frontier_max α).toapproximation_data_field_sieve_construction).Y X ⊞₂ (1 / 2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X := rfl
    rw [e1, e2, op_commutativity ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_frontier_max α).toapproximation_data_field_sieve_construction).Y X)]
    refine le_trans (op_lipschitz _ _ _ _) ?_
    rw [dist_self, zero_add, smul_prod_commute]
    exact h_witt_congruence_2 X hX
  intro V hV
  have hV2 : uniform_random_variable fun o => (V o).2 := pair_independent_snd (E := fun o => (V o).1) (E' := fun o => (V o).2) hV
  have h1 := zmod_equidistribution_main.corner_distance_structure.lift_to_product_zmod (q' := q') (1 / 2) box_extension_bound V hV
  have h2 := hB V hV
  have h3 : dist ((approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.scaled_cycle (1 / 2)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (zeta_properties α).toapproximation_data_field_sieve_construction)).Y V)
      ((approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.scaled_cycle (1 / 2)) (approximation_data_field_sieve_construction.smul (1 / 2) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction))).Y V) ≤
        E2 * √(Fintype.card σ) := by
    have eval_rename_sum_inr_eq_aeval_map : ∀ (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q' α))),
        (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.scaled_cycle (1 / 2)) y).Y V =
          (approximation_data_field_sieve_construction.scaled_cycle (1 / 2) : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))).Y (fun o => (V o).1) ⊞₂ y.Y (fun o => (V o).2) :=
      fun _ => rfl
    rw [eval_rename_sum_inr_eq_aeval_map, eval_rename_sum_inr_eq_aeval_map]
    refine le_trans (op_lipschitz _ _ _ _) ?_
    rw [dist_self, zero_add, smul_prod_commute, dist_comm]
    exact h_witt_pair _ hV2
  have hs := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  have hE := dimension_bound_3_2_plus_3_le_4 hT
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ ≤ E2 * √(Fintype.card σ) + sieve_decay_power sc 3 * √(Fintype.card σ) + E2 * √(Fintype.card σ) := by
      gcongr
    _ = (3 * sieve_decay_power sc 2 + sieve_decay_power sc 3) * √(Fintype.card σ) := by rw [implies_euclidean_plane, hc]; ring
    _ ≤ sieve_decay_power sc 4 * √(Fintype.card σ) := mul_le_mul_of_nonneg_right hE hs

end spectral_character_approximation.sieve_construction_estimates.bijective_pairing_existence.convexity_scaling_bounds
