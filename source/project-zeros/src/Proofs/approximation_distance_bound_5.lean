module

public import Proofs.elliptic_crt_lift
public import Proofs.value_distribution_bound
public import Proofs.conditional_vector_update

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_distance_singleton
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation.elliptic_crt_lift

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem approximation_distance_bound_approximation_distance_singleton : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r e : ℕ) (s : bounded_measurable_function L) (q : Option μ → ℕ) [∀ i, NeZero (q i)]
      (V : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)), q none = E.P ^ e → (∀ k, q (some k) = E.P ^ e * E.Υ ^ 2) →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m s (q i)) →
      E.closeness_condition m r (E.Z ^ k')⁻¹ s → (∀ i, E.good_norm_condition m r (q i)) → E.family_independence V →
      dist (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q (elliptic_crt_lift_2 E V))) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q V)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨0, κ + k + 3, ?_⟩
  intro E hE μ _ _ m r e s q _ V hnone hsome hcard _ h_good_regime _ depth_bound_hypothesis hV
  obtain ⟨hcR, hZc, _⟩ := hE
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have norm_sum_pos : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos jac_det_field
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have h_t_pos_2 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos analytic_approx
  have hc1 : 1 ≤ E.nat_matrix_to_real := by omega
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ jac_det_field (by omega)) hZc
  have h_le_self_pow_2 : E.Z ^ (κ + 1) ≤ E.sc.T := le_trans (pow_le_pow_right₀ jac_det_field (by omega)) hZc
  have finrank_eq_card_x : 2 * (Fintype.card (Option μ) : ℝ) ≤ E.sc.T := by
    have h2 : 2 * E.Z ^ κ ≤ E.Z ^ (κ + 1) := by
      rw [pow_succ]
      have := pow_pos norm_sum_pos κ
      nlinarith [E.lower_bound_z]
    linarith
  set δ := E.sc.e * E.sc.T ^ 2 with hδ
  have h_delta_nonneg_3 : 0 ≤ δ := mul_nonneg E.sc.chain_edge_lengths_positive.le (by positivity)
  have reduce_polynomial_identity_to_S : ∀ S : Finset μ, dist (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q (conditional_update_bounds.conditional_vector_update E S V)))
      (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q V)) ≤ S.card * δ := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · have h0 : conditional_update_bounds.conditional_vector_update E ∅ V = V := by
        funext i
        cases i with
        | none => rfl
        | some j => simp [conditional_update_bounds.conditional_vector_update]
      rw [h0, dist_self]
      simp
    · intro j S hj ih
      have h1 := conditional_update_bounds.conditional_update_distance_bound E V hc1 hnone hsome finrank_eq_card_x h_good_regime depth_bound_hypothesis hV S j hj
        (conditional_update_bounds.value_distribution_bound E e V hnone hsome hV hc1 hZT j)
      rw [Finset.card_insert_eq_ite, if_neg hj]
      push_cast
      linarith [dist_triangle (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q (conditional_update_bounds.conditional_vector_update E (insert j S) V)))
        (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q (conditional_update_bounds.conditional_vector_update E S V))) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q V))]
  have hss : conditional_update_bounds.conditional_vector_update E Finset.univ V = elliptic_crt_lift_2 E V := by
    funext i
    cases i with
    | none => rfl
    | some j => simp [conditional_update_bounds.conditional_vector_update, elliptic_crt_lift_2]
  have hfin := reduce_polynomial_identity_to_S Finset.univ
  rw [hss] at hfin
  refine hfin.trans ?_
  have h_mul_nonneg_3 : (Finset.univ : Finset μ).card ≤ Fintype.card (Option μ) := by
    rw [Finset.card_univ, Fintype.card_option]
    omega
  have card_eq_formula : ((Finset.univ : Finset μ).card : ℝ) ≤ E.Z ^ κ := le_trans (by exact_mod_cast h_mul_nonneg_3) hcard
  have he : E.sc.e ≤ (E.sc.T ^ (κ + k + 3))⁻¹ :=
    E.beta_T_bounds.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx hcR))
  have h_power_bound_23 : E.Z ^ (κ + k) * E.sc.T ^ 2 ≤ E.sc.T ^ (κ + k + 3) := by
    calc E.Z ^ (κ + k) * E.sc.T ^ 2 ≤ E.sc.T ^ (κ + k) * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ norm_sum_pos.le hZT _) (by positivity)
      _ = E.sc.T ^ (κ + k + 2) := by ring
      _ ≤ E.sc.T ^ (κ + k + 3) := pow_le_pow_right₀ analytic_approx (by omega)
  have h_intro_2 : (0 : ℝ) < E.Z ^ (κ + k) := pow_pos norm_sum_pos _
  have hx : (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 * E.Z ^ (κ + k) ≤ 1 := by
    calc (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 * E.Z ^ (κ + k)
        = (E.sc.T ^ (κ + k + 3))⁻¹ * (E.Z ^ (κ + k) * E.sc.T ^ 2) := by ring
      _ ≤ (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ (κ + k + 3) := mul_le_mul_of_nonneg_left h_power_bound_23 (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hδ1 : δ ≤ (E.Z ^ (κ + k))⁻¹ := by
    calc δ ≤ (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he (by positivity)
      _ = (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 * E.Z ^ (κ + k) * (E.Z ^ (κ + k))⁻¹ := by
          rw [mul_assoc _ (E.Z ^ (κ + k)), mul_inv_cancel₀ h_intro_2.ne', mul_one]
      _ ≤ 1 * (E.Z ^ (κ + k))⁻¹ := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (E.Z ^ (κ + k))⁻¹ := one_mul _
  calc ((Finset.univ : Finset μ).card : ℝ) * δ ≤ E.Z ^ κ * (E.Z ^ (κ + k))⁻¹ :=
        mul_le_mul card_eq_formula hδ1 h_delta_nonneg_3 (by positivity)
    _ = (E.Z ^ k)⁻¹ := by
        rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ norm_sum_pos.ne'), one_mul]

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_distance_singleton

end
