module

public import Proofs.sieve_predicate_ops
public import Proofs.predicate_height_bounds
public import Proofs.valuation_ordering_property
public import Proofs.independence_measure_action
public import Proofs.pigeonhole_mod_lift
public import Proofs.zmod_equidistribution_projection
public import Proofs.l2_tower_comparison_bound
public import Proofs.crt_offset_construction
public import Proofs.box_le_condition
public import Proofs.smoothed_transform_sieve
public import Proofs.zmod_filter_cardinality_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.sieve_convolution_identities

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

theorem large_main_estimate : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {K P' P : σ → grid_function_type} {q qx q₁ q₁' q₃ Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (qx α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (Q α)]
    {R D o ε δ δ₁ S Λ e₀ diophantine_approximation_data_diophantine_homogeneous_fraction S₁ radius_val s : ℝ} (θ : ℝ≥0) (u : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))),
    zmod_equidistribution_main.sieve_condition sc → sc.e ≤ (sc.T ^ c)⁻¹ → zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → (∀ α, (P' α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + 30 * Real.log sc.T ≤ U → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, (qx α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α) →
    (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ qx α) → (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) →
    (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₁' α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ J : ∀ α, w.field_sieve_data sc (q α) (approx_bound_fn h η K α),
      corner_distance_structure u (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ε * Real.sqrt (Fintype.card σ))) →
    shift_invariance_bounds u R D o → zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η K) u lo U δ →
    (∀ ζ : ∀ α, structure_with_cell_distance_bound w sc (q₁ α) (approx_bound_fn h η P' α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
      Le zmod_shift_add u (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (δ₁ * Real.sqrt (Fintype.card σ))) →
    valuation_ordering_property u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    parameter_constraints_predicate_height_bounds diophantine_approximation_data_diophantine_homogeneous_fraction S₁ radius_val → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → D ≤ diophantine_approximation_data_diophantine_homogeneous_fraction / 10 ^ 9 →
    (∀ cell_distance_bound : ∀ i, structure_with_cell_distance_bound w sc (q₃ i) (approx_bound_fn h η P i), (∀ i, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (cell_distance_bound i)) →
        Le crt_add_offset (zmod_equidistribution_main.lift_to_sum_zmod θ qx u) (approximation_data_field_sieve_construction.iInf_mem_x fun i => (cell_distance_bound i).toapproximation_data_field_sieve_construction)
          (2 * (δ₁ * Real.sqrt (Fintype.card σ) + e₀ + Λ * sqrt_three_tau_power_plus_tau_h ((sc.T ^ 9)⁻¹) S +
              zmod_equidistribution_main.sieve_decay_power sc 3 * (1 + 2 * Real.sqrt (Fintype.card σ))) +
            2 * zmod_equidistribution_main.sieve_decay_power sc 2 * Real.sqrt (Fintype.card σ) + e₀ +
            (Λ + 20) * sqrt_three_tau_power_plus_tau_h (Fintype.card σ * (sc.T ^ 4)⁻¹) S)) := by
  obtain ⟨cc, hcc⟩ := zmod_equidistribution_main.tower_comparison_bound
  refine ⟨max cc 4, fun c hc => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _
    R D o ε δ δ₁ S Λ e₀ diophantine_approximation_data_diophantine_homogeneous_fraction S₁ radius_val s θ u
    hT _ hsup _ map_nonzero result_x hθ₀ hθ _ h_witness_39 h_sigma_cond hU hlo _ coordinate_satisfies_H tail_in_u coeff_complex_height_bound q_pair hq₁ qx_lower_bound h_q1_bound hq3_2
    _ _ _ _ _ hle infimum_related_value h_bilinear_bound_2 infimum_bound _ _ _ _ _ _ cell_distance_bound h_infimum_bound
  have upper_tail_sup_2 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_u_exists : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hn : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have h_c_sq_bound : 4 ≤ c := le_trans (le_max_right _ _) hc
  have h_cc_le_c : cc ≤ c := le_trans (le_max_left _ _) hc
  obtain ⟨Q₀, Q₂, h_smoothed_quantities_2, smoothed_quantities, h_q_times_t_pow_2, obtain_decomposition, h_smoothed_quantities, h_smoothed⟩ := exists_smoothed_quantities upper_tail_sup_2 q hlo tail_in_u
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨(h_smoothed_quantities_2 α).ne'⟩
  have : ∀ α, NeZero (Q₂ α) := fun α => ⟨(smoothed_quantities α).ne'⟩
  have h_log_bound : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (h_smoothed_quantities α).2.trans hU
  have h_q2_ne_q : ∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (h_smoothed α).2.trans hU
  have hpos : ∀ (r : ℕ) [NeZero r], (0 : ℝ) < r := fun r _ => by exact_mod_cast NeZero.pos r
  have scale_t_le_mono : ∀ {x y : ℝ}, 0 ≤ x → x * sc.T ^ 10 ≤ y → x ≤ y := fun hx hxy =>
    le_trans (le_mul_of_one_le_right hx t_plus_s1_ne) hxy
  have h_q1_le_q_3 : ∀ α, (q₁ α : ℝ) ≤ q α := fun α => scale_t_le_mono (hpos _).le (hq₁ α)
  have h_q1_leq_q1 : ∀ α, (q₁' α : ℝ) ≤ q₁ α := fun α => scale_t_le_mono (hpos _).le (h_q1_bound α)
  have h_q_bound_5 : ∀ α, (q₃ α : ℝ) ≤ q₁' α := fun α =>
    le_trans (le_mul_of_one_le_right (hpos _).le (one_le_pow₀ analytic_approx)) (hq3_2 α)
  have q_le_q0 : ∀ α, (q α : ℝ) ≤ Q₀ α := fun α => by exact_mod_cast h_q_times_t_pow_2 α
  have h_q1_times_t_pow_le_q0 : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (hq₁ α).trans (q_le_q0 α)
  have q1_leq_q0 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α =>
    (mul_le_mul_of_nonneg_right (h_q1_leq_q1 α) (by positivity)).trans (h_q1_times_t_pow_le_q0 α)
  have q1_scaled_bound : ∀ α, (q₁' α : ℝ) * sc.T ^ 4 ≤ q₁ α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by norm_num)) (hpos _).le) (h_q1_bound α)
  have h_log_height_eq_3 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [tail_in_u α]
  have log_lower_bound_6 : ∀ α, zc ≤ Real.log (q₁' α) := fun α =>
    (coeff_complex_height_bound α).trans (Real.log_le_log (hpos _) (h_q_bound_5 α))
  have log_bound_39 : ∀ α, Real.log (q₁' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos _) ((h_q1_leq_q1 α).trans (h_q1_le_q_3 α))).trans (h_log_height_eq_3 α)
  have h_log_coeff_bound : ∀ α, zc ≤ Real.log (q₁ α) := fun α =>
    (log_lower_bound_6 α).trans (Real.log_le_log (hpos _) (h_q1_leq_q1 α))
  have h_q_exists_2 : ∀ α, Real.log (q₁ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos _) (h_q1_le_q_3 α)).trans (h_log_height_eq_3 α)
  have h_monotone_bound_3 : ∀ (g : ℝ≥0 → ℝ≥0), g 0 = 0 → Monotone g → (∀ x, x ≤ 1 → g x ≤ 1) → ∀ α,
      (∀ (r : ℕ) [NeZero r], lo ≤ Real.log r → Real.log r ≤ U + 30 * Real.log sc.T →
        Nonempty (w.field_sieve_data sc r fun j μ => g (approx_bound_fn h η P' α j μ))) ∧
      ∀ (r : ℕ) [NeZero r], zc ≤ Real.log r → Real.log r ≤ U + 30 * Real.log sc.T →
        ∃ ζ : structure_with_cell_distance_bound w sc r (fun j μ => g (approx_bound_fn h η P' α j μ)), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
    intro g hg0 hgm hg1 α
    have := hsup _ (transform_preserves_bound (map_nonzero α) g hg0 hgm hg1)
    rw [transform_commutes_with_map_main_sieve_comparison_estimate _ h η g hg0] at this
    exact this
  have source_lookup : ∀ {r : ℕ} [NeZero r] {f g : ℕ → ℝ → ℝ≥0}, f = g →
      (∃ ζ : structure_with_cell_distance_bound w sc r f, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ) → ∃ ζ : structure_with_cell_distance_bound w sc r g, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
    rintro r _ f g rfl hf
    exact hf
  have h_iterative_join_2 : ∀ {r : ℕ} [NeZero r] {f g : ℕ → ℝ → ℝ≥0}, f = g →
      Nonempty (w.field_sieve_data sc r f) → Nonempty (w.field_sieve_data sc r g) := by
    rintro r _ f g rfl hf
    exact hf
  have sup_icIci_family : ∀ x y : ℝ≥0, x ≤ 1 → y ≤ 1 → (1 / 2 : ℝ≥0) * (x + y) ≤ 1 := fun x y hx hy =>
    (mul_le_mul_of_nonneg_left (add_le_add hx hy) zero_le).trans (by norm_num)
  have cost_structure := h_monotone_bound_3 (fun x => min x θ) (by simp) (fun a b hab => min_le_min_right θ hab)
    (fun x hx => (min_le_left _ _).trans hx)
  have diophantine_approximation_data_diophantine_homogeneous_fraction := h_monotone_bound_3 (fun x => x - θ) (by simp) (fun a b hab => tsub_le_tsub_right hab θ)
    (fun x hx => tsub_le_self.trans hx)
  have S0 := h_monotone_bound_3 (fun x => (1 / 2 : ℝ≥0) * x) (by simp)
    (fun a b hab => mul_le_mul_of_nonneg_left hab zero_le)
    (fun x hx => by simpa using sup_icIci_family x 0 hx zero_le_one)
  have S1 := h_monotone_bound_3 (fun x => (1 / 2 : ℝ≥0) * (x + min x θ)) (by simp)
    (fun a b hab => mul_le_mul_of_nonneg_left (add_le_add hab (min_le_min_right θ hab)) zero_le)
    (fun x hx => sup_icIci_family x _ hx ((min_le_left _ _).trans hx))
  have kth_power_subalgebra_galois_action := h_monotone_bound_3 (fun x => (1 / 2 : ℝ≥0) * (x + (x - θ))) (by simp)
    (fun a b hab => mul_le_mul_of_nonneg_left (add_le_add hab (tsub_le_tsub_right hab θ)) zero_le)
    (fun x hx => sup_icIci_family x _ hx (tsub_le_self.trans hx))
  have h_gamma_prop : ∀ α,
      (fun j μ => (1 / 2 : ℝ≥0) * approx_bound_fn h η P' α j μ) = (1 / 2 : ℝ≥0) • approx_bound_fn h η P' α :=
    fun α => by funext j μ; simp
  have heq1 : ∀ α,
      (fun j μ => (1 / 2 : ℝ≥0) * (approx_bound_fn h η P' α j μ + min (approx_bound_fn h η P' α j μ) θ)) =
      (1 / 2 : ℝ≥0) • (approx_bound_fn h η P' α + fun m μ => min (approx_bound_fn h η P' α m μ) θ) :=
    fun α => by funext j μ; simp
  have heq2 : ∀ α, (fun j μ => (1 / 2 : ℝ≥0) * (approx_bound_fn h η P' α j μ + (approx_bound_fn h η P' α j μ - θ))) =
      (1 / 2 : ℝ≥0) • (approx_bound_fn h η P' α + fun m μ => approx_bound_fn h η P' α m μ - θ) :=
    fun α => by funext j μ; simp
  have h_good_step : ∀ α, approx_bound_fn h η P α = fun j μ => approx_bound_fn h η P' α j μ - θ := fun α => by
    have h_bound_65 : P α = fun j k => P' α j k - θ := by funext j k; exact (h_witness_39 α j k).symm
    simp only [approx_bound_fn]
    rw [h_bound_65, transform_commutes_with_map_main_sieve_comparison_estimate _ h η (fun x => x - θ) (by simp)]
  choose ζ hζ using fun α => (hsup (P' α) (map_nonzero α)).2 (q₁ α) (h_log_coeff_bound α) (h_q_exists_2 α)
  choose h_cell_distance_bound_2 h_zeta_pow using fun α => (cost_structure α).2 (q₁ α) (h_log_coeff_bound α) (h_q_exists_2 α)
  choose h_shifted_approx_struct h_range_base using fun α => (diophantine_approximation_data_diophantine_homogeneous_fraction α).2 (q₁' α) (log_lower_bound_6 α) (log_bound_39 α)
  choose h_seminorm_choice h_semi_norm using fun α => (diophantine_approximation_data_diophantine_homogeneous_fraction α).2 (q₁ α) (h_log_coeff_bound α) (h_q_exists_2 α)
  choose h_seminorm_extension chosen_seminorm using fun α => source_lookup (h_gamma_prop α) ((S0 α).2 (q₁ α) (h_log_coeff_bound α) (h_q_exists_2 α))
  choose h_choose_3 h_seminorm_witness using fun α => source_lookup (heq1 α) ((S1 α).2 (q₁ α) (h_log_coeff_bound α) (h_q_exists_2 α))
  choose h_seminorm_4 h_seminorm_bound using fun α => source_lookup (heq2 α) ((kth_power_subalgebra_galois_action α).2 (q₁ α) (h_log_coeff_bound α) (h_q_exists_2 α))
  have box_extension_bound := zmod_equidistribution_main.main_pigeonhole_construction (Q := Q₀) (a := approx_bound_fn h η P') hθ₀ hθ hT hn ζ h_cell_distance_bound_2 h_shifted_approx_struct h_seminorm_choice
    hζ h_zeta_pow h_range_base h_semi_norm
    h_seminorm_extension h_choose_3 h_seminorm_4 chosen_seminorm h_seminorm_witness h_seminorm_bound q1_scaled_bound h_q1_times_t_pow_le_q0 h_log_bound
    (fun α => ⟨(hsup (P' α) (map_nonzero α)).1 (Q₀ α) (h_smoothed_quantities α).1 (h_smoothed_quantities α).2,
      (cost_structure α).1 (Q₀ α) (h_smoothed_quantities α).1 (h_smoothed_quantities α).2, (diophantine_approximation_data_diophantine_homogeneous_fraction α).1 (Q₀ α) (h_smoothed_quantities α).1 (h_smoothed_quantities α).2⟩)
    (fun α => ⟨h_iterative_join_2 (h_gamma_prop α) ((S0 α).1 (Q₀ α) (h_smoothed_quantities α).1 (h_smoothed_quantities α).2),
      h_iterative_join_2 (heq1 α) ((S1 α).1 (Q₀ α) (h_smoothed_quantities α).1 (h_smoothed_quantities α).2),
      h_iterative_join_2 (heq2 α) ((kth_power_subalgebra_galois_action α).1 (Q₀ α) (h_smoothed_quantities α).1 (h_smoothed_quantities α).2)⟩)
    Q₂ obtain_decomposition h_q2_ne_q (fun α => (cost_structure α).1 (Q₂ α) (h_smoothed α).1 (h_smoothed α).2)
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ α,
      Le (zmod_equidistribution_main.zmod_add_from_other_mod (q₁' α) (q₃ α)) (h_shifted_approx_struct α).toapproximation_data_field_sieve_construction (cell_distance_bound α).toapproximation_data_field_sieve_construction (zmod_equidistribution_main.sieve_decay_power sc 2) := fun α =>
    hcc (a := fun m μ => approx_bound_fn h η P' α m μ - θ) (b := approx_bound_fn h η P α)
      (fun m μ => (congrFun (congrFun (h_good_step α) m) μ).ge)
      ((diophantine_approximation_data_diophantine_homogeneous_fraction α).1 (Q₀ α) (h_smoothed_quantities α).1 (h_smoothed_quantities α).2).some
      ((hsup (P α) (result_x α)).1 (Q₀ α) (h_smoothed_quantities α).1 (h_smoothed_quantities α).2).some
      ((diophantine_approximation_data_diophantine_homogeneous_fraction α).1 (Q₂ α) (h_smoothed α).1 (h_smoothed α).2).some (h_range_base α) (h_infimum_bound α)
      (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx h_cc_le_c) (hpos _).le) (hq3_2 α))
      (q1_leq_q0 α) (obtain_decomposition α) (h_q2_ne_q α) (h_log_bound α) hT
  have hpi := matrix_word_data.le_pi_root_sum_square (act := fun α => zmod_equidistribution_main.zmod_add_from_other_mod (q₁' α) (q₃ α)) (F := fun α => (h_shifted_approx_struct α).toapproximation_data_field_sieve_construction)
    (G := fun α => (cell_distance_bound α).toapproximation_data_field_sieve_construction) (δ := fun _ => zmod_equidistribution_main.sieve_decay_power sc 2) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have height_product_bound_height_invariance_and_dependence := box_le_action (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_distance_bound_2 α).toapproximation_data_field_sieve_construction) hpi
  have h1 := zmod_equidistribution_main.leq_pair_projection_error_bound (q' := qx) (q₁' := q₁') θ u (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)
    (hle ζ hζ) infimum_related_value hT hn hq₁ qx_lower_bound h_q1_bound
  have h2 := matrix_word_data.le_approximate_triangle_y h1 box_extension_bound
  have h3 := matrix_word_data.le_equiv_reindex h2 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s))
  have hM := matrix_word_data.pullback_predicate_height_bounds
    (matrix_word_data.equiv_is_valid (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s)))
    (zmod_equidistribution_main.smoothness_bound_preserved_under_modification hθ infimum_related_value h_bilinear_bound_2 infimum_bound)
  have g_nonzero_tau : (0 : ℝ) ≤ Fintype.card σ * (sc.T ^ 4)⁻¹ := by positivity
  have cumulative_implication : (0 : ℝ) < sc.T ^ 4 := by positivity
  have hτ1 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 4 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    rw [mul_inv_le_iff₀ cumulative_implication, one_mul]
    linarith
  have h_bijective_jnf : ∀ d, Function.Bijective fun a => crt_add_offset (P := Sum.elim q qx) (Q := q₃) a d := fun d =>
    Finite.injective_iff_bijective.mp fun a b hab => by
      funext s
      have := congrFun hab s
      cases s with
      | inl i => simpa [crt_add_offset] using this
      | inr i => exact add_right_cancel (by simpa [crt_add_offset] using this)
  refine matrix_word_data.le_monotone_in_delta (matrix_word_data.le_composition_bound (zmod_shift_add_2 := crt_add_offset) (τ := (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹)
    h3 height_product_bound_height_invariance_and_dependence h_bijective_jnf g_nonzero_tau hτ1 ?_ hM) ?_
  · have h_apply : ∀ i, ((Finset.univ.filter fun p : (∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α)) =>
          q₁' i ≤ (p.2.1.2 i).val + (p.2.2 i).val).card : ℝ) ≤
        (sc.T ^ 4)⁻¹ * Fintype.card ((∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))) := fun i => by
      have h_factorization_6 :=
        product_filter_card_ineq (Γ := ∀ s, ZMod (Sum.elim q qx s)) (Δ₁ := ∀ α, ZMod (q₁ α)) q₁' q₃ i
      have hq : (q₃ i : ℝ) ≤ (sc.T ^ 4)⁻¹ * q₁' i := by
        rw [inv_mul_eq_div, le_div_iff₀ cumulative_implication]
        exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx h_c_sq_bound) (hpos _).le) (hq3_2 i)
      refine le_of_mul_le_mul_right ?_ (hpos (q₁' i))
      calc _ ≤ (q₃ i : ℝ) * Fintype.card ((∀ s, ZMod (Sum.elim q qx s)) ×
            ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))) := by
              exact_mod_cast h_factorization_6
        _ ≤ _ := by
          nlinarith [hq, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card
            ((∀ s, ZMod (Sum.elim q qx s)) ×
              ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))))]
    calc _ ≤ ((Finset.univ.biUnion fun i =>
          Finset.univ.filter fun p : (∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α)) =>
          q₁' i ≤ (p.2.1.2 i).val + (p.2.2 i).val).card : ℝ) := by
          refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hp ⊢
          by_contra hno
          simp only [not_exists, not_le] at hno
          apply hp
          funext s
          cases s with
          | inl i => simp [crt_add_offset, zmod_equidistribution_main.pair_componentwise_add, zmod_shift_add, Equiv.sumPiEquivProdPi]
          | inr i =>
            simp only [Sum.elim_inr, Equiv.sumPiEquivProdPi, Sum.elim_inl, Equiv.symm_mk,
              zmod_equidistribution_main.pair_componentwise_add, Equiv.coe_fn_mk, crt_add_offset, zmod_shift_add, ZMod.natCast_val, zmod_equidistribution_main.zmod_add_from_other_mod]
            simp only [← ZMod.natCast_val]
            rw [zmod_val_add_cast_eq_cast_add _ _ (hno i)]
            exact (add_assoc _ _ _).trans (congrArg _ (add_comm _ _))
      _ ≤ ∑ i, ((Finset.univ.filter fun p : (∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α)) =>
          q₁' i ≤ (p.2.1.2 i).val + (p.2.2 i).val).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i : σ, (sc.T ^ 4)⁻¹ * Fintype.card ((∀ s, ZMod (Sum.elim q qx s)) ×
          ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) × (∀ α, ZMod (q₃ α))) :=
          Finset.sum_le_sum fun i _ => h_apply i
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
            Fintype.card_prod]
          push_cast
          ring
  · have hsq :
        Real.sqrt (∑ _α : σ, zmod_equidistribution_main.sieve_decay_power sc 2 ^ 2) = zmod_equidistribution_main.sieve_decay_power sc 2 * Real.sqrt (Fintype.card σ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul quadratic_form_real_part_nonnegativity,
        Real.sqrt_sq (by unfold zmod_equidistribution_main.sieve_decay_power; positivity), mul_comm]
    apply le_of_eq
    simp only [zmod_equidistribution_main.sieve_decay_level3]
    rw [hsq]
    ring

end spectral_character_approximation.main_sieve_estimate.sieve_convolution_identities
