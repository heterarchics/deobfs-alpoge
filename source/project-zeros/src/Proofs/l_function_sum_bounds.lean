module

public import Proofs.sieve_weighted_bounds
public import Proofs.prime_sum_expansion
public import Proofs.sieve_spectral_bound
public import Proofs.large_param_existence_2
public import Proofs.stepped_function_inequalities
public import Proofs.fiber_sum_automorphism
public import Proofs.integral_exp_stepped_bound
public import Proofs.log_square_lower_bound
public import Proofs.threshold_stepped_inequality
public import Proofs.frob_density_global_bound
public import Proofs.nonneg_denom_zero_num

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace stepped_function_inequalities

theorem main_inequality_bound_stepped_function_inequalities {ι κ : Type} [Fintype ι] (s : Finset κ) (rational_function_algebra matrix_entry_bounded_approximation bounded_lie_approximation derivation_frame derivation_frame_existence : ι → ℝ) (wt lift_upper_half_plane : κ → ℝ)
    (idx connected_decomposition_group_action : κ → ι → ℝ) (I a₀ G n phi_psi_lie_bracket f commutator_prop_imp mod_qn_lift D continuous_linear_map_pi_proj lq l_val log_card_bound choice_q_H_pi_bound subharmonic_predicate_algebra NE t : ℝ)
    (hI : (Fintype.card ι : ℝ) = I) (hI0 : 0 ≤ I) (ha₀ : 0 < a₀) (hG : 0 < G) (ht : 0 < t)
    (h_l_bound : 0 ≤ log_card_bound) (cone_hypothesis : 0 ≤ NE) (h_e_le_m : ∀ b, 0 ≤ matrix_entry_bounded_approximation b) (hwt : ∀ p ∈ s, 0 ≤ wt p)
    (h_factorization_6 : ∀ b, rational_function_algebra b + matrix_entry_bounded_approximation b * derivation_frame b / G - mod_qn_lift ≤ derivation_frame_existence b)
    (top_val_eq : ∀ b, G * n * phi_psi_lie_bracket - bounded_lie_approximation b - G * n * f * commutator_prop_imp ≤ derivation_frame b)
    (h_log_cubed_eq_2 : ∀ b, derivation_frame_existence b = ∑ p ∈ s, wt p * idx p b)
    (homogeneous_lift_valuation_coefficient_matrix_encoding : ∀ p ∈ s, ∀ b, a₀ * idx p b - lift_upper_half_plane p ≤ connected_decomposition_group_action p b)
    (h_approx_bound_11 : ∑ p ∈ s, wt p * ∑ b, connected_decomposition_group_action p b ≤
      D - continuous_linear_map_pi_proj * a₀ * ∑ b, matrix_entry_bounded_approximation b + log_card_bound / 2 * a₀ * subharmonic_predicate_algebra + I * a₀ / (3 * t))
    (hr : lq - n * phi_psi_lie_bracket - l_val - log_card_bound ≤ continuous_linear_map_pi_proj) (nonvanishing_log_representation : l_val + log_card_bound + n * f * commutator_prop_imp ≤ choice_q_H_pi_bound)
    (hce : mod_qn_lift ≤ 1 / (3 * t)) (hfe : ∑ p ∈ s, wt p * lift_upper_half_plane p ≤ a₀ / (3 * t)) (hsq : subharmonic_predicate_algebra ≤ G * NE) :
    ∑ b, rational_function_algebra b ≤ D / a₀ - lq * ∑ b, matrix_entry_bounded_approximation b + ∑ b, (matrix_entry_bounded_approximation b * bounded_lie_approximation b / G + choice_q_H_pi_bound * matrix_entry_bounded_approximation b) + G * log_card_bound * NE + I / t := by
  have sum_nonneg_4 : 0 ≤ ∑ b, matrix_entry_bounded_approximation b := Finset.sum_nonneg fun b _ => h_e_le_m b
  have eval_rename_sum_inr_eq_aeval_map : ∑ b, ∑ p ∈ s, wt p * connected_decomposition_group_action p b = ∑ p ∈ s, wt p * ∑ b, connected_decomposition_group_action p b := by
    rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  have hS1 : a₀ * ∑ b, derivation_frame_existence b ≤ ∑ p ∈ s, wt p * ∑ b, connected_decomposition_group_action p b + I * ∑ p ∈ s, wt p * lift_upper_half_plane p := by
    have e1 : a₀ * ∑ b, derivation_frame_existence b = ∑ b, ∑ p ∈ s, wt p * (a₀ * idx p b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [h_log_cubed_eq_2 b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    have e2 : ∑ b, ∑ p ∈ s, wt p * (connected_decomposition_group_action p b + lift_upper_half_plane p) =
        ∑ p ∈ s, wt p * ∑ b, connected_decomposition_group_action p b + I * ∑ p ∈ s, wt p * lift_upper_half_plane p := by
      simp only [mul_add, Finset.sum_add_distrib, eval_rename_sum_inr_eq_aeval_map, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hI]
    rw [e1, ← e2]
    exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_left (by linarith [homogeneous_lift_valuation_coefficient_matrix_encoding p hp b]) (hwt p hp)
  have hS2 : a₀ * ∑ b, derivation_frame_existence b ≤ D - continuous_linear_map_pi_proj * a₀ * ∑ b, matrix_entry_bounded_approximation b + log_card_bound / 2 * a₀ * subharmonic_predicate_algebra + 2 * (I * a₀ / (3 * t)) := by
    have h1 := mul_le_mul_of_nonneg_left hfe hI0
    have e : I * (a₀ / (3 * t)) = I * a₀ / (3 * t) := by ring
    linarith
  have det_diophantine : ∑ b, derivation_frame_existence b ≤ D / a₀ - continuous_linear_map_pi_proj * ∑ b, matrix_entry_bounded_approximation b + log_card_bound / 2 * subharmonic_predicate_algebra + 2 * (I / (3 * t)) := by
    refine le_of_mul_le_mul_left ?_ ha₀
    have e : a₀ * (D / a₀ - continuous_linear_map_pi_proj * ∑ b, matrix_entry_bounded_approximation b + log_card_bound / 2 * subharmonic_predicate_algebra + 2 * (I / (3 * t))) =
        D - continuous_linear_map_pi_proj * a₀ * ∑ b, matrix_entry_bounded_approximation b + log_card_bound / 2 * a₀ * subharmonic_predicate_algebra + 2 * (I * a₀ / (3 * t)) := by
      field_simp
    rw [e]
    exact hS2
  have h_reindex : ∀ b, rational_function_algebra b ≤ derivation_frame_existence b - n * phi_psi_lie_bracket * matrix_entry_bounded_approximation b + matrix_entry_bounded_approximation b * bounded_lie_approximation b / G + n * f * commutator_prop_imp * matrix_entry_bounded_approximation b + mod_qn_lift := by
    intro b
    have h2 : matrix_entry_bounded_approximation b * (G * n * phi_psi_lie_bracket - bounded_lie_approximation b - G * n * f * commutator_prop_imp) ≤ matrix_entry_bounded_approximation b * derivation_frame b :=
      mul_le_mul_of_nonneg_left (top_val_eq b) (h_e_le_m b)
    have h3 : matrix_entry_bounded_approximation b * (G * n * phi_psi_lie_bracket - bounded_lie_approximation b - G * n * f * commutator_prop_imp) / G ≤ matrix_entry_bounded_approximation b * derivation_frame b / G :=
      div_le_div_of_nonneg_right h2 hG.le
    have e : matrix_entry_bounded_approximation b * (G * n * phi_psi_lie_bracket - bounded_lie_approximation b - G * n * f * commutator_prop_imp) / G =
        n * phi_psi_lie_bracket * matrix_entry_bounded_approximation b - matrix_entry_bounded_approximation b * bounded_lie_approximation b / G - n * f * commutator_prop_imp * matrix_entry_bounded_approximation b := by
      field_simp
    linarith [h_factorization_6 b]
  have hsum : ∑ b, rational_function_algebra b ≤ ∑ b, derivation_frame_existence b - n * phi_psi_lie_bracket * ∑ b, matrix_entry_bounded_approximation b + ∑ b, matrix_entry_bounded_approximation b * bounded_lie_approximation b / G +
      n * f * commutator_prop_imp * ∑ b, matrix_entry_bounded_approximation b + I * mod_qn_lift := by
    have h := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => h_reindex b
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hI] at h
    linarith
  have hr' : (lq - l_val - log_card_bound) * ∑ b, matrix_entry_bounded_approximation b ≤ (continuous_linear_map_pi_proj + n * phi_psi_lie_bracket) * ∑ b, matrix_entry_bounded_approximation b :=
    mul_le_mul_of_nonneg_right (by linarith) sum_nonneg_4
  have hl' : (l_val + log_card_bound + n * f * commutator_prop_imp) * ∑ b, matrix_entry_bounded_approximation b ≤ choice_q_H_pi_bound * ∑ b, matrix_entry_bounded_approximation b := mul_le_mul_of_nonneg_right nonvanishing_log_representation sum_nonneg_4
  have h_discriminant_eq_2 : I * mod_qn_lift ≤ I * (1 / (3 * t)) := mul_le_mul_of_nonneg_left hce hI0
  have hsq_sum : log_card_bound / 2 * subharmonic_predicate_algebra ≤ G * log_card_bound * NE := by
    have h1 : log_card_bound / 2 * subharmonic_predicate_algebra ≤ log_card_bound / 2 * (G * NE) := mul_le_mul_of_nonneg_left hsq (by linarith)
    have h2 : 0 ≤ G * log_card_bound * NE := by positivity
    nlinarith
  have e1 : ∑ b, (matrix_entry_bounded_approximation b * bounded_lie_approximation b / G + choice_q_H_pi_bound * matrix_entry_bounded_approximation b) = ∑ b, matrix_entry_bounded_approximation b * bounded_lie_approximation b / G + choice_q_H_pi_bound * ∑ b, matrix_entry_bounded_approximation b := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have e2 : I / t = 3 * (I * (1 / (3 * t))) := by
    field_simp
  have bounded_rational_projection_from_linear_map : 2 * (I / (3 * t)) = 2 * (I * (1 / (3 * t))) := by ring
  rw [e1]
  linarith

open Classical in
theorem density_formula {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B} {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ}
    (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework) (U : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) :
    smoothed_integral_transform (arith_frob_density L) K₀ ((R.q₀ : ℝ) ^ 2) U f f =
      ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * prime_power_integral_sum (p.1.1.P : ℕ) (R.L' p).dual_pair_condition_orthogonal_partial_sums_bilinear_forms ((R.q₀ : ℝ) ^ 2) U f := by
  rw [spectral_sum_expansion, R.prime_sum_expansion (fun P c => prime_power_integral_sum P c ((R.q₀ : ℝ) ^ 2) U f)]
  have hfl : ⌊(R.q₀ : ℝ) ^ 2⌋₊ = R.q₀ ^ 2 := by
    rw [← Nat.cast_pow, Nat.floor_natCast]
  rw [hfl]

end stepped_function_inequalities

open Classical in
theorem full_sieve_construction.sieve_point_approximation_and_distance (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) (hR : main_independence_existence L) (hC : smooth_sum_bound_property (arith_frob_density L)) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
      ∑ b, prime_expansion_integral (arith_frob_density L) K₀ (Real.log tendsto_to_zero_transverse_tendsto.x) (fiber_sum_of_weighted_function L tendsto_to_zero_transverse_tendsto.η tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure tendsto_to_zero_transverse_tendsto.start tendsto_to_zero_transverse_tendsto.ψ b) ≤
        tendsto_to_zero_transverse_tendsto.D / (tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x) - Real.log tendsto_to_zero_transverse_tendsto.q * ∑ b, weighted_integral_sum_spectral_character_approximation (Real.log tendsto_to_zero_transverse_tendsto.x) (fiber_sum_of_weighted_function L tendsto_to_zero_transverse_tendsto.η tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure tendsto_to_zero_transverse_tendsto.start tendsto_to_zero_transverse_tendsto.ψ b) +
          ∑ b, (weighted_integral_sum_spectral_character_approximation (Real.log tendsto_to_zero_transverse_tendsto.x) (fiber_sum_of_weighted_function L tendsto_to_zero_transverse_tendsto.η tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure tendsto_to_zero_transverse_tendsto.start tendsto_to_zero_transverse_tendsto.ψ b) *
              top_val (Real.log tendsto_to_zero_transverse_tendsto.x) (fiber_sum_of_weighted_function L tendsto_to_zero_transverse_tendsto.η tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure tendsto_to_zero_transverse_tendsto.start tendsto_to_zero_transverse_tendsto.ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 * weighted_integral_sum_spectral_character_approximation (Real.log tendsto_to_zero_transverse_tendsto.x) (fiber_sum_of_weighted_function L tendsto_to_zero_transverse_tendsto.η tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure tendsto_to_zero_transverse_tendsto.start tendsto_to_zero_transverse_tendsto.ψ b)) +
          Fintype.card (L ≃ₐ[ℚ] L) * Real.log Q *
            ∑ ν, (tendsto_to_zero_transverse_tendsto.num ν : ℝ) ^ 2 * Real.exp (-((tendsto_to_zero_transverse_tendsto.start ν : ℝ) * tendsto_to_zero_transverse_tendsto.η)) + tendsto_to_zero_transverse_tendsto.I / Real.sqrt tendsto_to_zero_transverse_tendsto.x := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hc₁⟩ := full_sieve_construction.loc_product_form_transfer hH hR β₀ A a K₀ Q cH
  obtain ⟨c₂, hc₂⟩ := full_sieve_construction.std_consequences (L := L) β₀ A a K₀ Q cH
  obtain ⟨C, hCK⟩ := hC K₀
  refine ⟨max c₁ c₂, fun threshold_n h_cubic_bound_9 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₁ threshold_n (le_of_max_le_left h_cubic_bound_9) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₂, hx₂⟩ := hc₂ threshold_n (le_of_max_le_right h_cubic_bound_9) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₃, hx₃⟩ := stepped_function_inequalities.log_square_lower_bound (L := L) β₀ A a K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₄, integral_point_val⟩ := stepped_function_inequalities.existence_of_threshold_x0_stepped_function_inequalities (L := L) β₀ A a K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework c B C
  obtain ⟨x₅, x_le_closure⟩ := stepped_function_inequalities.sum_local_bounds_global (L := L) β₀ A a K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework c B
  refine ⟨max (max x₁ x₂) (max (max x₃ x₄) (max x₅ 2)), fun tendsto_to_zero_transverse_tendsto R hx => ?_⟩
  have hxa : max x₁ x₂ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_left _ _) hx
  have hxb : max (max x₃ x₄) (max x₅ 2) ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_right _ _) hx
  have hx1 : x₁ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_left _ _) hxa
  have hx2 : x₂ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_right _ _) hxa
  have hx3 : x₃ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxb
  have h_x_le_shift : x₄ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxb
  have h_pow_five : x₅ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxb
  have h_two_le_x : (2 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxb
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := hx₁ tendsto_to_zero_transverse_tendsto R hx1
  obtain ⟨homogeneous_lift_valuation_coefficient_matrix_encoding, -⟩ := hx₂ tendsto_to_zero_transverse_tendsto R hx2
  have nonvanishing_log_representation := hx₃ tendsto_to_zero_transverse_tendsto R hx3
  have hce := integral_point_val tendsto_to_zero_transverse_tendsto R h_x_le_shift
  have hfe := x_le_closure tendsto_to_zero_transverse_tendsto R h_pow_five
  have one_le_x : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  have hxpos : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have hT : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.T := by linarith [tendsto_to_zero_transverse_tendsto.sc.sc_T_lower_bound]
  have h_continuous_3 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.T ^ c := one_le_pow₀ hT
  have hh : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.h := le_trans h_continuous_3 tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have ha₀ : 0 < tendsto_to_zero_transverse_tendsto.a₀ := by
    show 0 < tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x
    exact mul_pos (by linarith) hxpos
  have hlo : 1 ≤ tendsto_to_zero_transverse_tendsto.sc.lo :=
    le_trans (one_le_pow₀ (by nlinarith)) tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.lower_endpoint_bound
  have hη : 0 < tendsto_to_zero_transverse_tendsto.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) tendsto_to_zero_transverse_tendsto.eta_lower_bound_2
  have h_move_eq_2 : 0 < R.rescaled_eta := div_pos hη (by exact_mod_cast R.h_m0_pos)
  have hE : (1 : ℝ) < (a + 12) * cH + 10 * (a + 8) := by
    have : (1 : ℝ) ≤ cH := by exact_mod_cast R.c_h_lower_bound
    nlinarith [R.a_nonneg]
  have hxq : tendsto_to_zero_transverse_tendsto.x < R.q₀ := by
    calc tendsto_to_zero_transverse_tendsto.x = tendsto_to_zero_transverse_tendsto.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) hE
      _ ≤ R.q₀ := R.analytic_closure_bound
  have h_lift_mem_span : Real.log tendsto_to_zero_transverse_tendsto.x < Real.log R.q₀ := Real.log_lt_log hxpos hxq
  have hq₀ : (0 : ℝ) < R.q₀ := by exact_mod_cast R.q0_prime.pos
  have one_point_weighted_sum_probabilistic_independence_bounds : Real.exp (2 * Real.log R.q₀) ≤ (R.q₀ : ℝ) ^ 2 := by
    rw [show 2 * Real.log R.q₀ = Real.log ((R.q₀ : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_log (by positivity)]
  have h_approx_cond_14 : ∀ c p, 0 ≤ arith_frob_density L c p := by
    intro c p
    unfold arith_frob_density
    split_ifs <;> positivity
  have hF := fun b => stepped_function_inequalities.properties_stepped_function_inequalities R one_le_x b
  have h_e_le_m : ∀ b, 0 ≤ weighted_integral_sum_spectral_character_approximation (Real.log tendsto_to_zero_transverse_tendsto.x) (tendsto_to_zero_transverse_tendsto.field_access b) := fun b =>
    Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg (Real.log_nonneg one_le_x)
      fun u _ => mul_nonneg ((hF b).1 τ u) (Real.exp_pos _).le
  have hwt : ∀ p ∈ R.min_as_double_indicator_sum, 0 ≤ tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 := fun p _ => by
    show 0 ≤ Real.log (p.1.1.P : ℕ) / Fintype.card tendsto_to_zero_transverse_tendsto.w.D
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hsq : (∑ ν : Fin tendsto_to_zero_transverse_tendsto.N, ∑ τ, ∫ u in (0 : ℝ)..Real.log tendsto_to_zero_transverse_tendsto.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) ≤
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ∑ ν, (tendsto_to_zero_transverse_tendsto.num ν : ℝ) ^ 2 * Real.exp (-((tendsto_to_zero_transverse_tendsto.start ν : ℝ) * tendsto_to_zero_transverse_tendsto.η)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ν _ => ?_
    calc (∑ τ, ∫ u in (0 : ℝ)..Real.log tendsto_to_zero_transverse_tendsto.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) ≤
          ∑ alg_hom : L ≃ₐ[ℚ] L, (tendsto_to_zero_transverse_tendsto.num ν : ℝ) ^ 2 * Real.exp (-((tendsto_to_zero_transverse_tendsto.start ν : ℝ) * tendsto_to_zero_transverse_tendsto.η)) :=
          Finset.sum_le_sum fun τ _ => stepped_function_inequalities.integral_exp_bound_stepped_function_inequalities one_le_x ν τ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have key := stepped_function_inequalities.main_inequality_bound_stepped_function_inequalities (ι := Fin tendsto_to_zero_transverse_tendsto.I) (κ := R.supp) R.min_as_double_indicator_sum
    (fun b => prime_expansion_integral (arith_frob_density L) K₀ (Real.log tendsto_to_zero_transverse_tendsto.x) (tendsto_to_zero_transverse_tendsto.field_access b))
    (fun b => weighted_integral_sum_spectral_character_approximation (Real.log tendsto_to_zero_transverse_tendsto.x) (tendsto_to_zero_transverse_tendsto.field_access b)) (fun b => top_val (Real.log tendsto_to_zero_transverse_tendsto.x) (tendsto_to_zero_transverse_tendsto.field_access b))
    (fun b => ∑ τ, ∫ u in Real.log R.q₀..2 * Real.log R.q₀, box_expand R.rescaled_eta (Real.log R.q₀) tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access b) τ u)
    (fun b => smoothed_integral_transform (arith_frob_density L) K₀ ((R.q₀ : ℝ) ^ 2) (2 * Real.log R.q₀) (R.augmented_basis_function b) (R.augmented_basis_function b))
    (fun p => tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1)
    (fun p => 8 * Fintype.card (L ≃ₐ[ℚ] L) * (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ^ 2 * (R.L' p).exponential_threshold_diophantine_approximation_main_10 ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup - (R.L' p).m₁) /
        (R.L' p).P * ((((⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).eta_times_n1_minus_one + 1 / (((R.L' p).N₁ : ℝ) - 1)))
    (fun p b => prime_power_integral_sum (p.1.1.P : ℕ) (R.L' p).dual_pair_condition_orthogonal_partial_sums_bilinear_forms ((R.q₀ : ℝ) ^ 2) (2 * Real.log R.q₀) (R.augmented_basis_function b))
    (fun p b => (R.L' p).galois_averaged_triple_sum (R.flat_coefficient_extraction p.1 p.2 b))
    (tendsto_to_zero_transverse_tendsto.I : ℝ) tendsto_to_zero_transverse_tendsto.a₀ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) (Real.log R.q₀) R.rescaled_eta
    (((tendsto_to_zero_transverse_tendsto.K + 2 : ℕ) : ℝ) + 4)
    (2 * |C| * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ^ 2 * (((tendsto_to_zero_transverse_tendsto.K + 2 : ℕ) : ℝ) + 1) *
      Real.log R.q₀ * Real.exp (-(Real.log R.q₀ - Real.log tendsto_to_zero_transverse_tendsto.x) / 10))
    tendsto_to_zero_transverse_tendsto.D (R.r' * Real.log Q) (Real.log tendsto_to_zero_transverse_tendsto.q) (3 * Real.log tendsto_to_zero_transverse_tendsto.sc.lo) (Real.log Q) (Real.log tendsto_to_zero_transverse_tendsto.x ^ 2)
    (∑ ν : Fin tendsto_to_zero_transverse_tendsto.N, ∑ τ, ∫ u in (0 : ℝ)..Real.log tendsto_to_zero_transverse_tendsto.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u))
    (∑ ν, (tendsto_to_zero_transverse_tendsto.num ν : ℝ) ^ 2 * Real.exp (-((tendsto_to_zero_transverse_tendsto.start ν : ℝ) * tendsto_to_zero_transverse_tendsto.η))) (Real.sqrt tendsto_to_zero_transverse_tendsto.x)
    (by simp) (Nat.cast_nonneg _) ha₀ (by exact_mod_cast Fintype.card_pos)
    (Real.sqrt_pos.mpr hxpos) (Real.log_natCast_nonneg Q)
    (Finset.sum_nonneg fun ν _ => by positivity) h_e_le_m hwt
    (fun b => by
      obtain ⟨h0, hn, hs, hst, hj⟩ := hF b
      exact spectral_sum_inequality_spectral_character_approximation (arith_frob_density L) h_approx_cond_14 K₀ C hCK h_move_eq_2 (Real.log_nonneg one_le_x) h_lift_mem_span one_point_weighted_sum_probabilistic_independence_bounds (tendsto_to_zero_transverse_tendsto.field_access b)
        (box_expand R.rescaled_eta (Real.log R.q₀) tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access b)) h0 hn hs hst hj (windowed_nonneg hn) (windowed_le_n h0)
        (fun τ u hu => windowed_vanishes_outside h_move_eq_2 τ hu) (fun τ => windowed_step_function_property h_move_eq_2 τ))
    (fun b => by
      obtain ⟨h0, hn, hs, hst, hj⟩ := hF b
      exact summed_integral_lower_bound h_move_eq_2 (Real.log_nonneg one_le_x) h_lift_mem_span.le h0 hn hs hst hj)
    (fun b => stepped_function_inequalities.density_formula R _ _)
    (fun p _ b => by
      have h := main_structure_spectral_character_approximation.flat_lower_bound_diophantine_approximation_main_10 (homogeneous_lift_valuation_coefficient_matrix_encoding p b) ((R.q₀ : ℝ) ^ 2) (2 * Real.log R.q₀)
      have hsum : (∑ k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b}, R.S k.1) = R.augmented_basis_function b := by
        funext τ u
        simp only [Finset.sum_apply]
        exact stepped_function_inequalities.sum_over_fiber_equals_total R one_le_x b τ u
      have hfb : (fun τ j => ∑ k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b}, (R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) τ j) =
          R.flat_coefficient_extraction p.1 p.2 b := by
        funext τ j
        exact (Finset.sum_subtype (Finset.univ.filter fun k => R.index_to_component k = b) (fun k => by simp)
          (fun k => (R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k) τ j)).symm
      rw [hsum, hfb] at h
      exact h)
    nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (R.logarithmic_upper_bound_spectral_character_approximation hlo) nonvanishing_log_representation hce hfe hsq
  exact key

open Classical in
theorem sieve_data_spectral_character_approximation.sum_bound_with_vanishing_index {β₀ A a : ℝ} {c : ℕ} {B : ℝ} (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (hI : tendsto_to_zero_transverse_tendsto.I = 0) (K₀ : ℕ)
    (C : ℝ) :
    ∑ b, prime_expansion_integral (arith_frob_density L) K₀ (Real.log tendsto_to_zero_transverse_tendsto.x) (fiber_sum_of_weighted_function L tendsto_to_zero_transverse_tendsto.η tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure tendsto_to_zero_transverse_tendsto.start tendsto_to_zero_transverse_tendsto.ψ b) ≤
      tendsto_to_zero_transverse_tendsto.D / (tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x) - Real.log tendsto_to_zero_transverse_tendsto.q * ∑ b, weighted_integral_sum_spectral_character_approximation (Real.log tendsto_to_zero_transverse_tendsto.x) (fiber_sum_of_weighted_function L tendsto_to_zero_transverse_tendsto.η tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure tendsto_to_zero_transverse_tendsto.start tendsto_to_zero_transverse_tendsto.ψ b) +
        ∑ b, (weighted_integral_sum_spectral_character_approximation (Real.log tendsto_to_zero_transverse_tendsto.x) (fiber_sum_of_weighted_function L tendsto_to_zero_transverse_tendsto.η tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure tendsto_to_zero_transverse_tendsto.start tendsto_to_zero_transverse_tendsto.ψ b) *
            top_val (Real.log tendsto_to_zero_transverse_tendsto.x) (fiber_sum_of_weighted_function L tendsto_to_zero_transverse_tendsto.η tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure tendsto_to_zero_transverse_tendsto.start tendsto_to_zero_transverse_tendsto.ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
          Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 * weighted_integral_sum_spectral_character_approximation (Real.log tendsto_to_zero_transverse_tendsto.x) (fiber_sum_of_weighted_function L tendsto_to_zero_transverse_tendsto.η tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure tendsto_to_zero_transverse_tendsto.start tendsto_to_zero_transverse_tendsto.ψ b)) +
        C * ∑ ν, (tendsto_to_zero_transverse_tendsto.num ν : ℝ) ^ 2 * Real.exp (-((tendsto_to_zero_transverse_tendsto.start ν : ℝ) * tendsto_to_zero_transverse_tendsto.η)) + tendsto_to_zero_transverse_tendsto.I / Real.sqrt tendsto_to_zero_transverse_tendsto.x := by
  have hN : tendsto_to_zero_transverse_tendsto.N = 0 := by
    by_contra h
    have := (tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ⟨0, Nat.pos_of_ne_zero h⟩).isLt
    omega
  haveI : IsEmpty (Fin tendsto_to_zero_transverse_tendsto.I) := by rw [hI]; infer_instance
  haveI : IsEmpty (Fin tendsto_to_zero_transverse_tendsto.N) := by rw [hN]; infer_instance
  have hD := stepped_function_inequalities.nonneg_D_when_N_zero hN
  have hT : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.T := by linarith [tendsto_to_zero_transverse_tendsto.sc.sc_T_lower_bound]
  have hh : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.h := le_trans (one_le_pow₀ hT) tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have hx : 0 < tendsto_to_zero_transverse_tendsto.x := by
    have h1 := tendsto_to_zero_transverse_tendsto.sc.n_at_least_one
    rw [tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.n_eq] at h1
    exact Nat.ceil_pos.mp h1
  simp only [Finset.univ_eq_empty, Finset.sum_empty, hI, Nat.cast_zero, zero_div, mul_zero, sub_zero,
    add_zero]
  exact div_nonneg hD (by positivity)

end spectral_character_approximation
