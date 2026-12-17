module

public import Proofs.diophantine_sieve_frames
public import Proofs.diophantine_approximation_thresholds
public import Proofs.crt_zmod_pair_embedding
public import Proofs.sieve_support_threshold
public import Proofs.reindexing_error_bounds
public import Proofs.zmod_cast_approximation
public import Proofs.main_technical_estimate
public import Proofs.pl_preserves_distance
public import Proofs.admissible_function_sieve

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

theorem main_sieve_existence_diophantine_sieve_existence (hH : uniform_nonempty_property) : ∃ h_threshold C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ, ∀ {B x witt_vector_root_data Θ : ℝ} {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → grid_function_type} {m e : ℕ} {f : σ → ℕ} {D R o ε : ℝ} (N : ℕ),
    1 ≤ x → partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η (Fintype.card σ) →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n →
    (e : ℝ) * Real.log 2 ≤ witt_vector_root_data → 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 → 0 ≤ ε → ε ≤ 1 / 2 →
    (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m 0 (subexponential_matrix.log_threshold_exponent η)) → (∀ α, 5 * sc.n ≤ f α) → (∀ α, f α + 2 * sc.n ≤ e) →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    approximation_data_admissible_function_sieve w sc h η P (fun _ : σ => 2 ^ e) D R o ε →
    Nonempty (approximation_data_admissible_function_sieve w sc h η (fun p : σ × Fin N => P p.1) (fun p : σ × Fin N => 2 ^ f p.1)
      (N * (D - h * (∑ α, grid_function_type.wt (P α) η m 0 (subexponential_matrix.log_threshold_exponent η) * ((e : ℝ) - f α)) * Real.log 2) +
        C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2))
      (Θ ^ 13 * Real.sqrt N) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (ε + 2 * η)) := by
  obtain ⟨cr, computable_bound_existence_established⟩ := main_transference_theorem_spectral_character_approximation hH
  obtain ⟨h_frame_existence, h_frame_mid, hmid⟩ := frame_existence_single_diophantine_sieve_existence cr
  obtain ⟨h_lower_bound_17, hfr⟩ := frame_existence_finite_type cr
  obtain ⟨h_bound_105, h_frame, h_det_norm_lower_bound⟩ := frame_existence_with_nonempty hH cr
  obtain ⟨main_approx, h_reindexing, hcop⟩ := reindexing_and_product_bounds.main_existence_theorem_reindexing_and_product_bounds hH
  obtain ⟨h_existence_2, asymptotic_bound_3, C, spectrum_map_comp, hnum⟩ := main_technical_estimates.main_technical_estimate_main_technical_estimates cr
  obtain ⟨h_sieve_result_5, h_approx_14, hsup⟩ := existence_of_bounded_approximation_zero_shift hH
  refine ⟨max (max (max h_frame_existence h_lower_bound_17) (max h_bound_105 main_approx)) (max h_existence_2 h_sieve_result_5),
    max (max (max h_frame_mid cr) (max h_frame h_reindexing)) (max asymptotic_bound_3 h_approx_14), C, spectrum_map_comp, ?_⟩
  intro ce hce
  simp only [max_le_iff] at hce
  obtain ⟨⟨⟨h_first_component, obtain_pair_3⟩, h_component_3, h_triple_component_4⟩, h_pair, h_pair_5⟩ := hce
  obtain ⟨mixed_convex_flow, hM⟩ := hmid ce h_first_component
  obtain ⟨cF, hF⟩ := hfr ce obtain_pair_3
  obtain ⟨tower_height_base, hB⟩ := h_det_norm_lower_bound ce h_component_3
  obtain ⟨mod_Mprime_lift, h_aeval_eq_2⟩ := hcop ce h_triple_component_4
  obtain ⟨cN, hN⟩ := hnum ce h_pair
  obtain ⟨cS, hS⟩ := hsup ce h_pair_5
  refine ⟨max (max (max mixed_convex_flow cF) (max tower_height_base mod_Mprime_lift)) (max cN cS), ?_⟩
  intro B x witt_vector_root_data Θ w sc h η σ _ _ _ P m e f D R o ε N hx hst r_nonneg h_poly_eval_zero_2 hD0 h_threshold_bound_6 h_o_nonneg h_bound_127 hm he hlo hε0 epsilon_minus_one_mem hP
    h_grid_bound hf2 hN1 hN2 s
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans hst.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have hh : 0 < h := by linarith
  have hη : 0 < η := hst.h_eta_pos_4
  have eta_bound : η ≤ 1 / 50 := hst.step.eta_le_s_neg_three.trans (by norm_num)
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hst.step.ge
  have b_field : witt_vector_root_data ≤ Θ := hst.w_le_theta
  have sM := hst.mono (c' := mixed_convex_flow) (C₀' := h_frame_mid) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have sF := hst.mono (c' := cF) (C₀' := cr) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have filter_bilinear_form_step := hst.mono (c' := tower_height_base) (C₀' := h_frame) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have gaussian_sum := hst.mono (c' := mod_Mprime_lift) (C₀' := h_reindexing) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have scaled_partial_sum_probabilistic_independence_bounds_3 := hst.mono (c' := cN) (C₀' := asymptotic_bound_3) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have eta_to_fourth := hst.mono (c' := cS) (C₀' := h_approx_14) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  set W : σ → ℝ := fun α => grid_function_type.wt (P α) η m 0 (subexponential_matrix.log_threshold_exponent η) with h_weight_def
  have hW : ∀ α, 0 ≤ W α ∧ W α ≤ sc.n := by
    intro α
    obtain ⟨h0, h1⟩ := wt_at_threshold_le_m (P := P α) (m := m) hη (hst.step.eta_le_s_neg_three.trans (by norm_num)) (hP α).2.1
    exact ⟨h0, h1.trans (by exact_mod_cast hm)⟩
  obtain ⟨term_nlicfo, h_witness_58, h_component_2, obtain_component_3, decomposition_component, h_witness_79, h_large_obtain, decomp_component, h_witness_45, h_tuple_5, h_all, h_tuple_element, h_component_4, h_result_12, h_scaled_sum_bound, h_scaled_sum, h_last_component_12⟩ :=
    hN (W := W) hx scaled_partial_sum_probabilistic_independence_bounds_3 hD0 h_threshold_bound_6 h_o_nonneg h_bound_127 hε0 epsilon_minus_one_mem hlo he h_grid_bound hf2 hN1 hN2 hW
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_log_two_nonneg : ∀ k : ℕ, Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
    intro k; push_cast; exact Real.log_pow 2 k
  have hfe : ∀ α, (f α : ℝ) * Real.log 2 ≤ e * Real.log 2 := by
    intro α
    have : (f α : ℝ) ≤ e := by exact_mod_cast (le_trans (Nat.le_add_right _ _) (hf2 α))
    exact mul_le_mul_of_nonneg_right this linear_le_tower.le
  have h_n2_applied : Θ ^ 2 ≤ (N : ℝ) := (pow_le_pow_right₀ h_defect_lower_bound (by norm_num)).trans hN1
  obtain ⟨log_height_rational_bound, box_extension_bound, -⟩ := h_aeval_eq_2 N hx gaussian_sum hm hP (fun _ => by rw [h_log_two_nonneg]; linarith) r_nonneg h_poly_eval_zero_2 hD0 h_threshold_bound_6 h_o_nonneg h_bound_127
    hε0 (by linarith) h_n2_applied hN2 s
  obtain ⟨hsupp, -⟩ := hS (U := sc.T / 4) hx eta_to_fourth hm le_rfl
  have h_move_eq_2 : ∀ α, Nonempty (w.field_sieve_data sc (2 ^ e) ((P α).iterative_join h η)) := by
    intro α
    refine (hsupp (P α) (hP α)).1 _ ?_ ?_
    · rw [h_log_two_nonneg]; exact hlo
    · rw [h_log_two_nonneg]; linarith
  let J : ∀ α, w.field_sieve_data sc ((fun _ : σ => 2 ^ e) α) (approx_bound_fn h η P α) := fun α => (h_move_eq_2 α).some
  have hcell : ∀ α, ∃ ζ : structure_with_cell_distance_bound w sc (2 ^ f α) ((P α).iterative_join h η), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
    intro α
    refine (hsupp _ (hP α)).2 _ ?_ ?_
    · rw [h_log_two_nonneg]
      have : (5 * sc.n : ℝ) ≤ f α := by exact_mod_cast h_grid_bound α
      push_cast
      exact mul_le_mul_of_nonneg_right this linear_le_tower.le
    · rw [h_log_two_nonneg]; linarith [hfe α]
  set G := spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (subexponential_matrix.log_threshold_exponent η) with hG
  have hβ : G.β = h := by simp [hG, spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.geometric_grid_config]
  have h_card_bound_14 := hM (M := Fintype.card σ) (z := e * Real.log 2) hh hη eta_bound hx sM h_component_2 he obtain_component_3
  have hE : ∀ α : σ, 3 * sc.n * Real.log sc.Y ≤ (((fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ∧
      (((fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ≤ e * Real.log 2 := fun _ => ⟨hlo, le_rfl⟩
  obtain ⟨Ω, h_extra_hypothesis_4⟩ := hF (σ := σ) (P := P) (N := N) (e := fun _ : σ => e) (z := e * Real.log 2) hh hη eta_bound hx sF hm
    hP hst.step.names hE decomposition_component h_witness_79
  obtain ⟨hB1, etale_lifting_3, p_adic_instances⟩ := hB (w := w) (σ := σ) (P := P) (e := fun _ : σ => e) (z := e * Real.log 2) hx filter_bilinear_form_step hm hP
    he hE
  have hI : isometry_on_units w.A := fun ℓ _ _ hx hx' => pl_preserves_distance w.exact ℓ hx hx'
  obtain ⟨ceiling_of_N, _, -, -, -, one_point_weighted_sum_probabilistic_independence_bounds⟩ := computable_bound_existence_established w hI sc G Θ (e * Real.log 2) h_card_bound_14 σ N (approx_bound_fn h η P) (fun _ : σ => 2 ^ e) Ω h_extra_hypothesis_4
    J (fun _ : σ => 2 ^ (e + 2 * sc.n)) (fun α => by rw [hβ]; exact hB1 α) (fun α => etale_lifting_3 α)
    (fun α Q _ h1 h2 => p_adic_instances α Q h1 h2) Finset.univ (fun α => 2 ^ f α) (fun α _ => h_large_obtain α)
    (fun α _ => by rw [hβ]; exact decomp_component α) (fun α _ => (hcell α).choose)
    (fun α _ X hX => (hcell α).choose_spec.sq_norm_eq_integral_sq X hX)
    (reindexing_and_product_bounds.reindex_boxed_vector N s.y) (Θ ^ 3 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) (ε + η)
    (fun X hX => ⟨log_height_rational_bound X hX, box_extension_bound J X hX⟩) h_witness_45 h_tuple_5 (by positivity) (by rw [hβ]; exact h_all)
    (by positivity) h_tuple_element (by positivity) h_component_4
  obtain ⟨st⟩ := main_technical_estimates.main_approximation_existence_main_technical_estimates (w := w) (sc := sc) (h := h) (η := η) (P := P) J
    (fun α _ => (hcell α).choose) (fun α _ => (hcell α).choose_spec) _ one_point_weighted_sum_probabilistic_independence_bounds
    (ε' := ε + 2 * η) (by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right h_last_component_12 (Real.sqrt_nonneg _))
  have hsum : ∑ α ∈ Finset.univ, spectral_character_approximation.sum_of_integrals sc.n (approx_bound_fn h η P α) *
        (Real.log (((fun _ : σ => 2 ^ e) α : ℕ) : ℝ) - Real.log (((fun α => 2 ^ f α) α : ℕ) : ℝ) -
          (2 * cr + 1) * Real.log (G.β * sc.T)) =
      ∑ α, h * W α * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) - (2 * cr + 1) * Real.log (h * sc.T)) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    have h1 : spectral_character_approximation.sum_of_integrals sc.n (approx_bound_fn h η P α) = h * W α := evaluation_identity_diophantine_sieve_existence hh hη hm (hP α)
    rw [h1, hβ, h_log_two_nonneg e]
  obtain ⟨st', -⟩ := approximation_data_admissible_function_sieve.mono (D' := N * (D - h * (∑ α, grid_function_type.wt (P α) η m 0 (subexponential_matrix.log_threshold_exponent η) * ((e : ℝ) - f α)) *
      Real.log 2) + C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2))
    (R' := Θ ^ 13 * Real.sqrt N) (o' := Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (ε' := ε + 2 * η)
    (by
      show N * D + h - N * ∑ α ∈ Finset.univ, spectral_character_approximation.sum_of_integrals sc.n (approx_bound_fn h η P α) *
          (Real.log (((fun _ : σ => 2 ^ e) α : ℕ) : ℝ) - Real.log (((fun α => 2 ^ f α) α : ℕ) : ℝ) -
            (2 * cr + 1) * Real.log (G.β * sc.T)) +
          ((Fintype.card σ * N : ℕ) : ℝ) * G.β *
            (20 * (ε + η) * sc.n * (e * Real.log 2) ^ 2 + 10 / (e * Real.log 2)) ≤ _
      rw [hsum, hβ]
      exact h_scaled_sum_bound)
    h_result_12 h_scaled_sum le_rfl st
  exact ⟨st'⟩

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence
