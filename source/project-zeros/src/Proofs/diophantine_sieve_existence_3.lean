module

public import Proofs.root_monotonicity_diophantine
public import Proofs.bounded_approximation_decay
public import Proofs.independent_concentration
public import Proofs.diophantine_sieve_frames
public import Proofs.sieve_support_threshold
public import Proofs.sieve_existence_bounds
public import Proofs.asymptotic_complexity_bound
public import Proofs.gauss_sum_transfer
public import Proofs.pl_preserves_distance

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

theorem main_existence_bound_theorem_diophantine_sieve_existence (hH : uniform_nonempty_property) : ∃ h_threshold C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ, ∀ {B x witt_vector_root_data Θ : ℝ} {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {θ : ℝ≥0} {K P : σ → grid_function_type} {m e ex e₃ : ℕ} {D R o ε Λ e₀ U δ δ₁ : ℝ} (N : ℕ),
    1 ≤ x → partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η (2 * Fintype.card σ) →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n → (e : ℝ) * Real.log 2 ≤ witt_vector_root_data →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 → 0 ≤ ε → ε ≤ 1 / 2 →
    (∀ α, (K α).valid_encoding_structure_conditional_midpoint_protocol m 0 (subexponential_matrix.log_threshold_exponent η)) → (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m 0 (subexponential_matrix.log_threshold_exponent η)) →
    0 ≤ Λ → Λ ≤ Θ → 0 ≤ e₀ → e₀ ≤ sc.T ^ (-(1 / 2 : ℝ)) → ex ≤ e →
    3 * sc.n * Real.log sc.Y ≤ ex * Real.log 2 → Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    sigma_sieve_data w sc h η σ θ K P e ex e₃ D R o ε (sc.T ^ (1 / 1000 : ℝ)) Λ e₀ (3 * sc.n * Real.log sc.Y) U δ δ₁ →
    ∃ v : approximation_data_field_sieve_construction w (Box fun _ : σ × Fin N => 2 ^ ex),
      shift_invariance_bounds v (Θ ^ 13 * Real.sqrt N)
        (N * (D - h * (∑ α, grid_function_type.wt (cap_threshold θ K α) η m 0 (subexponential_matrix.log_threshold_exponent η)) * e * Real.log 2) +
          C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2))
        (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) ∧
      valuation_ordering_property v (sc.T ^ (1 / 1000 : ℝ)) (Θ ^ 11 * N) (2 * N * e₀) ∧
      zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η fun p : σ × Fin N => P p.1) v (3 * sc.n * Real.log sc.Y) U δ ∧
      ∀ ζ : ∀ p : σ × Fin N, structure_with_cell_distance_bound w sc (2 ^ e₃) (approx_bound_fn h η (fun p : σ × Fin N => P p.1) p),
        (∀ p, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ p)) →
        Le zmod_shift_add v (approximation_data_field_sieve_construction.iInf_mem_x fun p => (ζ p).toapproximation_data_field_sieve_construction) (δ₁ * Real.sqrt (Fintype.card (σ × Fin N))) := by
  obtain ⟨cr, hdr⟩ := main_transference_theorem_main_sieve_estimate hH
  obtain ⟨h_frame_existence, h_frame_mid, hmid⟩ := frame_existence_single_diophantine_sieve_existence cr
  obtain ⟨h_lower_bound_17, hfr⟩ := frame_existence_finite_type cr
  obtain ⟨h_bound_105, h_frame, h_det_norm_lower_bound⟩ := frame_existence_with_nonempty hH cr
  obtain ⟨main_approx, h_reindexing, hcop⟩ := reindexing_and_product_bounds.main_existence_theorem_reindexing_and_product_bounds hH
  obtain ⟨h_existence_2, asymptotic_bound_3, C, spectrum_map_comp, hnum⟩ := extension_existence_and_fiber_construction.asymptotic_complexity_bound cr
  obtain ⟨h_sieve_result_5, h_approx_14, hsup⟩ := existence_of_bounded_approximation_zero_shift hH
  obtain ⟨h_params_exist, hfac⟩ := existence_of_parameters_with_bounds_diophantine_sieve_existence 0
  refine ⟨max (max (max h_frame_existence h_lower_bound_17) (max h_bound_105 main_approx)) (max (max h_existence_2 h_sieve_result_5) h_params_exist),
    max (max (max h_frame_mid cr) (max h_frame h_reindexing)) (max asymptotic_bound_3 h_approx_14), C, spectrum_map_comp, ?_⟩
  intro ce hce
  simp only [max_le_iff] at hce
  obtain ⟨⟨⟨h_first_component, obtain_pair_3⟩, h_component_3, h_triple_component_4⟩, ⟨h_pair, h_pair_5⟩, h_extracted_result⟩ := hce
  obtain ⟨mixed_convex_flow, hM⟩ := hmid ce h_first_component
  obtain ⟨cF, hF⟩ := hfr ce obtain_pair_3
  obtain ⟨tower_height_base, hB⟩ := h_det_norm_lower_bound ce h_component_3
  obtain ⟨mod_Mprime_lift, h_aeval_eq_2⟩ := hcop ce h_triple_component_4
  obtain ⟨cN, hN⟩ := hnum ce h_pair
  obtain ⟨cS, hS⟩ := hsup ce h_pair_5
  obtain ⟨scalar_multiple_of_set_sequence, h_support_finite_4⟩ := hfac ce h_extracted_result
  refine ⟨max (max (max mixed_convex_flow cF) (max tower_height_base mod_Mprime_lift)) (max (max cN cS) scalar_multiple_of_set_sequence), ?_⟩
  intro B x witt_vector_root_data Θ w sc h η σ _ _ _ θ K P m e ex e₃ D R o ε Λ e₀ U δ δ₁ N hx hst extension_defect threshold_bound_indexing_construction r_nonneg h_poly_eval_zero_2 hD0 h_threshold_bound_6
    h_o_nonneg h_bound_127 hm he h_delta_nonneg_3 hδ1 delta_sum_nonneg h_sqrt_bound_10 hε0 epsilon_minus_one_mem hK hP h_norm_nonzero scaled_sum_bound h_e0_pos h_ineq_10 hex hlo hN1 hN2 group_span_via_action
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans hst.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have hh : 0 < h := by linarith
  have hη : 0 < η := hst.h_eta_pos_4
  have eta_bound : η ≤ 1 / 50 := hst.step.eta_le_s_neg_three.trans (by norm_num)
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hst.step.ge
  have hcard : Fintype.card (σ ⊕ σ) ≤ 2 * Fintype.card σ := by rw [Fintype.card_sum]; omega
  have sM := hst.mono (c' := mixed_convex_flow) (C₀' := h_frame_mid) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have sF := hst.mono (c' := cF) (C₀' := cr) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have filter_bilinear_form_step := hst.mono (c' := tower_height_base) (C₀' := h_frame) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have gaussian_sum := hst.mono (c' := mod_Mprime_lift) (C₀' := h_reindexing) hx (by simp [le_max_iff]) (by simp [le_max_iff]) hcard
  have scaled_partial_sum_probabilistic_independence_bounds_3 := hst.mono (c' := cN) (C₀' := asymptotic_bound_3) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have eta_to_fourth := hst.mono (c' := cS) (C₀' := h_approx_14) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have subspace_family_trivial := hst.mono (c' := scalar_multiple_of_set_sequence) (C₀' := 0) hx (by simp [le_max_iff]) (Nat.zero_le _) le_rfl
  obtain ⟨-, -, -, -, -, -, sieve_card_bound, -⟩ := h_support_finite_4 hx subspace_family_trivial
  set taylor_coefficient_matrix : σ ⊕ σ → grid_function_type := Sum.elim P (cap_threshold θ K) with full_partition
  have h_t_upper : ∀ α, (taylor_coefficient_matrix α).valid_encoding_structure_conditional_midpoint_protocol m 0 (subexponential_matrix.log_threshold_exponent η) := by
    rintro (i | i)
    · exact hP i
    · exact scaled_poly_preserves_bound θ hK i
  set W : σ → ℝ := fun i => grid_function_type.wt (cap_threshold θ K i) η m 0 (subexponential_matrix.log_threshold_exponent η) with h_weight_def
  have hW : ∀ i, 0 ≤ W i ∧ W i ≤ sc.n := by
    intro i
    obtain ⟨h0, h1⟩ := wt_at_threshold_le_m (P := cap_threshold θ K i) (m := m) hη (hst.step.eta_le_s_neg_three.trans (by norm_num))
      (scaled_poly_preserves_bound θ hK i).2.1
    exact ⟨h0, h1.trans (by exact_mod_cast hm)⟩
  obtain ⟨term_nlicfo, h_witness_58, h_component_2, obtain_component_3, decomposition_component, h_witness_79, h_large_obtain, decomp_component, h_witness_45, h_tuple_5, h_all, h_tuple_element, h_component_4, obtain_fourteenth, term_bdgeza, h_tuple_component_4, h_obtain_component, place_ideal_bound,
    h_result_12, h_scaled_sum_bound, h_scaled_sum⟩ := hN (W := W) hx scaled_partial_sum_probabilistic_independence_bounds_3 hD0 h_threshold_bound_6 h_o_nonneg h_bound_127 hε0 epsilon_minus_one_mem h_norm_nonzero scaled_sum_bound hex hlo he hN1 hN2 hW
  obtain ⟨s, h_existence_6, h_frame_cond, bound_monotone_exponent⟩ := extension_existence_and_fiber_construction.existence_with_le_bounds group_span_via_action N
  have b_field : witt_vector_root_data ≤ Θ := hst.w_le_theta
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ex_log_two_le_e_log_two : (ex : ℝ) * Real.log 2 ≤ e * Real.log 2 := by
    have : (ex : ℝ) ≤ e := by exact_mod_cast hex
    exact mul_le_mul_of_nonneg_right this linear_le_tower.le
  have h_log_two_nonneg : ∀ k : ℕ, Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
    intro k; push_cast; exact Real.log_pow 2 k
  have h_log_inverse_eq : ∀ α, Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) α : ℕ) : ℝ) ≤ e * Real.log 2 := by
    rintro (i | i)
    · simp only [Sum.elim_inl]; rw [h_log_two_nonneg]; linarith
    · simp only [Sum.elim_inr]; rw [h_log_two_nonneg]
  have h_n2_applied : Θ ^ 2 ≤ (N : ℝ) := (pow_le_pow_right₀ h_defect_lower_bound (by norm_num)).trans hN1
  obtain ⟨log_height_rational_bound, box_extension_bound, h_log_height_bound_5⟩ := h_aeval_eq_2 N hx gaussian_sum hm h_t_upper (fun α => (h_log_inverse_eq α).trans (he.trans b_field)) r_nonneg h_poly_eval_zero_2 hD0
    h_threshold_bound_6 h_o_nonneg h_bound_127 hε0 (by linarith) h_n2_applied hN2 s
  obtain ⟨hsupp, -⟩ := hS (U := sc.T / 4) hx eta_to_fourth hm le_rfl
  have h_move_eq_2 : ∀ α, Nonempty (w.field_sieve_data sc (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) α)
      ((taylor_coefficient_matrix α).iterative_join h η)) := by
    intro α
    refine (hsupp (taylor_coefficient_matrix α) (h_t_upper α)).1 _ ?_ ?_
    · rcases α with i | i
      · simp only [Sum.elim_inl]; rw [h_log_two_nonneg]; exact hlo
      · simp only [Sum.elim_inr]; rw [h_log_two_nonneg]; linarith
    · linarith [h_log_inverse_eq α]
  let J : ∀ α, w.field_sieve_data sc (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) α) (approx_bound_fn h η taylor_coefficient_matrix α) :=
    fun α => (h_move_eq_2 α).some
  have hcell : ∀ i : σ, ∃ ζ : structure_with_cell_distance_bound w sc (2 ^ (5 * sc.n)) ((cap_threshold θ K i).iterative_join h η), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
    intro i
    refine (hsupp _ (scaled_poly_preserves_bound θ hK i)).2 _ ?_ ?_
    · rw [h_log_two_nonneg]; push_cast; exact le_rfl
    · rw [h_log_two_nonneg]; push_cast; exact h_witness_58
  set G := spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (subexponential_matrix.log_threshold_exponent η) with hG
  have hβ : G.β = h := by simp [hG, spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.geometric_grid_config]
  have h_card_bound_14 := hM (M := 2 * Fintype.card σ) (z := e * Real.log 2) hh hη eta_bound hx sM h_component_2 he obtain_component_3
  have hE : ∀ α, 3 * sc.n * Real.log sc.Y ≤ ((Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ∧
      ((Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ≤ e * Real.log 2 := by
    rintro (i | i)
    · exact ⟨hlo, ex_log_two_le_e_log_two⟩
    · exact ⟨hlo.trans ex_log_two_le_e_log_two, le_rfl⟩
  have h_card_bound_44 : (Fintype.card (σ ⊕ σ) : ℝ) ≤ Θ := (Nat.cast_le.mpr hcard).trans hst.step.names
  obtain ⟨Ω, h_extra_hypothesis_4⟩ := hF (σ := σ ⊕ σ) (P := taylor_coefficient_matrix) (N := N) (e := Sum.elim (fun _ : σ => ex) (fun _ : σ => e))
    (z := e * Real.log 2) hh hη eta_bound hx sF hm h_t_upper h_card_bound_44 hE decomposition_component h_witness_79
  have h_q_exists_6 : (fun α : σ ⊕ σ => 2 ^ (Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α)) =
      Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) := by
    funext α; rcases α with i | i <;> rfl
  rw [h_q_exists_6] at h_extra_hypothesis_4
  obtain ⟨hB1, etale_lifting_3, p_adic_instances⟩ := hB (w := w) (σ := σ ⊕ σ) (P := taylor_coefficient_matrix) (e := Sum.elim (fun _ : σ => ex) (fun _ : σ => e))
    (z := e * Real.log 2) hx filter_bilinear_form_step hm h_t_upper he hE
  have hI : isometry_on_units w.A := fun ℓ _ _ hx hx' => pl_preserves_distance w.exact ℓ hx hx'
  have hsum : ∑ i : σ, spectral_character_approximation.sum_of_integrals sc.n (approx_bound_fn h η taylor_coefficient_matrix (Sum.inr i)) *
        (Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (Sum.inr i) : ℕ) : ℝ) -
          Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * cr + 1) * Real.log (G.β * sc.T)) =
      ∑ i, h * W i * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) -
        (2 * cr + 1) * Real.log (h * sc.T)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : spectral_character_approximation.sum_of_integrals sc.n (approx_bound_fn h η taylor_coefficient_matrix (Sum.inr i)) = h * W i := evaluation_identity_diophantine_sieve_existence hh hη hm (scaled_poly_preserves_bound θ hK i)
    rw [h1, hβ]
    simp only [Sum.elim_inr]
    rw [h_log_two_nonneg e]
  obtain ⟨ceiling_of_N, _, y', -, -, w_exists, h_j_related, h_diff_fourth_pow_bound, g_succ_le_iterate⟩ := hdr w hI sc G Θ (e * Real.log 2) h_card_bound_14 σ σ N
    (approx_bound_fn h η taylor_coefficient_matrix) (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)) Ω h_extra_hypothesis_4 J
    (fun α => 2 ^ (Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α + 2 * sc.n))
    (by intro α; rw [hβ]; rcases α with i | i
        · exact hB1 (Sum.inl i)
        · exact hB1 (Sum.inr i))
    (by intro α; rcases α with i | i
        · exact etale_lifting_3 (Sum.inl i)
        · exact etale_lifting_3 (Sum.inr i))
    (by intro α Q _ h1 h2; rcases α with i | i
        · exact p_adic_instances (Sum.inl i) Q h1 h2
        · exact p_adic_instances (Sum.inr i) Q h1 h2)
    (fun _ : σ => 2 ^ (5 * sc.n)) (fun _ => h_large_obtain) (fun _ => by rw [hβ]; exact decomp_component)
    (fun i => (hcell i).choose) (fun i X hX => (hcell i).choose_spec.sq_norm_eq_integral_sq X hX)
    (reindexing_and_product_bounds.reindex_boxed_vector N s.y) (Θ ^ 3 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) (ε + η)
    (fun X hX => ⟨log_height_rational_bound X hX, box_extension_bound J X hX⟩) h_witness_45 h_tuple_5 (by positivity) (by rw [hβ]; exact h_all)
    (by positivity) h_tuple_element (by positivity) h_component_4 (h * sc.T ^ 2) sc.T sc.T⁻¹ sieve_card_bound term_bdgeza (by rw [hβ]; exact obtain_fourteenth)
    (by
      show N * D + h - N * ∑ i : σ, spectral_character_approximation.sum_of_integrals sc.n (approx_bound_fn h η taylor_coefficient_matrix (Sum.inr i)) *
          (Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (Sum.inr i) : ℕ) : ℝ) -
            Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * cr + 1) * Real.log (G.β * sc.T)) +
          ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * G.β *
            (20 * (ε + η) * sc.n * (e * Real.log 2) ^ 2 + 10 / (e * Real.log 2)) ≤ h * sc.T ^ 2 / 10 ^ 9
      rw [hsum, hβ]
      exact h_tuple_component_4)
  refine ⟨y', ?_, ?_, ?_, ?_⟩
  · refine predicate_monotone_upper_predicate_height_bounds w_exists h_result_12 ?_ h_scaled_sum
    show N * D + h - N * ∑ i : σ, spectral_character_approximation.sum_of_integrals sc.n (approx_bound_fn h η taylor_coefficient_matrix (Sum.inr i)) *
        (Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (Sum.inr i) : ℕ) : ℝ) -
          Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * cr + 1) * Real.log (G.β * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * G.β *
          (20 * (ε + η) * sc.n * (e * Real.log 2) ^ 2 + 10 / (e * Real.log 2)) +
        sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ _
    rw [hsum, hβ]
    exact h_scaled_sum_bound
  · have h1 := h_j_related _ _ _ (h_log_height_bound_5 _ _ _ h_existence_6) h_obtain_component
    refine monotone_predicate_height_bounds_3 h1 place_ideal_bound ?_
    have : (0 : ℝ) ≤ N * e₀ := by positivity
    linarith
  · intro Q _ hQ log_p_le_bound matrix_bundle_2
    have h1 := h_diff_fourth_pow_bound _ _ (h_frame_cond Q hQ log_p_le_bound matrix_bundle_2)
    rw [Fintype.card_prod, Fintype.card_fin]
    exact h1
  · intro ζ hζ
    have h1 := g_succ_le_iterate _ (fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)) _ (bound_monotone_exponent ζ hζ)
    rw [Fintype.card_prod, Fintype.card_fin]
    have hact : (zmod_shift_add (Q := fun _ : σ × Fin N => 2 ^ ex) (q := fun _ : σ × Fin N => 2 ^ e₃)) =
        shift_by_integer_map (fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)) := by
      funext X d k
      simp [shift_by_integer_map, zmod_shift_add]
    rw [hact]
    exact h1

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence
