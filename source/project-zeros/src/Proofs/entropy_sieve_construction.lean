module
public import Proofs.boundary_bump_iteration
public import Proofs.predicate_height_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.subexponential_matrix
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

variable {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {f : Λ → ℤ → ℕ}
  {θ : ℝ≥0} {Hn J h_lo_eq_a h_embedding_eq_2 lo U h_decomp_data_3 decomp_proximity h_weight_bound_13 h_decomp_proximity bool_prod_fin_succ2 bounded_kernel_set modular_forms_units_bounds h_decomp_weight h_b_bound h_delta_eq_2 h_decomp_data h_decomp_data_2 h_weight_bound_10 h_weight_bound_11 h_decomp_5 term_smetkq h_extra_7 h_weight_bound_9 : ℝ}

theorem foldl_step_le (L : List ℕ) (e : ℕ → ℕ) (s : ℕ) : e s ≤ L.foldl increment_at e s := by
  induction L generalizing e with
  | nil => exact le_rfl
  | cons S L ih =>
    refine le_trans ?_ (ih (increment_at e S))
    simp only [increment_at, Function.update_apply]
    split_ifs with hs
    · subst hs; omega
    · exact le_rfl

omit [DecidableEq Λ] in
theorem nonneg_boundary_bump_iteration (hη : 0 ≤ η) (s : ℕ) : 0 ≤ weighted_entropy_sum_gap_condition_sieve_construction η m f s := by
  unfold weighted_entropy_sum_gap_condition_sieve_construction grid_function_type.wt
  refine Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
  refine mul_nonneg (by positivity) (sub_nonneg.2 (Real.exp_le_exp.2 ?_))
  nlinarith

omit [DecidableEq Λ] in
theorem monotone_boundary_bump_iteration (hη : 0 ≤ η) {s s' : ℕ} (hs : s ≤ s') : weighted_entropy_sum_gap_condition_sieve_construction η m f s ≤ weighted_entropy_sum_gap_condition_sieve_construction η m f s' := by
  unfold weighted_entropy_sum_gap_condition_sieve_construction grid_function_type.wt
  refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith)))
  unfold grid_function_type.exists_J_prime_halved
  dsimp only
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact (h2 (by omega)).elim
  · simp
  · exact le_rfl

theorem state_relaxation {e₀ e e' : ℕ → ℕ} {A₀ A A' : ℝ≥0} {D₀ R₀ orthogonal_pair_l ε₀ D R o ε D' R' o' ε' Uc U U' : ℝ}
    {g g' : ℝ → ℝ} (st : combined_hypothesis_type_with_grid w sc h η m f e₀ A₀ D₀ R₀ orthogonal_pair_l ε₀)
    (H : ∃ st' : combined_hypothesis_type_with_grid w sc h η m f e A D R o ε, ∀ δ : ℝ,
      zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (scale_predicate A₀ (wrapped_shifted_frequency_grid m f))) st.y lo Uc δ →
        zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (scale_predicate A (wrapped_shifted_frequency_grid m f))) st'.y lo U (g δ))
    (he : e = e') (hA : A = A') (hD : D ≤ D') (hR : R = R') (ho : o = o') (hε : ε = ε') (hU : U' ≤ U)
    (hg : ∀ δ, g δ = g' δ) :
    ∃ st' : combined_hypothesis_type_with_grid w sc h η m f e' A' D' R' o' ε', ∀ δ : ℝ,
      zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (scale_predicate A₀ (wrapped_shifted_frequency_grid m f))) st.y lo Uc δ →
        zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (scale_predicate A' (wrapped_shifted_frequency_grid m f))) st'.y lo U' (g' δ) := by
  subst he hA hR ho hε
  obtain ⟨st', hst'⟩ := H
  refine ⟨{ st' with rat := predicate_monotone_upper_predicate_height_bounds st'.rat le_rfl hD le_rfl }, fun δ hδ => ?_⟩
  rw [← hg δ]
  intro Q _ hQ nonvanishing_log_representation J
  exact hst' δ hδ Q hQ (fun α => ⟨(nonvanishing_log_representation α).1, (nonvanishing_log_representation α).2.trans hU⟩) J

theorem list_composition_main (h_special_eigenvector_2 : inductive_step_with_growth w sc h η m f θ Hn J h_lo_eq_a h_embedding_eq_2 lo U h_decomp_data_3 decomp_proximity h_weight_bound_13 h_decomp_proximity bool_prod_fin_succ2 bounded_kernel_set modular_forms_units_bounds h_decomp_weight h_b_bound h_delta_eq_2 h_extra_7)
    (h_inductive_step : inductive_step_initial_update w sc h η m f h_lo_eq_a h_embedding_eq_2 lo U h_decomp_data_3 decomp_proximity h_weight_bound_13 h_decomp_data h_decomp_data_2 h_weight_bound_10 h_weight_bound_11 h_decomp_5 term_smetkq h_weight_bound_9)
    (hh : 0 ≤ h) (hη : 0 < η) {G : ℕ} (hG : 2 * Hn * J ≤ (2 : ℝ) ^ G) {e : ℕ → ℕ} (he0 : 1 ≤ e 0) {L : List ℕ} (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m)
    (hV : gap_condition_list G e L)
    (sieve_card_bound : ∀ α ≤ m, h_lo_eq_a + 1 ≤ e α ∧ ((L.foldl increment_at e α : ℕ) : ℝ) + 2 ≤ h_embedding_eq_2) {A : ℝ≥0}
    (hA : 1 / 2 + 2 * L.sum * (θ : ℝ) ≤ A) (hA1 : A ≤ 1) {D R o ε Uc : ℝ} (hD0 : 0 ≤ D)
    (hD : D + h * Real.log 2 * (∑ s ∈ Finset.range (m + 1), weighted_entropy_sum_gap_condition_sieve_construction η m f s * ((L.foldl increment_at e s : ℕ) - e s : ℝ) +
        weighted_entropy_sum_gap_condition_sieve_construction η m f m) + L.sum * bool_prod_fin_succ2 + L.length * h_decomp_data ≤ h_decomp_data_3)
    (hR : R + L.sum * bounded_kernel_set + L.length * h_decomp_data_2 ≤ decomp_proximity) (h_o_nonneg : 0 ≤ o) (ho : o + L.sum * modular_forms_units_bounds + L.length * h_weight_bound_10 ≤ h_weight_bound_13)
    (hε0 : 0 ≤ ε) (hε : ε + L.sum * h_decomp_weight + L.length * h_weight_bound_11 ≤ h_decomp_proximity) (h_compact_covering : 0 ≤ bool_prod_fin_succ2) (nonneg_6 : 0 ≤ h_decomp_data)
    (remainder_containment : 0 ≤ modular_forms_units_bounds) (inverse_power_result : 0 ≤ h_weight_bound_10) (h_algebra_map : 0 ≤ h_decomp_weight) (h_nonneg_bound_2 : 0 ≤ h_weight_bound_11) (hKr : 0 ≤ bounded_kernel_set) (nonneg_bound : 0 ≤ h_decomp_data_2)
    (hUc : Uc ≤ U) (hU : h_embedding_eq_2 * Real.log 2 + h_extra_7 + h_weight_bound_9 + (L.sum * h_b_bound + L.length * h_decomp_5) ≤ Uc) (hKu : 0 ≤ h_b_bound)
    (h_nonneg_25 : 0 ≤ h_decomp_5) (h_nonneg_39 : 0 ≤ h_extra_7) (nonneg_3 : 0 ≤ h_weight_bound_9) (st : combined_hypothesis_type_with_grid w sc h η m f e A D R o ε) :
    ∃ st' : combined_hypothesis_type_with_grid w sc h η m f (L.foldl increment_at e) (A - 2 * L.sum * θ)
        (D + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), weighted_entropy_sum_gap_condition_sieve_construction η m f s * ((L.foldl increment_at e s : ℕ) - e s : ℝ) +
          L.sum * bool_prod_fin_succ2 + L.length * h_decomp_data)
        (R + L.sum * bounded_kernel_set + L.length * h_decomp_data_2) (o + L.sum * modular_forms_units_bounds + L.length * h_weight_bound_10) (ε + L.sum * h_decomp_weight + L.length * h_weight_bound_11),
      ∀ δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (scale_predicate A (wrapped_shifted_frequency_grid m f))) st.y lo Uc δ →
        zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (scale_predicate (A - 2 * L.sum * θ) (wrapped_shifted_frequency_grid m f))) st'.y lo
          (Uc - (L.sum * h_b_bound + L.length * h_decomp_5)) (δ + L.sum * h_delta_eq_2 + L.length * term_smetkq) := by
  have nonvanishing_log_representation : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hW : ∀ s, 0 ≤ h * weighted_entropy_sum_gap_condition_sieve_construction η m f s := fun s => mul_nonneg hh (nonneg_boundary_bump_iteration hη.le s)
  induction L generalizing e A D R o ε Uc with
  | nil =>
    refine state_relaxation (g := fun δ => δ) st ⟨st, fun δ hδ => hδ⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · intro δ; simp
  | cons S L ih =>
    have hS := hL S List.mem_cons_self
    have h_exp_growth : ∀ S' ∈ L, 1 ≤ S' ∧ S' ≤ m := fun S' hS' => hL S' (List.mem_cons_of_mem S hS')
    obtain ⟨hg, hV'⟩ := hV
    have hsum : (((S :: L).sum : ℕ) : ℝ) = S + L.sum := by simp
    have hlen : (((S :: L).length : ℕ) : ℝ) = L.length + 1 := by simp
    have hc : ∑ s ∈ Finset.range (m + 1), weighted_entropy_sum_gap_condition_sieve_construction η m f s * ((increment_at e S s : ℕ) - e s : ℝ) = weighted_entropy_sum_gap_condition_sieve_construction η m f S := by
      rw [Finset.sum_eq_single S]
      · simp [increment_at]
      · intro b _ hb
        simp [increment_at, Function.update_of_ne hb]
      · intro hmem
        exact absurd (Finset.mem_range.2 (by omega)) hmem
    have hsplit : ∑ s ∈ Finset.range (m + 1), weighted_entropy_sum_gap_condition_sieve_construction η m f s * (((S :: L).foldl increment_at e s : ℕ) - e s : ℝ) =
        weighted_entropy_sum_gap_condition_sieve_construction η m f S + ∑ s ∈ Finset.range (m + 1),
          weighted_entropy_sum_gap_condition_sieve_construction η m f s * ((L.foldl increment_at (increment_at e S) s : ℕ) - increment_at e S s : ℝ) := by
      rw [List.foldl_cons, ← hc, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    have hT : 0 ≤ ∑ s ∈ Finset.range (m + 1),
        weighted_entropy_sum_gap_condition_sieve_construction η m f s * ((L.foldl increment_at (increment_at e S) s : ℕ) - increment_at e S s : ℝ) := by
      refine Finset.sum_nonneg fun s _ => mul_nonneg (nonneg_boundary_bump_iteration hη.le s) (sub_nonneg.2 ?_)
      exact_mod_cast foldl_step_le L (increment_at e S) s
    have iterated_tower_bounds_2 := mul_nonneg (mul_nonneg hh nonvanishing_log_representation) hT
    have hmono : h * weighted_entropy_sum_gap_condition_sieve_construction η m f S * Real.log 2 ≤ h * weighted_entropy_sum_gap_condition_sieve_construction η m f m * Real.log 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (monotone_boundary_bump_iteration hη.le hS.2) hh) nonvanishing_log_representation
    have height_product_bound := mul_nonneg (mul_nonneg hh nonvanishing_log_representation) (add_nonneg hT (nonneg_boundary_bump_iteration (m := m) (f := f) hη.le m))
    rw [hsplit] at hD
    rw [hsum, hlen] at hD hR ho hε hU
    rw [hsum] at hA
    have h_decomposition : (0 : ℝ) ≤ L.sum := by positivity
    have h_lower_endpoint_bound : (0 : ℝ) ≤ L.length := by positivity
    have hS0 : (0 : ℝ) ≤ S := by positivity
    have hθ : (0 : ℝ) ≤ θ := θ.2
    have h1 := mul_nonneg h_decomposition h_compact_covering
    have h2 := mul_nonneg h_lower_endpoint_bound nonneg_6
    have h3 := mul_nonneg h_decomposition hKr
    have h4 := mul_nonneg h_lower_endpoint_bound nonneg_bound
    have h5 := mul_nonneg h_decomposition remainder_containment
    have reduction_coordinate_height_dichotomy := mul_nonneg h_lower_endpoint_bound inverse_power_result
    have h7 := mul_nonneg h_decomposition h_algebra_map
    have z_sub_x_ne_zero := mul_nonneg h_lower_endpoint_bound h_nonneg_bound_2
    have h_sub_ne_zero := mul_nonneg hS0 h_compact_covering
    have eval_sum_result := mul_nonneg hS0 remainder_containment
    have apply_bound_lemma := mul_nonneg h_decomposition hKu
    have one_le_pow_eighteen := mul_nonneg h_lower_endpoint_bound h_nonneg_25
    have h13 := mul_nonneg (mul_nonneg h_decomposition hθ) zero_le_two
    have one_minus_s_sq := mul_nonneg hS0 hKr
    have h_pow_le_6 := mul_nonneg hS0 h_algebra_map
    have pow_k_eq_16 := mul_nonneg hS0 hKu
    have h_tau := hW S
    have h_mul_nonneg_4 := mul_nonneg h_tau nonvanishing_log_representation
    have analytic_bound := mul_nonneg (mul_nonneg A.coe_nonneg h_tau) nonvanishing_log_representation
    have h_single_le_sum : (A : ℝ) * (h * weighted_entropy_sum_gap_condition_sieve_construction η m f S * Real.log 2) ≤ 1 * (h * weighted_entropy_sum_gap_condition_sieve_construction η m f S * Real.log 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hA1) h_mul_nonneg_4
    have sieve_nonzero_cond : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1) := by
      intro s hs
      calc Hn * J * (2 : ℝ) ^ (e s + 1) = 2 * Hn * J * 2 ^ e s := by rw [pow_succ]; ring
        _ ≤ 2 ^ G * 2 ^ e s := mul_le_mul_of_nonneg_right hG (by positivity)
        _ = 2 ^ (G + e s) := by rw [pow_add]
        _ ≤ 2 ^ e (s + 1) := pow_le_pow_right₀ (by norm_num) (by have := hg s hs; omega)
    have bound_e_alpha : ∀ α ≤ m, h_lo_eq_a + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ h_embedding_eq_2 := by
      intro α hα
      refine ⟨(sieve_card_bound α hα).1, le_trans ?_ (sieve_card_bound α hα).2⟩
      have : e α ≤ (S :: L).foldl increment_at e α := foldl_step_le _ e α
      have : (e α : ℝ) ≤ ((S :: L).foldl increment_at e α : ℕ) := by exact_mod_cast this
      linarith
    have hAC : 1 / 2 + 2 * S * (θ : ℝ) ≤ A := by linarith
    obtain ⟨intermediate_field_existence_inductive_bound_existence, iterate_stabilized⟩ := full_state_construction h_special_eigenvector_2 h_inductive_step hh hη.le he0 hS.1 hS.2 sieve_nonzero_cond bound_e_alpha hAC hA1 hD0 (by linarith)
      (by linarith) h_o_nonneg (by linarith) hε0 (by linarith) remainder_containment h_algebra_map h_compact_covering nonneg_6 hKr nonneg_bound inverse_power_result hUc (by linarith) hKu h_nonneg_25 h_nonneg_39 nonneg_3 st
    have hle : (2 * S * θ : ℝ≥0) ≤ A := by
      rw [← NNReal.coe_le_coe]; push_cast; linarith
    have lift_seq_eq_upper : (((A - 2 * S * θ : ℝ≥0)) : ℝ) = A - 2 * S * θ := by
      rw [NNReal.coe_sub hle]; push_cast; ring
    obtain ⟨d_j_b_maps_join_SS_to_join_SS, h_iterate_stabilized⟩ := ih (e := increment_at e S) (A := A - 2 * S * θ) (Uc := Uc - S * h_b_bound - h_decomp_5) (he0 := le_trans he0 (by exact_mod_cast foldl_step_le [S] e 0)) (hL := h_exp_growth) (hV := hV')
      (sieve_card_bound := fun α hα => ⟨le_trans (bound_e_alpha α hα).1 (by exact_mod_cast foldl_step_le [S] e α),
        (sieve_card_bound α hα).2⟩)
      (hA := by rw [lift_seq_eq_upper]; linarith) (hA1 := tsub_le_self.trans hA1) (hD0 := by linarith)
      (hD := by linarith) (hR := by linarith) (h_o_nonneg := by linarith) (ho := by linarith)
      (hε0 := by linarith) (hε := by linarith) (hUc := by linarith) (hU := by linarith) (st := intermediate_field_existence_inductive_bound_existence)
    refine state_relaxation (g := fun δ => δ + S * h_delta_eq_2 + term_smetkq + L.sum * h_delta_eq_2 + L.length * term_smetkq) st
      ⟨d_j_b_maps_join_SS_to_join_SS, fun δ hδ => h_iterate_stabilized (δ + S * h_delta_eq_2 + term_smetkq) (iterate_stabilized δ hδ)⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [tsub_tsub]
      congr 1
      push_cast [List.sum_cons]
      ring
    · rw [hsplit, hsum, hlen]; linarith
    · rw [hsum, hlen]; ring
    · rw [hsum, hlen]; ring
    · rw [hsum, hlen]; ring
    · rw [hsum, hlen]; linarith
    · intro δ; rw [hsum, hlen]; ring



end spectral_character_approximation.subexponential_matrix
