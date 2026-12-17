module

public import Proofs.automorphism_energy
public import Proofs.galois_valuation_combining
public import Proofs.approximation_distance_bound_3
public import Proofs.parameter_inequality_bound
public import Proofs.shift_error_bound
public import Proofs.entropy_sqrt_inequalities

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c : ℕ} {B : ℝ}
  (R : sieve_data_structure_spectral_character_approximation w sc c B)

theorem approximation_error_bound_sieve_independence_approximation {scale_params_3 : sieve_parameter_context} (hω : scale_params_3.ω = sc.ω) (hlo : scale_params_3.lo = sc.lo) (hY : scale_params_3.Y = sc.Y) {m q : ℕ}
    [NeZero q] (hm : scale_params_3.n ≤ m) (he : scale_params_3.e ≤ sc.e / sc.T ^ 2)
    (hd : (Fintype.card w.D : ℝ) ≤ scale_params_3.τ * sc.lo) {a : bounded_measurable_function L}
    (J : w.valuation_lifting scale_params_3 q a) (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a) (hq : is_admissible_packing w sc m q) {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) :
    dist (w.product_over_galois_family J X) (R.sieve_map_definition a q X) ≤ sc.e * sc.T ^ 2 := by
  classical
  have h_lo_le_one := approximation_distance_cardinality_bounds.one_le_lo ha
  obtain ⟨g, parameter_constraints_main, -, -⟩ := ha.2.2
  have c_lt_length : w.supported_by_K_only ^ 10 ≤ sc.T := parameter_constraints_main.2.2.2
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have hc1 : (1 : ℝ) ≤ w.supported_by_K_only := moller_column_decomposition.trans hdc
  have h_case : w.supported_by_K_only ≤ sc.T := (le_self_pow₀ hc1 (by norm_num)).trans c_lt_length
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have hep := sc.chain_edge_lengths_positive
  have h_ramification_tower := sc.linear_log_cubic_bound
  have he0 := scale_params_3.chain_edge_lengths_positive
  have valuation_subring_integral := scale_params_3.sc_T_lower_bound
  have sum_bound_delta_pow := scale_params_3.t_upper_bound
  have degree_bound_2 := scale_params_3.linear_log_cubic_bound
  have h_t_pos_2 : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := h_ramification_tower.trans (by rw [div_le_one h_t_pos_2]; linarith)
  have delta_index_eq : scale_params_3.e ≤ 1 := degree_bound_2.trans (by rw [div_le_one (by linarith)]; linarith)
  have zeta_nonneg : ∀ τ : L ≃ₐ[ℚ] L, ∃ ζ : w.approximation_structure_field_sieve_construction sc.ω τ q scale_params_3.n (a τ) scale_params_3.G scale_params_3.G scale_params_3.e scale_params_3.τ scale_params_3.e,
      ζ.Y = (J τ).Y := by
    intro τ
    rw [← hω]
    exact ⟨(J τ).toapproximation_structure_field_sieve_construction, rfl⟩
  choose ζ hζ using zeta_nonneg
  have existence_special_eigenvector : w.product_over_galois_family J X = span_of_finset_pairwise Finset.univ fun τ => (ζ τ).Y X := by
    simp only [additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.product_over_galois_family, hζ]
  rw [existence_special_eigenvector]
  obtain ⟨M, matrix_def_proof⟩ : ∃ M : ℝ, M = max (scale_params_3.G / scale_params_3.e) (sc.G / sc.e) := ⟨_, rfl⟩
  have h_continuous_bound : scale_params_3.G / scale_params_3.e ≤ M := matrix_def_proof ▸ le_max_left _ _
  have hM₁ : sc.G / sc.e ≤ M := matrix_def_proof ▸ le_max_right _ _
  have h_div_le_2 : scale_params_3.G ≤ scale_params_3.G / scale_params_3.e := le_div_self (by linarith) he0 delta_index_eq
  have const_fn_bound : sc.G ≤ sc.G / sc.e := le_div_self (by linarith) hep he1
  have m_lower_bound_2 : 100 ≤ M := by linarith
  have hΛ : M ^ 20 ≤ sc.ω.Λ := by
    rcases le_total (scale_params_3.G / scale_params_3.e) (sc.G / sc.e) with h | h
    · rw [matrix_def_proof, max_eq_right h]; exact sc.scale_bound
    · rw [matrix_def_proof, max_eq_left h, ← hω]; exact scale_params_3.scale_bound
  have h_e1_m3_bound : 1 ≤ scale_params_3.e * M ^ 3 := by
    have h1 : 1 ≤ M := by linarith
    have h2 : M ≤ M ^ 3 := le_self_pow₀ h1 (by norm_num)
    have h3 : scale_params_3.e * (scale_params_3.G / scale_params_3.e) = scale_params_3.G := by field_simp
    have h4 : scale_params_3.e * M ≤ scale_params_3.e * M ^ 3 := mul_le_mul_of_nonneg_left h2 he0.le
    have h5 : scale_params_3.e * (scale_params_3.G / scale_params_3.e) ≤ scale_params_3.e * M := mul_le_mul_of_nonneg_left h_continuous_bound he0.le
    linarith
  have h_orth_nilp : 1 ≤ sc.e * M := by
    have h5 : sc.e * (sc.G / sc.e) ≤ sc.e * M := mul_le_mul_of_nonneg_left hM₁ hep.le
    have h3 : sc.e * (sc.G / sc.e) = sc.G := by field_simp
    linarith
  have hcM : w.supported_by_K_only ≤ M := by linarith
  have h_nonneg_ratio_6 : scale_params_3.G ≤ M := by linarith
  have h_comap_aeval : sc.G ≤ M := by linarith
  obtain ⟨h_lambda1, def_x⟩ := parameter_inequality_bound_2.parameter_inequality_bound (C_valuation_submodule_constructions_2 := scale_params_3.G) (q_expansion_image_ball := scale_params_3.G) (e₁ := scale_params_3.e) (e := sc.e) (G := sc.G)
    moller_column_decomposition hdc hcM (by linarith) h_nonneg_ratio_6 (by linarith) h_nonneg_ratio_6 he0 delta_index_eq h_e1_m3_bound hep he1 h_orth_nilp (by linarith) h_comap_aeval m_lower_bound_2 hΛ
    rfl rfl rfl
  have h_moller : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans h_case
  have hde : (Fintype.card w.D : ℝ) * scale_params_3.e ≤ sc.e / sc.T := by
    calc (Fintype.card w.D : ℝ) * scale_params_3.e ≤ sc.T * (sc.e / sc.T ^ 2) := mul_le_mul h_moller he he0.le h_t_pos_2.le
      _ = sc.e / sc.T := by field_simp
  have h_div_le : sc.e / sc.T ≤ sc.e / 100 := div_le_div_of_nonneg_left hep.le (by norm_num) hT
  have hε : (Fintype.card w.D : ℝ) * scale_params_3.e ≤ 1 / 20 := by linarith
  have hτ : (Fintype.card w.D : ℝ) / sc.lo ≤ scale_params_3.τ := by
    rw [div_le_iff₀ (by linarith)]; exact hd
  have construction_bound := approximation_distance_cardinality_bounds.approximation_distance_bound_approximation_distance_cardinality_bounds R hc ha hq hm hX (fun τ => (ζ τ).Y X)
    (fun τ => ((ζ τ).apply_satisfies X hX).step_mean) (fun τ => (ζ τ).approx X hX) (fun τ => (ζ τ).names X hX)
    (fun τ => (J τ).iterative_join) (by linarith) (by linarith) he0 delta_index_eq he0.le he0.le hε hτ rfl rfl rfl h_lambda1 def_x
  have iterated_tower_bounds_2 : (14 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have h_sc_bound_3 := mul_le_mul_of_nonneg_left iterated_tower_bounds_2 hep.le
  linarith

theorem averaged_approximation_error_bound {m q n : ℕ} [NeZero q] {a : bounded_measurable_function L} (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a) (hq : is_admissible_packing w sc m q)
    (hn : n ≤ m) {C_valuation_submodule_constructions_2 q_expansion_image_ball e₁ τ₁ ε₁ : ℝ} (J : ∀ τ : L ≃ₐ[ℚ] L, w.approximation_structure_field_sieve_construction sc.ω τ q n (a τ) C_valuation_submodule_constructions_2 q_expansion_image_ball e₁ τ₁ ε₁)
    (hst : ∀ τ, decreasing_truncated_sequence_prop n (a τ)) (he₁ : e₁ ≤ 1)
    (hR : C_valuation_submodule_constructions_2 ≤ sc.G) (h_extra_bound_3 : q_expansion_image_ball ≤ sc.G) (hε : ε₁ ≤ 1 / (20 * Fintype.card w.D)) {X : product_finite_type → vec_mod_q w.D q}
    (hX : uniform_random_variable X)
    (apply_extension : ∀ P ∈ sc.ω.S, ∀ τ : L ≃ₐ[ℚ] L, ∃ E : product_finite_type → ZMod ((P : ℕ) ^ n), w.good_reduction_condition_field_sieve_construction P n τ₁ E (w.twisted_module_map τ X)) :
    dist (span_of_finset_pairwise Finset.univ fun τ => (J τ).Y X) (R.sieve_map_definition a q X) ≤
      Fintype.card w.D * (1000 * e₁ + 1000 * entropy_growth_bound (2 * τ₁) sc.T) + sc.e * sc.T ^ 2 := by
  classical
  have h_lo_le_one := approximation_distance_cardinality_bounds.one_le_lo ha
  have h_mid := approximation_distance_cardinality_bounds.card_D_div_lo_le_tau hc ha
  obtain ⟨g, parameter_constraints_main, -, h_main_implication_2⟩ := ha.2.2
  have c_lt_length : w.supported_by_K_only ^ 10 ≤ sc.T := parameter_constraints_main.2.2.2
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have moller_character_formula : (0 : ℝ) ≤ Fintype.card w.D := by linarith
  have h_det_ne_zero_4 : (Fintype.card w.D : ℝ) ≠ 0 := by linarith
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have hc1 : (1 : ℝ) ≤ w.supported_by_K_only := moller_column_decomposition.trans hdc
  have h_case : w.supported_by_K_only ≤ sc.T := (le_self_pow₀ hc1 (by norm_num)).trans c_lt_length
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have hep := sc.chain_edge_lengths_positive
  have h_ramification_tower := sc.linear_log_cubic_bound
  have h_t_pos_2 : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := h_ramification_tower.trans (by rw [div_le_one h_t_pos_2]; linarith)
  have h_moller : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans h_case
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num : ∑ P ∈ sc.ω.S, sc.ω.w P ≠ 0)
  have g_nonzero_tau : 0 ≤ τ₁ := by
    obtain ⟨E, hE⟩ := apply_extension P₀ hP₀ 1
    exact le_trans (by exact MeasureTheory.measureReal_nonneg) hE.2
  have he0 : 0 ≤ e₁ := by
    by_contra h
    push_neg at h
    obtain ⟨y, -, hy⟩ := (J 1).approx X hX
    linarith [dist_nonneg (x := y) (y := (J 1).Y X)]
  have implies_chain_step : sc.T ≤ sc.T ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h_pos_ratio : 0 < sc.e / sc.T ^ 3 := by positivity
  have h_e_over_t_cubed_le : sc.e / sc.T ^ 3 ≤ sc.e / sc.T := div_le_div_of_nonneg_left hep.le h_t_pos_2 implies_chain_step
  have e_over_t_bound : sc.e / sc.T ≤ 1 / 100 := by
    rw [div_le_iff₀ h_t_pos_2]; linarith only [he1, hT]
  obtain ⟨eA, h_ea_def⟩ : ∃ eA : ℝ, eA = max e₁ (sc.e / sc.T ^ 3) := ⟨_, rfl⟩
  have h_ea_le_eq : 0 < eA := h_ea_def ▸ lt_max_of_lt_right h_pos_ratio
  have h_ea_le_one : eA ≤ 1 := h_ea_def ▸ max_le he₁ (by linarith)
  have e_one_le_a : e₁ ≤ eA := h_ea_def ▸ le_max_left _ _
  have h_e_bound_3 : sc.e / sc.T ^ 3 ≤ eA := h_ea_def ▸ le_max_right _ _
  have ea_le_bound : eA ≤ e₁ + sc.e / sc.T ^ 3 := h_ea_def ▸ max_le (by linarith) (by linarith)
  have h_dist_bound_28 : (Fintype.card w.D : ℝ) * max ε₁ 0 ≤ 1 / 20 := by
    rcases le_total ε₁ 0 with h | h
    · rw [max_eq_right h]; norm_num
    · rw [max_eq_left h]
      have h2 := mul_le_mul_of_nonneg_left hε moller_character_formula
      have h3 : (Fintype.card w.D : ℝ) * (1 / (20 * Fintype.card w.D)) = 1 / 20 := by
        field_simp
      linarith
  have hu0 : 0 ≤ sc.e / sc.T := by positivity
  have eta_in_interval : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ hu0 e_over_t_bound 4
  have hu2 : (sc.e / sc.T) ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hu0 e_over_t_bound 2
  have third_component_4 : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * (sc.e / sc.T) ^ 4 → entropy_growth_bound x sc.T ≤ 3 * (sc.e / sc.T) := by
    intro x hx0 hx
    refine additive_combinatorics_sieve.entropy_linear_bound_under_constraints hx0 hu0 (by linarith) hx
      (additive_combinatorics_sieve.product_sqrt_inequality hx0 h_t_pos_2.le ?_)
    have key : (sc.e / sc.T) ^ 4 * sc.T ^ 2 = (sc.e / sc.T) ^ 2 * sc.e ^ 2 := by
      field_simp
    have e2_intertwining : sc.e ^ 2 ≤ 1 := pow_le_one₀ hep.le he1
    have h1 := mul_le_mul_of_nonneg_right hx (sq_nonneg sc.T)
    calc x * sc.T ^ 2 ≤ 2 * (sc.e / sc.T) ^ 4 * sc.T ^ 2 := h1
      _ = 2 * ((sc.e / sc.T) ^ 2 * sc.e ^ 2) := by rw [mul_assoc, key]
      _ ≤ 2 * ((1 / 100) ^ 2 * 1) := by gcongr
      _ ≤ 1 := by norm_num
  have h_lo_nonneg_2 : 0 < sc.lo := by linarith
  obtain ⟨τ', denominator_bound_bound_expression_positivity, hτ', h_tau_bound_2, heN, hnm⟩ : ∃ τ' denominator_bound_bound_expression_positivity : ℝ, (Fintype.card w.D : ℝ) / sc.lo ≤ τ' ∧ 0 ≤ denominator_bound_bound_expression_positivity ∧
      denominator_bound_bound_expression_positivity ≤ eA + 12 * (sc.e / sc.T) ∧
      ∀ τ, w.permutation_encoding_structure sc.ω n (a τ) τ X ((J τ).Y X) denominator_bound_bound_expression_positivity τ' (max ε₁ 0) := by
    rcases le_or_gt ((Fintype.card w.D : ℝ) / sc.lo) τ₁ with hA | hB
    · have hnA : ∀ τ, w.permutation_encoding_structure sc.ω n (a τ) τ X ((J τ).Y X) eA τ₁ (max ε₁ 0) := fun τ =>
        additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.permutation_encoding_structure.mono w ((J τ).names X hX) e_one_le_a le_rfl (le_max_left _ _)
      exact ⟨τ₁, eA, hA, h_ea_le_eq.le, by linarith, hnA⟩
    · have h_is_unit_3 : 0 ≤ (Fintype.card w.D : ℝ) / sc.lo := by positivity
      have h_loc_component := sc.tau_le_bound_2
      have hx0 : 0 ≤ τ₁ + (Fintype.card w.D : ℝ) / sc.lo :=    by linarith
      have hx : τ₁ + (Fintype.card w.D : ℝ) / sc.lo ≤ 2 * (sc.e / sc.T) ^ 4 := by linarith
      have hf := third_component_4 _ hx0 hx
      have rational_in_zmultiples_implies_zero : 0 ≤ entropy_growth_bound (τ₁ + (Fintype.card w.D : ℝ) / sc.lo) sc.T := by unfold entropy_growth_bound; positivity
      have hs : τ₁ + (Fintype.card w.D : ℝ) / sc.lo ≤ 1 / 2    := by linarith
      have nilpotent_approx_bound : ∀ P ∈ sc.ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := by
        intro P hP
        have h_diag : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
        have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.one_lt.le
        have hl := Real.log_le_log (by linarith) h_diag
        have h_last_bound_3 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
        have hnn : (n : ℝ) ≤ sc.n := by exact_mod_cast hn.trans ha.2.1
        have hnl := sc.log_bound_34
        linarith only [mul_le_mul_of_nonneg_right hnn h_last_bound_3,
          mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) sc.n), hnl]
      refine ⟨(Fintype.card w.D : ℝ) / sc.lo,
        eA + 4 * entropy_growth_bound (τ₁ + (Fintype.card w.D : ℝ) / sc.lo) sc.T, le_rfl, by positivity,
        by linarith only [hf],
        fun τ => ?_⟩
      have hW := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.permutation_encoding_structure.shift_error_bound w (hst τ) (h_main_implication_2 τ).2.2 ((J τ).names X hX) (fun P hP => apply_extension P hP τ) nilpotent_approx_bound hs
      exact additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.permutation_encoding_structure.mono w hW (by linarith) le_rfl (le_max_left _ _)
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := by linarith
  obtain ⟨M, matrix_def_proof⟩ : ∃ M : ℝ, M = sc.G / sc.e := ⟨_, rfl⟩
  have const_fn_bound : sc.G ≤ M := matrix_def_proof ▸ le_div_self (by linarith) hep he1
  have m_lower_bound_2 : 100 ≤ M := by linarith
  have hΛ : M ^ 20 ≤ sc.ω.Λ := matrix_def_proof ▸ sc.scale_bound
  have h_orth_nilp : 1 ≤ sc.e * M := by
    have h3 : sc.e * (sc.G / sc.e) = sc.G := by field_simp
    rw [matrix_def_proof, h3]; exact wronskian_valuation_bounds_2
  have one_le_ea_m3 : 1 ≤ eA * M ^ 3 := by
    have h_le_submodule : sc.T / sc.e ≤ M := matrix_def_proof ▸ div_le_div_of_nonneg_right h_ideal_gen_prop hep.le
    have h1 : (sc.T / sc.e) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by positivity) h_le_submodule 3
    have h2 : sc.e / sc.T ^ 3 * (sc.T / sc.e) ^ 3 = 1 / sc.e ^ 2 := by
      field_simp
    have h3 : 1 ≤ 1 / sc.e ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have := pow_le_one₀ (n := 2) hep.le he1
      linarith only [this]
    calc (1 : ℝ) ≤ sc.e / sc.T ^ 3 * (sc.T / sc.e) ^ 3 := by rw [h2]; exact h3
      _ ≤ sc.e / sc.T ^ 3 * M ^ 3 := mul_le_mul_of_nonneg_left h1 h_pos_ratio.le
      _ ≤ eA * M ^ 3 := mul_le_mul_of_nonneg_right h_e_bound_3 (by positivity)
  have hcM : w.supported_by_K_only ≤ M := by linarith
  obtain ⟨h_lambda1, def_x⟩ := parameter_inequality_bound_2.parameter_inequality_bound (C_valuation_submodule_constructions_2 := sc.G) (q_expansion_image_ball := sc.G) (e₁ := eA) (e := sc.e) (G := sc.G)
    moller_column_decomposition hdc hcM wronskian_valuation_bounds_2 const_fn_bound (by linarith) const_fn_bound h_ea_le_eq h_ea_le_one one_le_ea_m3 hep he1 h_orth_nilp (by linarith) const_fn_bound m_lower_bound_2 hΛ
    rfl rfl rfl
  have construction_bound := approximation_distance_cardinality_bounds.approximation_distance_bound_approximation_distance_cardinality_bounds R hc ha hq hn hX (fun τ => (J τ).Y X)
    (fun τ => ((J τ).apply_satisfies X hX).step_mean) (fun τ => additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w ((J τ).approx X hX) hR h_extra_bound_3 e_one_le_a) hnm
    hst wronskian_valuation_bounds_2 (by linarith) h_ea_le_eq h_ea_le_one h_tau_bound_2 (le_max_right _ _) h_dist_bound_28 hτ' rfl rfl rfl h_lambda1 def_x
  have h1 : (Fintype.card w.D : ℝ) * eA ≤ (Fintype.card w.D : ℝ) * e₁ +
      (Fintype.card w.D : ℝ) * (sc.e / sc.T ^ 3) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left ea_le_bound moller_character_formula
  have h2 : (Fintype.card w.D : ℝ) * denominator_bound_bound_expression_positivity ≤ (Fintype.card w.D : ℝ) * eA +
      12 * ((Fintype.card w.D : ℝ) * (sc.e / sc.T)) := by
    have := mul_le_mul_of_nonneg_left heN moller_character_formula
    linarith
  have card_ratio_bound : (Fintype.card w.D : ℝ) * (sc.e / sc.T) ≤ sc.e := by
    calc (Fintype.card w.D : ℝ) * (sc.e / sc.T) ≤ sc.T * (sc.e / sc.T) :=
          mul_le_mul_of_nonneg_right h_moller hu0
      _ = sc.e := by field_simp
  have h_card_ratio_bound : (Fintype.card w.D : ℝ) * (sc.e / sc.T ^ 3) ≤ sc.e :=
    (mul_le_mul_of_nonneg_left h_e_over_t_cubed_le moller_character_formula).trans card_ratio_bound
  have bilinear_form_neg_left : 0 ≤ (Fintype.card w.D : ℝ) * (1000 * entropy_growth_bound (2 * τ₁) sc.T) := by
    unfold entropy_growth_bound; positivity
  have h_rat_btwn : 0 ≤ (Fintype.card w.D : ℝ) * e₁ := mul_nonneg moller_character_formula he0
  have iterated_tower_bounds_2 : (100 : ℝ) ≤ sc.T ^ 2 := by nlinarith only [hT]
  have h_sc_bound_3 := mul_le_mul_of_nonneg_left iterated_tower_bounds_2 hep.le
  have exp_nilpotent_intertiner : (Fintype.card w.D : ℝ) * (1000 * e₁ + 1000 * entropy_growth_bound (2 * τ₁) sc.T) =
      1000 * ((Fintype.card w.D : ℝ) * e₁) + (Fintype.card w.D : ℝ) * (1000 * entropy_growth_bound (2 * τ₁) sc.T) := by
    ring
  rw [exp_nilpotent_intertiner]
  linarith

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation
