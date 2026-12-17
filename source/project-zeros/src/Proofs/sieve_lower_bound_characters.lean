module

public import Proofs.multidimensional_sieve_approximation
public import Proofs.energy_bound_induction
public import Proofs.box_character_product
public import Proofs.sieve_counting_bound_2
public import Proofs.lower_bound_on_i
public import Proofs.sieve_error_bound_4
public import Proofs.admissible_element_sieve
public import Proofs.approximate_lattice_construction
public import Proofs.log_card_box_bounds
public import Proofs.empty_module_14
public import Proofs.linear_form_height_bounds
public import Proofs.entropy_support_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.weighted_indicator_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

set_option maxHeartbeats 800000 in
theorem main_sieve_estimate_sieve_lower_bounds_and_characters (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (analytic_tangent_kernel_series : ℝ), 2 ≤ analytic_tangent_kernel_series → h_j_n_bound_condition e N 1 analytic_tangent_kernel_series → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k, (∀ u, D.g u = foldr_update (ν u)) → (∀ u, D.R u = R) →
      (∀ u, D.z u = matrix_step_filtration_foundations.trunc_id_of_bounded R (σ' • (box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z))) →
      k * σ' * sum_st_diagonal sc.n st - sum_st_difference_up_lo e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + k)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤
        inner_product_form (D.mk_step_function_data.support_pair ((s : ℚ), 1)) ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o))) := by
  obtain ⟨mixed_convex_flow, hM⟩ := sieve_counting_bound.main_counting_bound_sieve_counting_bound hS (c₁ + 10)
  obtain ⟨combined_param, hA⟩ := approximation_bounds_3.main_bound_approximation_bounds_4 hS (c₁ + 10)
  obtain ⟨tower_height_base, hB⟩ := approximation_bounds_3.main_bound_variant hS (c₁ + 10)
  obtain ⟨cN, hN⟩ := log_sum_and_norm_bounds.main_combined_bounds_log_sum_and_norm_bounds hS (c₁ + 10)
  refine ⟨mixed_convex_flow + combined_param + tower_height_base + cN + 10 * c₁ + 400, ?_⟩
  intro c hc w sc g parameter_constraints_main hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H h_set_eq_singleton lo hi hsupp hhi hlh analytic_tangent_kernel_series h_j_le_span sieve_nonzero_cond Θ h_m_le_theta hΘ
    J k ν h_neq_filter hk h_length_bound_2 diff_helper σ' hσ1 h_lo_bound_2 h_card_bound_25 hΛ R hR1 prop_preserved_equiv valuation_compat B' Z h_omega_bound_2 s h_exp_bound_35 h_sum_bound_5 D h_valuation_bound_6 coproduct_pair_prop hDz
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := by linarith
  have sigma_ge_one : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have k_le_t : (k : ℝ) ≤ sc.T := h_length_bound_2.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hUX : uniform_random_variable fun o => zmod_shift_add (B' o) (Z o) := uniform_random_variable.comp h_omega_bound_2 box_pair_to_product_map
  set J' := fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction with hJ'
  set y := (lift_zmod_to_box e J' s).Y (fun o => zmod_shift_add (B' o) (Z o)) with h_y_def_2
  set X : Fin k → w.A.M.F := fun u => (box_char_mul_prod e J' (ν u) N).Y (shifted_pair B' Z) with h_ratio_quantity_eq
  set o : ℝ := (sc.T ^ (c₁ + 10))⁻¹ with h_defn_eq
  have h_o_nonneg : 0 < o := inv_pos.2 (pow_pos (by linarith) _)
  have h_eq_image : o ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)
  have o_le_inv_t : o * sc.T ^ 10 ≤ (sc.T ^ c₁)⁻¹ := by
    have valuation_subring_integral : sc.T ≠ 0 := by positivity
    rw [h_defn_eq, pow_add]
    field_simp
    rfl
  have hw0 : 0 ≤ hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have h_analytic_2 : ∀ u, w.approximation_sequence (X u) (sc.G ^ 4) (sc.G ^ 20) o := fun u =>
    hB c (by omega) w sc g parameter_constraints_main hG e st m l L q₀ N Q H h_set_eq_singleton J (ν u) (diff_helper u) _ h_omega_bound_2
  have sieve_card_bound : ∀ u : Fin k, ((fun _ => σ') u : ℝ) * ((fun _ => sc.G ^ 4) u + (fun _ => o) u) + 4 ≤ R := by
    intro u
    have h1 : (σ' : ℝ) * (sc.G ^ 4 + o) ≤ σ' * (sc.G ^ 4 + 1) := by gcongr
    have h2 : sc.G ^ 4 * 99 ≤ sc.G ^ 5 := by
      have : sc.G ^ 5 = sc.G ^ 4 * sc.G := by ring
      rw [this]; gcongr; linarith
    have h3 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ wronskian_valuation_bounds_2
    show (σ' : ℝ) * (sc.G ^ 4 + o) + 4 ≤ R
    nlinarith
  obtain ⟨D', cardinality_delta_eq, h_aux_bound_5, hfin, h_bound_7, h_delta, last_component_7⟩ :=
    lattice_construction.approximate_lattice_construction w D R coproduct_pair_prop X (fun _ => σ') (fun _ => hσ1) (fun _ => sc.G ^ 4) (fun _ => sc.G ^ 20)
      (fun _ => o) h_analytic_2 sieve_card_bound hDz
  have hg' : ∀ u, D'.g u = foldr_update (ν u) := fun u => by rw [cardinality_delta_eq]; exact h_valuation_bound_6 u
  have dist_bound_2 : ∀ u, dist (D'.z u) (σ' • X u) ≤ σ' * o + 4 := fun u => h_delta u
  have h_delta_nonneg_3 : (0 : ℝ) ≤ σ' * o + 4 := by positivity
  have h_ae_nonsingular := hM c (by omega) w sc g parameter_constraints_main hG e st m l L q₀ N Q H h_set_eq_singleton lo hi hsupp hhi hlh J ν h_neq_filter h_length_bound_2 diff_helper
    σ' hσ1 h_lo_bound_2 h_card_bound_25 hΛ B' Z h_omega_bound_2 s h_exp_bound_35 h_sum_bound_5 D' (σ' * o + 4) h_delta_nonneg_3 dist_bound_2
  rw [← h_defn_eq] at h_ae_nonsingular
  have h_red := fun (u : ℤ) (hu : (|u| : ℝ) ≤ H) =>
    hN c (by omega) w sc g parameter_constraints_main hG e st m l L q₀ N Q H h_set_eq_singleton J u hu B' Z h_omega_bound_2
  have norm_sq_bound_8 : norm_from_origin y ^ 2 ≤ sum_st_diagonal sc.n st + o := by rw [h_defn_eq]; exact (h_red s h_exp_bound_35).1
  have h_norm_bound_40 : ∀ u, norm_from_origin (X u) ^ 2 ≤ 2 * sum_st_diagonal sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * o := fun u => by
    rw [h_defn_eq]; exact (h_red (ν u) (diff_helper u)).2.1
  have h_lo_le_one : (1 : ℝ) ≤ lo := sigma_ge_one.trans h_lo_bound_2
  obtain ⟨hsq, -, hPl, h_log_eq⟩ := security_energy_estimates.cardinality_and_log_bounds (by omega : 1 ≤ c) h_set_eq_singleton hsupp h_lo_le_one hhi
  have finrank_eq_card_x : (Fintype.card σ : ℝ) ≤ sc.T := h_set_eq_singleton.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have finsum_eq_sum_eval_bound : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => h_set_eq_singleton.log_q_bound_4 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
  have h_log_two_nonneg : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have p_j_eq_two_false : (Fintype.card σ : ℝ) = 0 ∨ (1 ≤ (Fintype.card σ : ℝ) ∧ 1 ≤ Θ ∧ (m : ℝ) ≤ sc.T / 69) := by
    rcases isEmpty_or_nonempty σ with h_sigma_6 | ⟨⟨α₀⟩⟩
    · left; simp
    · right
      have h1 := (h_log_eq α₀).trans (h_set_eq_singleton.log_q_bound_4 α₀)
      have h2 : (m : ℝ) * 0.69 ≤ (m : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left h_log_two_nonneg.le hm0
      refine ⟨by exact_mod_cast Fintype.card_pos_iff.2 ⟨α₀⟩, ?_, by linarith⟩
      have h3 := (h_log_eq α₀).trans (hΘ α₀)
      have h4 : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg hm0 (Real.log_nonneg one_le_two)
      linarith
  have h_indep_family_2 : sc.T ≤ sc.T ^ 2 / 100 := by nlinarith
  have iterated_tower_bounds_2 : 0 ≤ sc.T ^ 2 := sq_nonneg _
  have h_sum_bound_24 : sum_st_diagonal sc.n st + Fintype.card σ ≤ sc.T ^ 2 / 4 := by
    rcases p_j_eq_two_false with h0 | ⟨h1, -, hm⟩
    · rw [h0] at hsq ⊢; simp only [zero_mul] at hsq; linarith
    · have h2 : (Fintype.card σ : ℝ) * m ≤ sc.T * (sc.T / 69) :=
        mul_le_mul finrank_eq_card_x hm hm0 (by linarith)
      have h3 : sc.T * (sc.T / 69) = sc.T ^ 2 / 69 := by ring
      linarith
  have sqrt_le_upper_bound : ∀ a b : ℝ, 0 ≤ b → a ≤ b ^ 2 → √a ≤ b := fun a b hb h =>
    (Real.sqrt_le_sqrt h).trans (le_of_eq (Real.sqrt_sq hb))
  set field_bound_b_exponential := √(sum_st_diagonal sc.n st + Fintype.card σ) with h_kappa_prop
  set w_val_5 := √(2 * sum_st_diagonal sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) with sqrt_def
  set full_theorem_hypotheses_bundle := √(2 * sum_st_diagonal sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ + 2) with h_witness_59
  have h_norm_bound_63 : norm_from_origin y ≤ field_bound_b_exponential := by
    rcases isEmpty_or_nonempty σ with h_sigma_6 | nonunit_preservation
    · have hy0 : y = 0 := by
        show approximation_data_field_sieve_construction.max_of_equivariance_maps J' _ = 0
        simp [approximation_data_field_sieve_construction.max_of_equivariance_maps, span_of_finset_pairwise, Finset.univ_eq_empty]
      rw [hy0, norm_zero_normed_cone_structure_3]; exact Real.sqrt_nonneg _
    · have h1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact Real.le_sqrt_of_sq_le (by linarith)
  have h_field_bound_3 : field_bound_b_exponential ≤ sc.T := sqrt_le_upper_bound _ _ (by linarith) (by linarith)
  have bundle_le_sc_t : full_theorem_hypotheses_bundle ≤ sc.T := by
    apply sqrt_le_upper_bound _ _ (by linarith)
    have h1 : ∑ α, Real.log (Q α) ≤ sc.T * (sc.T / 100) :=
      finsum_eq_sum_eval_bound.trans (mul_le_mul_of_nonneg_right finrank_eq_card_x (by positivity))
    have h3 : sc.T * (sc.T / 100) = sc.T ^ 2 / 100 := by ring
    linarith
  have block_action_eq : w_val_5 ≤ full_theorem_hypotheses_bundle := Real.sqrt_le_sqrt (by linarith)
  have norm_x_le_bound : ∀ u, norm_from_origin (X u) ≤ full_theorem_hypotheses_bundle := fun u => Real.le_sqrt_of_sq_le (by
    have := h_norm_bound_40 u
    have : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    linarith)
  have field_bound_exp : field_bound_b_exponential ≤ 2 * Fintype.card σ * Θ := by
    rcases p_j_eq_two_false with h0 | ⟨h1, h_defect_lower_bound, -⟩
    · have hs0 : sum_st_diagonal sc.n st ≤ 0 := by rw [h0] at hsq; simpa using hsq
      rw [h0]; simp only [mul_zero, zero_mul]
      rw [h_kappa_prop, h0, add_zero]
      exact Real.sqrt_eq_zero'.2 hs0 |>.le
    · apply sqrt_le_upper_bound _ _ (by positivity)
      have h2 : (Fintype.card σ : ℝ) * m ≤ Fintype.card σ * Θ := mul_le_mul_of_nonneg_left h_m_le_theta (by linarith)
      have h3 : (1 : ℝ) ≤ 2 * Fintype.card σ * Θ := by
        have := one_le_mul_of_one_le_of_one_le h1 h_defect_lower_bound
        linarith
      have h4 : 2 * Fintype.card σ * Θ ≤ (2 * Fintype.card σ * Θ) ^ 2 := le_self_pow₀ h3 (by norm_num)
      have h5 : (Fintype.card σ : ℝ) ≤ Fintype.card σ * Θ := le_mul_of_one_le_right (by linarith) h_defect_lower_bound
      linarith
  set support_pair_value := D'.mk_step_function_data.support_pair ((s : ℚ), 1) with h_fl_result
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp [Prod.ext_iff]
  have hNF : norm_from_origin support_pair_value ≤ k * (σ' * full_theorem_hypotheses_bundle + σ' * o + 4) := by
    refine (linear_form_height_bounds.height_of_linear_combination_bound D' hp0).trans ?_
    calc ∑ v, norm_from_origin (D'.z v) ≤ ∑ _v : Fin k, (σ' * o + 4 + σ' * full_theorem_hypotheses_bundle) :=
          Finset.sum_le_sum fun v _ => linear_form_height_bounds.norm_triangle_inequality_scaled (dist_bound_2 v) (norm_x_le_bound v)
      _ = k * (σ' * full_theorem_hypotheses_bundle + σ' * o + 4) := by simp; ring
  have bounded_height_ext : norm_from_origin support_pair_value ≤ k * (σ' * sc.T + σ' + 4) := by
    refine hNF.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have h1 : (σ' : ℝ) * full_theorem_hypotheses_bundle ≤ σ' * sc.T := mul_le_mul_of_nonneg_left bundle_le_sc_t (by positivity)
    have h2 : (σ' : ℝ) * o ≤ σ' := by
      have := mul_le_mul_of_nonneg_left h_eq_image (by positivity : (0 : ℝ) ≤ σ'); simpa using this
    linarith
  have integrality_result : y.step_mean = 0 := (lift_zmod_to_box e J' s).mean _ hUX
  have hyA : w.approximation_sequence y (sc.G ^ 4) (sc.G ^ 20) o :=
    hA c (by omega) w sc g parameter_constraints_main hG e st m l L q₀ N Q H h_set_eq_singleton J s h_exp_bound_35 _ hUX
  have one_le_h := h_set_eq_singleton.H_at_least_one
  have h_log_bound_124 : Real.log (2 * H) ≤ 1 + sc.T := by
    have h2 : Real.log (2 * H) = Real.log 2 + Real.log H := Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h4 : Real.log H ≤ sc.T := h_set_eq_singleton.h_log_bound_128.trans (by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
        _ = sc.T := Real.rpow_one _)
    linarith
  have h_log_nonneg_4 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have log_bound_30 : ∀ x : ℝ, |x| ≤ H → Real.log (1 + |x|) ≤ sc.T ^ 2 := by
    intro x hx
    have h1 : Real.log (1 + |x|) ≤ Real.log (2 * H) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  have h_log_abs_norm_le : ∀ v, Real.log (1 + |(ν v : ℝ)|) ≤ sc.T ^ 2 := fun v => log_bound_30 _ (diff_helper v)
  set total_rank_sum : ℝ := (D'.total_rank_sum : ℝ) with total_rank_sum_def
  set S : ℝ := total_rank_sum + norm_from_origin support_pair_value + sc.G ^ 4 + 2 with h_s_def_2
  set K : ℝ := o ^ 2 / (8 * S + 4 * total_rank_sum + 1) with h_k_def_2
  have h_rank_sum_ne_zero : 0 ≤ total_rank_sum := Nat.cast_nonneg _
  have h_implication : 0 ≤ sc.G ^ 4 := by positivity
  have hS2 : 2 ≤ S := by have := norm_nonneg_normed_cone_structure_3 support_pair_value; linarith
  have hden : 0 < 8 * S + 4 * total_rank_sum + 1 := by linarith
  have hK : 0 < K := div_pos (by positivity) hden
  have o_squared_eq : o ^ 2 = 8 * (S * K) + 4 * (total_rank_sum * K) + K := by
    have : K * (8 * S + 4 * total_rank_sum + 1) = o ^ 2 := div_mul_cancel₀ _ hden.ne'
    rw [← this]; ring
  have hS : total_rank_sum + |support_pair_value.step_mean| + 2 * o ≤ S := by
    have := step_function_structure_entropy_decomposition_determinant.abs_value_bound_by_norm (submodule_index_one w.A) support_pair_value
    linarith
  have hS' : sc.G ^ 4 + 2 * o ≤ S := by linarith [norm_nonneg_normed_cone_structure_3 support_pair_value]
  have h_matrix_eq : total_rank_sum ≤ sc.T * sc.G ^ 7 := by
    have h1 : D'.total_rank_sum ≤ k * R := by
      unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum
      calc ∑ v, D'.R v ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => by rw [h_aux_bound_5]; exact (coproduct_pair_prop v).le
        _ = k * R := by simp
    have h2 : total_rank_sum ≤ (k : ℝ) * R := by rw [total_rank_sum_def]; exact_mod_cast h1
    exact h2.trans (mul_le_mul k_le_t valuation_compat (Nat.cast_nonneg _) (by linarith))
  have sum_degree_nonneg : 0 ≤ ∑ v, w.d.D (D'.z v) := Finset.sum_nonneg fun v _ => entropy_structure.nonneg_D_when_N_zero w.d (hfin v)
  have h_sum_eq_9 : ∑ v, w.d.D (D'.z v) ≤ k * (σ' * sc.G ^ 20) := by
    calc ∑ v, w.d.D (D'.z v) ≤ ∑ _v : Fin k, (σ' : ℝ) * sc.G ^ 20 := Finset.sum_le_sum fun v _ => h_bound_7 v
      _ = k * (σ' * sc.G ^ 20) := by simp
  have h_norm_nonzero : 0 < sc.ω.Λ := sc.ω.h_lambda_positive
  have h_approx_cond_14 : o + ((k : ℝ) + 1) ^ 2 * Real.log (2 * H) / sc.ω.Λ ≤
      (sc.T ^ (c₁ + 10))⁻¹ + (sc.T + 1) ^ 2 * (1 + sc.T) / sc.ω.Λ := by
    rw [← h_defn_eq]
    have h1 : ((k : ℝ) + 1) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : ((k : ℝ) + 1) ^ 2 * Real.log (2 * H) ≤ (sc.T + 1) ^ 2 * (1 + sc.T) :=
      mul_le_mul h1 h_log_bound_124 h_log_nonneg_4 (by positivity)
    have h3 := div_le_div_of_nonneg_right h2 h_norm_nonzero.le
    linarith
  have hε := sieve_error_bound.sieve_error_bound_sieve_error_bound_2 (o := o) (T := sc.T) (G := sc.G) (σ' := σ') (k := k) (total_rank_sum := total_rank_sum) (NF := norm_from_origin support_pair_value)
    (S := S) (K := K) (Λ := sc.ω.Λ) (h_sum_d_bound := ∑ v, w.d.D (D'.z v)) (energy_bound_upper := scalar_map_padic_val_property.energy_bound_upper w D' sc.T)
    (vanishing_condition_set := scalar_map_padic_val_property.energy_bound_lower w D' sc.T) c₁ c hT h_ideal_gen_prop sigma_ge_one (Nat.cast_nonneg _) k_le_t h_defn_eq h_rank_sum_ne_zero h_matrix_eq (norm_nonneg_normed_cone_structure_3 _) bounded_height_ext
    rfl rfl sum_degree_nonneg h_sum_eq_9 rfl rfl (by omega) hΛ h_approx_cond_14
  have h_frobenius := box_component_bounds.main_inequality_bound_box_component_bounds_3 w sc.ω D' ν hg' hfin h_log_abs_norm_le s h_sum_bound_5 (log_bound_30 _ h_exp_bound_35) integrality_result hyA h_o_nonneg hS hS' hK h_ae_nonsingular hε
  clear_value K S total_rank_sum
  rw [← total_rank_sum_def, ← h_fl_result] at h_frobenius
  have hr : √(4 * total_rank_sum * K) ≤ o := by
    apply sqrt_le_upper_bound _ _ h_o_nonneg.le
    have : 0 ≤ S * K := by positivity
    linarith [hK.le]
  have he₀ : 2 * (o + 4 * o) + √(8 * S * K) ≤ 11 * o := by
    have : √(8 * S * K) ≤ o := by
      apply sqrt_le_upper_bound _ _ h_o_nonneg.le
      have : 0 ≤ total_rank_sum * K := by positivity
      linarith [hK.le]
    linarith only [this]
  have hdist : dist (D.mk_step_function_data.support_pair ((s : ℚ), 1)) support_pair_value ≤ k * (3 * (σ' * o) + 10) := by
    have h := last_component_7 ((s : ℚ), 1) hp0
    beta_reduce at h
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h
  have hI : inner_product_form support_pair_value y - k * (3 * (σ' * o) + 10) * norm_from_origin y ≤ inner_product_form (D.mk_step_function_data.support_pair ((s : ℚ), 1)) y := by
    have h1 := cross_inner_product_approx y (D.mk_step_function_data.support_pair ((s : ℚ), 1)) support_pair_value
    rw [inner_symm_normed_cone_structure y, inner_symm_normed_cone_structure y] at h1
    have h2 := (abs_le.mp h1).1
    have h3 : norm_from_origin y * dist (D.mk_step_function_data.support_pair ((s : ℚ), 1)) support_pair_value ≤ norm_from_origin y * (k * (3 * (σ' * o) + 10)) :=
      mul_le_mul_of_nonneg_left hdist (norm_nonneg_normed_cone_structure_3 _)
    linarith only [h2, h3]
  exact main_lower_bound.main_lower_bound_on_I (k := k) (σ' := σ') (Y := norm_from_origin y) (field_bound_b_exponential := field_bound_b_exponential) (full_theorem_hypotheses_bundle := full_theorem_hypotheses_bundle) (NF := norm_from_origin support_pair_value) (o := o)
    (T := sc.T) (M := Fintype.card σ) (Θ := Θ) (c := c) (Pl := Fintype.card Pl)
    (hw := hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series)) (degree_bound_structure := sum_st_diagonal sc.n st) (Dg := sum_st_difference_up_lo e sc.n st) (w_val_5 := w_val_5)
    from_membership sigma_ge_one hT h_o_nonneg.le h_eq_image o_le_inv_t (norm_nonneg_normed_cone_structure_3 _) h_norm_bound_63 h_field_bound_3 (Real.sqrt_nonneg _) bundle_le_sc_t (Real.sqrt_nonneg _) block_action_eq
    (p_j_eq_two_false.imp id fun h => ⟨h.1, h.2.1⟩) field_bound_exp (Nat.cast_nonneg _) hPl (by exact_mod_cast (by omega : 60 ≤ c)) hw0
    (norm_nonneg_normed_cone_structure_3 _) hNF (Real.sqrt_nonneg _) hr (by positivity) he₀ h_frobenius hI

end spectral_character_approximation.global_zeta_properties.weighted_indicator_approximation
