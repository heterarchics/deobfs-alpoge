module

public import Proofs.box_approximation_construction
public import Proofs.sieve_hypothesis_bundle
public import Proofs.sieve_approximation_error_2
public import Proofs.torsion_free_injectivity
public import Proofs.approximation_map_existence_2
public import Proofs.fiber_independence_approximation
public import Proofs.moments_estimate_scale_tau
public import Proofs.indicator_box_weight
public import Proofs.step_function_evaluation
public import Proofs.binomial_triangular_matrix
public import Proofs.sieve_equidistribution_estimate
public import Proofs.cone_module_reindexing
public import Proofs.cone_distance_identity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.main_approximation_existence.indicator_step_function_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate spectral_character_approximation.main_sieve_estimate.main_approximation_existence

theorem eq_indicator_step_function_bounds (h η : ℝ) (r : ℕ) (k₀ : ℤ) :
    indicator_matrix_to_function h η r k₀ = (block_matrix_cone_estimates.indicator_box η r k₀).iterative_join h η := by
  unfold indicator_matrix_to_function
  congr 1
  funext j k
  simp only [block_matrix_cone_estimates.indicator_box, index_in_range]
  by_cases h1 : j < r <;> by_cases h2 : k₀ ≤ k <;> by_cases h3 : k < log_two_over_eta_ceil η <;> simp [h1, h2, h3]

theorem satisfies_indicator_step_function_bounds (h η : ℝ) {r n : ℕ} (k₀ : ℤ) (hrn : r ≤ n) : decreasing_truncated_sequence_prop n (indicator_matrix_to_function h η r k₀) := by
  rw [eq_indicator_step_function_bounds]
  exact additive_combinatorics_sieve.Cone.cone_monotonicity_and_distance_bounds.property_upward_closed (grid_function_type.S_is (block_matrix_cone_estimates.indicator_box_property η r k₀) h η) hrn

theorem eq_cone {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n m : ℕ} {s : ℕ → ℝ → ℝ≥0}
    (hs : decreasing_truncated_sequence_prop n s) {E : product_finite_type → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable E) :
    sieve_equidistribution.conditional_main_term (w := w) P n (fun _ : Unit => fun _ : Fin (m + 1) => s) E (some 0) =
      Cone.cone_module_from_family (w.sys P h7) n (fun _ => s) E := by
  unfold sieve_equidistribution.conditional_main_term
  rw [dif_pos h7]
  have height_product_bound_height_invariance_and_dependence : ∀ u : Unit → (w.core P).W'.M.F, span_of_finset_pairwise Finset.univ u = u () := by
    intro u
    unfold span_of_finset_pairwise
    rw [Finset.univ_unique, Finset.toList_singleton]
    simp [normed_smul_metric_space.op_zero_right]
  rw [height_product_bound_height_invariance_and_dependence]
  show cone_with_integer_shift (w.sys P h7) n (fun _ : Fin (m + 1) => s) (fun o l => E o ((), l)) 0 = _
  unfold cone_with_integer_shift
  have pair_shift_succ : (fun ω => binomial_power_matrix (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) (fun l : Fin (m + 1) => E ω ((), l))) =
      fun ω l => E ω ((), l) := by
    funext ω
    rw [Int.cast_zero]
    unfold binomial_power_matrix
    rw [at_zero_is_one, Matrix.one_mulVec]
  rw [pair_shift_succ]
  let e : Fin (m + 1) ≃ Unit × Fin (m + 1) :=
    { toFun := fun l => ((), l), invFun := fun x => x.2, left_inv := fun _ => rfl,
      right_inv := fun x => by cases x; rfl }
  exact additive_combinatorics_sieve.Cone.cone_invariant_under_reindexing (w.sys P h7) e (a := fun _ => s) (fun _ => hs) hE

theorem exists_root_for_large_T {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    ∃ c : ℝ, 5 / 2 ≤ c ∧ c ^ 10935 = T ∧ ∀ k : ℕ, T ^ ((k : ℝ) / 10935) = c ^ k := by
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have valuation_subring_integral : (0 : ℝ) < T := lt_of_lt_of_le one_pos analytic_approx
  refine ⟨T ^ (1 / 10935 : ℝ), ?_⟩
  have h_pow_nonneg_7 : ∀ k : ℕ, T ^ ((k : ℝ) / 10935) = (T ^ (1 / 10935 : ℝ)) ^ k := fun k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; congr 1; ring
  have h_case : (T ^ (1 / 10935 : ℝ)) ^ 10935 = T := by
    rw [← h_pow_nonneg_7 10935]; norm_num
  refine ⟨?_, h_case, h_pow_nonneg_7⟩
  have h1 : (10 : ℝ) ^ (5000 / 10935 : ℝ) ≤ T ^ (1 / 10935 : ℝ) := by
    calc (10 : ℝ) ^ (5000 / 10935 : ℝ) = ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 10935 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ T ^ (1 / 10935 : ℝ) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h3 : (10 : ℝ) ^ (2 / 5 : ℝ) ≤ (10 : ℝ) ^ (5000 / 10935 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h4 : (5 / 2 : ℝ) ≤ (10 : ℝ) ^ (2 / 5 : ℝ) := by
    have h5 : ((10 : ℝ) ^ (2 / 5 : ℝ)) ^ 5 = 100 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    by_contra hlt
    push_neg at hlt
    have reduction_coordinate_height_dichotomy := pow_lt_pow_left₀ hlt (Real.rpow_nonneg (by norm_num) _) (by norm_num : (5 : ℕ) ≠ 0)
    rw [h5] at reduction_coordinate_height_dichotomy
    norm_num at reduction_coordinate_height_dichotomy
  linarith

theorem eleven_T_pow_bound {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) : 11 * T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ 1 / 4 := by
  have valuation_subring_integral : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  obtain ⟨c, hc, -, h_pow_nonneg_7⟩ := exists_root_for_large_T hT
  have nonzero_weight_existence_main_implication_chains_2 : T ^ (-((1 / 3 : ℝ) ^ 6)) = (c ^ 15)⁻¹ := by
    rw [Real.rpow_neg valuation_subring_integral.le, ← h_pow_nonneg_7 15]; norm_num
  rw [nonzero_weight_existence_main_implication_chains_2]
  have h_pow_le_6 : (44 : ℝ) ≤ c ^ 15 := by
    have := pow_le_pow_left₀ (by norm_num) hc 15
    norm_num at this
    linarith
  have c_pow_pos_2 : 0 < c ^ 15 := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ c_pow_pos_2]
  linarith

theorem sieve_delta_bound {T K lq e : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hK1 : 1 ≤ K) (hK : K ≤ T ^ (1 / 100000 : ℝ))
    (h_log_pos_6 : 0 ≤ lq) (hlq : lq ≤ T ^ (1 / 1000 : ℝ)) (he : e ≤ T ^ (-20 : ℝ)) :
    (11 * T ^ (-((1 / 3 : ℝ) ^ 6)) + 4 * T ^ (-((1 / 3 : ℝ) ^ 1)) + 1 * Real.sqrt K / T) *
        Real.sqrt (K * lq) + 1000 * 1 * e * T * K ≤ T ^ (-((1 / 3 : ℝ) ^ 7)) := by
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have valuation_subring_integral : (0 : ℝ) < T := lt_of_lt_of_le one_pos analytic_approx
  obtain ⟨c, hc, h_case, h_pow_nonneg_7⟩ := exists_root_for_large_T hT
  have hc0 : 0 < c := by linarith
  have nonzero_weight_existence_main_implication_chains_2 : T ^ (-((1 / 3 : ℝ) ^ 6)) = (c ^ 15)⁻¹ := by
    rw [Real.rpow_neg valuation_subring_integral.le, ← h_pow_nonneg_7 15]; norm_num
  have h_weight : T ^ (-((1 / 3 : ℝ) ^ 7)) = (c ^ 5)⁻¹ := by
    rw [Real.rpow_neg valuation_subring_integral.le, ← h_pow_nonneg_7 5]; norm_num
  have e1 : T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ (c ^ 15)⁻¹ := by
    rw [← nonzero_weight_existence_main_implication_chains_2]; exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hKc : K ≤ c := by
    refine hK.trans ?_
    have h1 := h_pow_nonneg_7 1
    rw [pow_one] at h1
    rw [← h1]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have k_lq_bound : K * lq ≤ (c ^ 6) ^ 2 := by
    rw [← pow_mul, ← h_pow_nonneg_7 12]
    calc K * lq ≤ T ^ (1 / 100000 : ℝ) * T ^ (1 / 1000 : ℝ) :=
          mul_le_mul hK hlq h_log_pos_6 (Real.rpow_nonneg valuation_subring_integral.le _)
      _ = T ^ ((1 / 100000 : ℝ) + 1 / 1000) := (Real.rpow_add valuation_subring_integral _ _).symm
      _ ≤ T ^ (((6 * 2 : ℕ) : ℝ) / 10935) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hs : Real.sqrt (K * lq) ≤ c ^ 6 :=
    (Real.sqrt_le_sqrt k_lq_bound).trans_eq (Real.sqrt_sq (by positivity))
  have hsK : Real.sqrt K ≤ c := Real.sqrt_le_iff.mpr ⟨hc0.le, by nlinarith⟩
  have h_continuous_3 : c ^ 20 ≤ T := by
    rw [← h_case]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_nu_eval : 0 < c ^ 20 := by positivity
  have h_ramification_tower : e * T ≤ T⁻¹ := by
    have h1 : T ^ (-20 : ℝ) ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    have h2 : T ^ (-2 : ℝ) = (T ^ 2)⁻¹ := by rw [Real.rpow_neg valuation_subring_integral.le]; norm_num
    calc e * T ≤ (T ^ 2)⁻¹ * T := mul_le_mul_of_nonneg_right (he.trans (h1.trans h2.le)) valuation_subring_integral.le
      _ = T⁻¹ := by rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ valuation_subring_integral.ne', mul_one]
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : 1 * Real.sqrt K / T ≤ (c ^ 15)⁻¹ := by
    rw [one_mul, div_le_iff₀ valuation_subring_integral]
    calc Real.sqrt K ≤ c := hsK
      _ ≤ c ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
      _ = (c ^ 15)⁻¹ * c ^ 20 := by field_simp; try ring
      _ ≤ (c ^ 15)⁻¹ * T := mul_le_mul_of_nonneg_left h_continuous_3 (by positivity)
  have hb1 : 11 * T ^ (-((1 / 3 : ℝ) ^ 6)) + 4 * T ^ (-((1 / 3 : ℝ) ^ 1)) + 1 * Real.sqrt K / T ≤
      16 * (c ^ 15)⁻¹ := by
    rw [nonzero_weight_existence_main_implication_chains_2]; linarith [e1, bound_on_bind_one_pow_lie_lattice_entry_bounds]
  have h_linear_inequality : (11 * T ^ (-((1 / 3 : ℝ) ^ 6)) + 4 * T ^ (-((1 / 3 : ℝ) ^ 1)) + 1 * Real.sqrt K / T) *
      Real.sqrt (K * lq) ≤ 16 * (c ^ 15)⁻¹ * c ^ 6 :=
    mul_le_mul hb1 hs (Real.sqrt_nonneg _) (by positivity)
  have h_ratio_bound_9 : 1000 * 1 * e * T * K ≤ 1000 * (c ^ 19)⁻¹ := by
    have hTi : T⁻¹ ≤ (c ^ 20)⁻¹ := inv_anti₀ h_nu_eval h_continuous_3
    calc 1000 * 1 * e * T * K = 1000 * (e * T) * K := by ring
      _ ≤ 1000 * (c ^ 20)⁻¹ * c :=
          mul_le_mul (mul_le_mul_of_nonneg_left (h_ramification_tower.trans hTi) (by norm_num)) hKc (by linarith)
            (by positivity)
      _ = 1000 * (c ^ 19)⁻¹ := by field_simp; try ring
  have key : 16 * c ^ 10 + 1000 ≤ c ^ 14 := by
    have h4 : (39 : ℝ) ≤ c ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) hc 4
      norm_num at this
      linarith
    have eval_sum_result : (9000 : ℝ) ≤ c ^ 10 := by
      have := pow_le_pow_left₀ (by norm_num) hc 10
      norm_num at this
      linarith
    have monomial_le_g : c ^ 14 = c ^ 10 * c ^ 4 := by ring
    nlinarith
  have hfin : 16 * (c ^ 15)⁻¹ * c ^ 6 + 1000 * (c ^ 19)⁻¹ ≤ (c ^ 5)⁻¹ := by
    have c_pow_pos : 0 < c ^ 19 := by positivity
    calc 16 * (c ^ 15)⁻¹ * c ^ 6 + 1000 * (c ^ 19)⁻¹ = (16 * c ^ 10 + 1000) / c ^ 19 := by
          field_simp; try ring
      _ ≤ c ^ 14 / c ^ 19 := div_le_div_of_nonneg_right key c_pow_pos.le
      _ = (c ^ 5)⁻¹ := by field_simp; try ring
  rw [h_weight]
  linarith [h_linear_inequality, h_ratio_bound_9, hfin]

end spectral_character_approximation.main_sieve_estimate.main_approximation_existence.indicator_step_function_bounds

namespace spectral_character_approximation.main_sieve_estimate.main_approximation_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate indicator_step_function_bounds

theorem main_error_bound_existence : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure Q select_dimension : ℕ} [NeZero integral_fixed_point_structure] [NeZero Q]
    [NeZero select_dimension],
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 → parameter_structure_modular_frame_parameters β r sc h_real_value US integral_fixed_point_structure Q →
    h_real_value ≤ Real.log Q → sc.T ^ C * select_dimension ≤ Q → zc ≤ Real.log select_dimension →
    ∀ (h_approx_field : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure (matrix_to_function_main_approximation_existence h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (α : Φ × Fin (r + 1))
      (B' : product_finite_type → Unit × Fin (ceiling_step_count β r + 1) → ZMod Q) (Z : product_finite_type → Unit × Fin (ceiling_step_count β r + 1) → ZMod select_dimension),
      uniform_random_variable (fun o => (B' o, Z o)) →
      inner_product_form ((block_diagonal_matrix_house_bound_infrastructure h η β r k₀ Q h_approx_field α).Y fun o => zmod_shift_add (B' o) (Z o)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ zmod_equidistribution_main.sieve_decay_power sc 7 := by
  obtain ⟨c₁, h₁⟩ := main_construction_error_bound
  obtain ⟨c₂, h₂⟩ := main_existence_with_approximation_main_approximation_existence
  obtain ⟨c₃, h₃⟩ := exists_approximation_map
  refine ⟨max c₁ (max c₂ c₃), 10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc integral_fixed_point_structure Q select_dimension _ _ _ h_root_intro parameter_constraints_main closure_prop h_w_le_u dim_le_q coeff_complex_height_bound h_approx_field α B' Z h_omega_bound_2
  have hR₁ := main_hypothesis_bundle_main_sieve_estimate.mono (le_max_left _ _) parameter_constraints_main
  have hR₂ := main_hypothesis_bundle_main_sieve_estimate.mono ((le_max_left _ _).trans (le_max_right _ _)) parameter_constraints_main
  have h_remaining_30 := main_hypothesis_bundle_main_sieve_estimate.mono ((le_max_right _ _).trans (le_max_right _ _)) parameter_constraints_main
  have h_omega_tendsto : zmod_equidistribution_main.sieve_condition sc := parameter_constraints_main.env.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := h_omega_tendsto.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have h_card_embeddings : Fintype.card (Unit × Fin (ceiling_step_count β r + 1)) = ceiling_step_count β r + 1 := by simp
  have h_card_eq_degree : (1 : ℝ) ≤ Fintype.card (Unit × Fin (ceiling_step_count β r + 1)) := by
    rw [h_card_embeddings]; push_cast; linarith [(Nat.cast_nonneg (ceiling_step_count β r) : (0 : ℝ) ≤ ceiling_step_count β r)]
  have h_card_le_injective : (Fintype.card (Unit × Fin (ceiling_step_count β r + 1)) : ℝ) ≤ sc.T ^ (1 / 100000 : ℝ) := by
    refine le_trans ?_ parameter_constraints_main.card_le
    exact_mod_cast Fintype.card_le_of_injective
      (fun b : Unit × Fin (ceiling_step_count β r + 1) => ((α, b.2) : integral_section_main Φ β r)) fun x y hxy => by
        obtain ⟨⟨⟩, i⟩ := x
        obtain ⟨⟨⟩, j⟩ := y
        simp only [Prod.mk.injEq] at hxy
        rw [hxy.2]
  have hσ : (Fintype.card (Unit × Fin (ceiling_step_count β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    h_card_le_injective.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))
  have hS' := closure_prop
  obtain ⟨bounded_section_degree, -, h_s_prime_witness, hs'_component, algebra_map_in_graded_ideal⟩ := hS'
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  have h_dim_nonneg : (0 : ℝ) < select_dimension := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne select_dimension))
  have hK1 : (1 : ℝ) ≤ (4 : ℝ) ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (by linarith [(Nat.cast_nonneg (ceiling_step_count β r) : (0 : ℝ) ≤ ceiling_step_count β r)]))
      (one_le_pow₀ analytic_approx)
  have h_q_le_fixed : (Q : ℝ) ≤ integral_fixed_point_structure := le_trans (le_mul_of_one_le_left h_log_height_nonneg_2.le hK1) bounded_section_degree
  have h_log_nonneg_7 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q))
  have h_log_le_u : Real.log Q ≤ Real.log integral_fixed_point_structure := Real.log_le_log h_log_height_nonneg_2 h_q_le_fixed
  have log_q_le_t_3 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_log_q_le_us : Real.log Q ≤ US := h_log_le_u.trans h_s_prime_witness
  have h_valuation_nonneg_3 : (select_dimension : ℝ) * sc.T ^ 10 ≤ Q := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at dim_le_q
    linarith
  have h_dim_le_q_2 : (select_dimension : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right h_dim_nonneg.le (one_le_pow₀ analytic_approx)) h_valuation_nonneg_3
  have h_log_dim : Real.log select_dimension ≤ US := (Real.log_le_log h_dim_nonneg h_dim_le_q_2).trans h_log_q_le_us
  have hsup := parameter_constraints_main.theorem_sieve_with_prime_q0 (block_matrix_cone_estimates.indicator_box η r k₀) (block_matrix_cone_estimates.indicator_box_property η r k₀)
  rw [← eq_indicator_step_function_bounds] at hsup
  obtain ⟨eisenstein_lambert_series⟩ := hsup.1 Q h_w_le_u h_log_q_le_us
  obtain ⟨ζ, -⟩ := hsup.2 select_dimension coeff_complex_height_bound h_log_dim
  have hs : decreasing_truncated_sequence_prop sc.n (indicator_matrix_to_function h η r k₀) := satisfies_indicator_step_function_bounds h η k₀ parameter_constraints_main.r_le
  have h_approx_cond_14 := (h₁ h_root_intro hR₁ closure_prop h_approx_field α).1
  have hP : ∀ P ∈ sc.ω.S, ∀ h7 : 7 ≤ (P : ℕ),
      ∀ E : product_finite_type → Unit × Fin (ceiling_step_count β r + 1) → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable E →
        inner_product_form (scaled_vandermonde_construction h η β r k₀ w sc.n (α.2 : ℕ) P E) (kernel_quotient_path_construction (w.core P).W' B') ≤
          1 * inner_product_form (Cone.cone_module_from_family (w.sys P h7) sc.n (fun _ => indicator_matrix_to_function h η r k₀) E) (kernel_quotient_path_construction (w.core P).W' B') +
            4 * zmod_equidistribution_main.sieve_decay_power sc 1 * norm_from_origin (kernel_quotient_path_construction (w.core P).W' B') := by
    intro P h_weighted_homog_sum h7 E hE
    haveI : (w.core P).W'.IsDense := (w.core P).dense
    obtain ⟨-, h_second, h_equiv_up, h_intro_var_23⟩ := h₂ h_root_intro hR₂ P h_weighted_homog_sum (α.2 : ℕ)
    obtain ⟨u₀, h_u0_le_u, h_top_mem⟩ := h₃ h_root_intro h_remaining_30 P h_weighted_homog_sum (α.2 : ℕ)
    have hle : approx_pair_shift_probabilistic_independence_bounds_2 (zmod_equidistribution_main.sieve_decay_power sc 1) (scaled_vandermonde_construction h η β r k₀ w sc.n (α.2 : ℕ) P)
        (fun E => Cone.cone_module_from_family (w.sys P h7) sc.n (fun _ => indicator_matrix_to_function h η r k₀) E) := by
      intro E₁ E₂ h12
      have h2 := h_second E₁ E₂ h12
      beta_reduce at h2 ⊢
      rwa [eq_cone P h7 hs (independent_family_measure.pair_independent_snd h12)] at h2
    have hV : Loc B' := (independent_family_measure.indep_fst (E := B') (E' := Z) h_omega_bound_2).1
    have key := approximation_error_bound_main_approximation_existence (w.sys P h7) hs h_equiv_up h_intro_var_23 hle h_u0_le_u
      (fun E hE => (zero_iff_projection_zero _).1 (h_top_mem E hE).1) (fun E hE => (h_top_mem E hE).1) (fun E hE => (h_top_mem E hE).2.1)
      (fun E hE => (h_top_mem E hE).2.2) hE hV
    linarith [key]
  have hε0 : 0 ≤ 11 * zmod_equidistribution_main.sieve_decay_power sc 6 := mul_nonneg (by norm_num) (Real.rpow_nonneg valuation_subring_integral.le _)
  have hε : 11 * zmod_equidistribution_main.sieve_decay_power sc 6 ≤ 1 / 4 := eleven_T_pow_bound hT
  have h_delta_nonneg_3 : 0 ≤ 4 * zmod_equidistribution_main.sieve_decay_power sc 1 := mul_nonneg (by norm_num) (Real.rpow_nonneg valuation_subring_integral.le _)
  have log_bound_8 := scale_normalization_moments.main_moments_estimate h_omega_tendsto hσ (fun _ : Unit × Fin (ceiling_step_count β r + 1) => eisenstein_lambert_series) ζ h_valuation_nonneg_3 log_q_le_t_3
    algebra_map_in_graded_ideal h_approx_cond_14 hε0 hε zero_le_one h_delta_nonneg_3 h_omega_bound_2 hP
  refine log_bound_8.trans ?_
  unfold zmod_equidistribution_main.sieve_decay_power
  exact sieve_delta_bound hT h_card_eq_degree h_card_le_injective h_log_nonneg_7 log_q_le_t_3 h_omega_tendsto.2.2

end spectral_character_approximation.main_sieve_estimate.main_approximation_existence

end
