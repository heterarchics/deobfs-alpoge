module
public import Proofs.field_construction_data
public import Proofs.prime_cardinality_finrank_bound
public import Proofs.independent_family_cones
public import Proofs.scaling_parameter_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.main_construction_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem real_polynomial_inequality_bound_main_construction_bounds {T x N : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ T) (valuation_bound_submodule_2 : 0 ≤ N)
    (hN : N ≤ T ^ 4 / 2) : N * (2 * x * T + 1) ≤ T ^ 6 := by
  have h_prod_ne_zero : x ≤ T / 10 := by nlinarith
  have h1 : 0 ≤ 2 * x * T + 1 := by positivity
  have cumulative_implication_4 : 0 ≤ T ^ 4 := by positivity
  calc N * (2 * x * T + 1) ≤ T ^ 4 / 2 * (2 * x * T + 1) := mul_le_mul_of_nonneg_right hN h1
    _ ≤ T ^ 4 / 2 * (2 * (T / 10) * T + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
    _ ≤ T ^ 6 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 2]

open Classical in
theorem large_threshold_existence_main_construction_bounds : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA commuting_subalgebra_def : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (commuting_subalgebra_def α)) (S α) τ').iterative_join))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, saturation_set → uniform_ball w.D (q α)) (V : ∀ α, saturation_set → Θ α) (Ps : Finset (transcendental_witness L)) (s : κ → transcendental_witness L → ℝ),
      tiling_data_structure w c sc g σ iA commuting_subalgebra_def S q X V Ps s → σ = 1 →
    ∀ U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA commuting_subalgebra_def S q J X V Ps, letI := U.lv.h_lv_instance;
      p_adic_norm_formula (U.lv.Λ.scaled_y0 U.lv.doubly_stoch_matrix_field) ^ 2 ≤ sc.T ^ 6 := by
  intro c₂ cF
  refine ⟨0, fun c _ w sc g σ κ _ _ iA commuting_subalgebra_def S q _ J Θ _ _ _ X V Ps s hyp _ U => ?_⟩
  letI := U.lv.h_lv_instance
  have hU : proper_analytic_action_data (fun o γ => U.lv.doubly_stoch_matrix_field γ o) :=
    proper_analytic_action_data.prod_fst_x (E := fun o γ => U.lv.doubly_stoch_matrix_field γ o) (E' := fun o α => V α o) U.lv.proper_action_data_2
  obtain ⟨h_open_immersion, hI⟩ := indep_pi_iff.mp hU
  have h_cubic_bound_6 : ∀ γ, is_nonpositive_on_special_set (U.lv.Λ.part γ (U.lv.doubly_stoch_matrix_field γ)) ∧ stabilizer_of_coloring (U.lv.doubly_stoch_matrix_field γ) (U.lv.Λ.part γ (U.lv.doubly_stoch_matrix_field γ)) :=
    fun γ => ⟨U.lv.Λ.valid_implies_well_formed γ _ (h_open_immersion γ), U.lv.Λ.fix γ _ (h_open_immersion γ)⟩
  have hsum : p_adic_norm_formula (U.lv.Λ.scaled_y0 U.lv.doubly_stoch_matrix_field) ^ 2 = ∑ γ, p_adic_norm_formula (U.lv.Λ.part γ (U.lv.doubly_stoch_matrix_field γ)) ^ 2 :=
    (additive_combinatorics_sieve.Field.field_galois_approximation.butterfly_exchange_law (h := w.tomasking_structure) hI h_cubic_bound_6 h_cubic_bound_6).2.1
  have upper_tail_sup_2 : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have supported_by_k_3 : w.supported_by_K_only ^ 10 ≤ sc.T := hyp.jacobian_u_bound_exp.2.2.2
  have h_support_ge_100_2 : (100 : ℝ) ≤ w.supported_by_K_only := w.entropy_admissible.hundred
  have h_card_le_bound_3 : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.entropy_admissible.norm_le_total_norm
  have moller_character_formula : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_supported_by_k_2 : (1 : ℝ) ≤ w.supported_by_K_only := by linarith
  have term_mrdlpp : ((Fintype.card w.D : ℝ) ^ 2) ^ 2 ≤ sc.T := by
    calc ((Fintype.card w.D : ℝ) ^ 2) ^ 2 = (Fintype.card w.D : ℝ) ^ 4 := by ring
      _ ≤ w.supported_by_K_only ^ 4 := pow_le_pow_left₀ moller_character_formula h_card_le_bound_3 4
      _ ≤ w.supported_by_K_only ^ 10 := pow_le_pow_right₀ h_supported_by_k_2 (by norm_num)
      _ ≤ sc.T := supported_by_k_3
  have h_t_le_sq : (10 : ℝ) ^ 20 ≤ sc.T := by
    calc (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
      _ ≤ w.supported_by_K_only ^ 10 := pow_le_pow_left₀ (by norm_num) h_support_ge_100_2 10
      _ ≤ sc.T := supported_by_k_3
  have h_moller_2 : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
    have spec_map_comp_eq : (0 : ℝ) ≤ w.supported_by_K_only := by linarith
    have h1 : w.supported_by_K_only = (w.supported_by_K_only ^ 10) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul spec_map_comp_eq]; norm_num
    have hD : (Fintype.card w.D : ℝ) = Module.finrank ℚ L := by exact_mod_cast w.card_D_eq_finrank
    rw [← hD]
    calc (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := h_card_le_bound_3
      _ = (w.supported_by_K_only ^ 10) ^ ((1 : ℝ) / 10) := h1
      _ ≤ sc.T ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) supported_by_k_3 (by norm_num)
  have hcard := hyp.card_construction_leq_t_pow_four h_t_le_sq h_moller_2 (sieve_parameter_context.n_leq_T sc)
  have hn : U.sc₂.n = sc.n := U.inner.1.2.1
  have hY : U.sc₂.Y = sc.Y := U.inner.1.2.2.2.1
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ γ, p_adic_norm_formula (U.lv.Λ.part γ (U.lv.doubly_stoch_matrix_field γ)) ^ 2 ≤
      2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1 := by
    intro γ
    have h := U.lv.Λ.norm_sq_of_G_eq_j_times_v γ _ (h_open_immersion γ)
    rw [hn, hY] at h
    have hnl : (sc.n : ℝ) * Real.log sc.Y ≤ sc.T := sc.log_bound_13
    have modular_difference_expression_derivative : (0 : ℝ) ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 := by positivity
    calc _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 := h
      _ = 2 * (Fintype.card w.D : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log sc.Y) + 1 := by ring
      _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1 := by
        gcongr
  rw [hsum]
  calc ∑ γ, p_adic_norm_formula (U.lv.Λ.part γ (U.lv.doubly_stoch_matrix_field γ)) ^ 2
      ≤ ∑ sum_over_gamma : extended_index_type_main_existence_theorem κ Ps sc.n, (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1) :=
        Finset.sum_le_sum fun γ _ => valuation_bound_estimate_discriminant_solution_decomposition γ
    _ = (Fintype.card (extended_index_type_main_existence_theorem κ Ps sc.n) : ℝ) * (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ sc.T ^ 6 := real_polynomial_inequality_bound_main_construction_bounds upper_tail_sup_2 (by positivity) term_mrdlpp (Nat.cast_nonneg _) hcard

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.main_construction_bounds
