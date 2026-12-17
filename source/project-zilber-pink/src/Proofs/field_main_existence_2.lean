module
public import Proofs.field_construction_data
public import Proofs.galois_field_decomposition
public import Proofs.prime_cardinality_finrank_bound
public import Proofs.part_decomposition_variance
public import Proofs.projection_module_properties
public import Proofs.scaling_parameter_bounds
public import Proofs.independent_family_props
public import Proofs.uniform_random_variable_equiv

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_main_existence_2
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem field_main_existence_field_main_existence_3 (hH : uniform_nonempty_property L) : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA commuting_subalgebra_def : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (commuting_subalgebra_def α)) (S α) τ').iterative_join))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, saturation_set → uniform_ball w.D (q α)) (V : ∀ α, saturation_set → Θ α) (Ps : Finset (transcendental_witness L)) (s : κ → transcendental_witness L → ℝ),
      tiling_data_structure w c sc g σ iA commuting_subalgebra_def S q X V Ps s →
    ∀ U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA commuting_subalgebra_def S q J X V Ps, letI := U.lv.h_lv_instance;
      (Fintype.card (extended_index_type_main_existence_theorem κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 ∧ p_adic_norm_formula (U.lv.Λ.scaled_y0 U.lv.doubly_stoch_matrix_field) ^ 2 ≤ sc.T ^ 6 := by
  intro c₂ cF
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA commuting_subalgebra_def S q _ J Θ _ _ _ X V Ps s hyp U
  letI := U.lv.h_lv_instance
  have supported_by_k_3 : (100 : ℝ) ≤ w.supported_by_K_only := w.entropy_admissible.hundred
  have h_support_bound_6 : w.supported_by_K_only ^ 10 ≤ sc.T := hyp.jacobian_u_bound_exp.2.2.2
  have spec_map_comp_eq : (0 : ℝ) ≤ w.supported_by_K_only := by linarith
  have h_card_le_bound_3 : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := main_construction_data_additive_combinatorics_sieve.card_D_le_bound (w := w)
  have total_coeff_degree : (Module.finrank ℚ L : ℝ) = Fintype.card w.D := by
    exact_mod_cast (main_construction_data_additive_combinatorics_sieve.card_D_eq_finrank (w := w)).symm
  have h_t_le_sq : (10 : ℝ) ^ 20 ≤ sc.T := by
    have h1 : (100 : ℝ) ^ 10 ≤ w.supported_by_K_only ^ 10 := pow_le_pow_left₀ (by norm_num) supported_by_k_3 10
    have h2 : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_t_le_sq
  have c_lt_length : w.supported_by_K_only ≤ sc.T ^ ((1 : ℝ) / 10) := by
    have h := Real.rpow_le_rpow (pow_nonneg spec_map_comp_eq 10) h_support_bound_6 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul spec_map_comp_eq,
      show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] at h
  have hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
    rw [total_coeff_degree]; exact h_card_le_bound_3.trans c_lt_length
  have hcard : (Fintype.card (extended_index_type_main_existence_theorem κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 :=
    hyp.card_construction_leq_t_pow_four h_t_le_sq hd sc.n_leq_T
  refine ⟨hcard.trans (by nlinarith [pow_nonneg (zero_le_one.trans analytic_approx_3) 4]), ?_⟩
  have hX : proper_analytic_action_data (fun t γ => U.lv.doubly_stoch_matrix_field γ t) :=
    proper_analytic_action_data.prod_fst_x (E := fun o γ => U.lv.doubly_stoch_matrix_field γ o) (E' := fun o α => V α o) U.lv.proper_action_data_2
  have card_le_bound : ∀ γ, proper_analytic_action_data (U.lv.doubly_stoch_matrix_field γ) := ((indep_pi_iff (E := fun γ o => U.lv.doubly_stoch_matrix_field γ o)).1 hX).1
  have hn₂ : U.sc₂.n = sc.n := U.inner.1.2.1
  have h_map_im_eq : U.sc₂.Y = sc.Y := U.inner.1.2.2.2.1
  have h_log_y_eq : (0 : ℝ) ≤ sc.n * Real.log sc.Y :=
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans sc.log_Y_at_least_one)
  have modular_difference_expression_derivative : 2 * (Fintype.card w.D : ℝ) ^ 2 ≤ sc.T := by
    have z_sub_x_ne_zero : (2 : ℝ) ≤ w.supported_by_K_only ^ 8 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) supported_by_k_3 8)
    have hsq : (Fintype.card w.D : ℝ) ^ 2 ≤ w.supported_by_K_only ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h_card_le_bound_3 2
    have eval_sum_result : w.supported_by_K_only ^ 10 = w.supported_by_K_only ^ 2 * w.supported_by_K_only ^ 8 := by ring
    nlinarith [pow_nonneg spec_map_comp_eq 2]
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ γ, p_adic_norm_formula (U.lv.Λ.part γ (U.lv.doubly_stoch_matrix_field γ)) ^ 2 ≤ 2 * sc.T ^ 2 := by
    intro γ
    have h := U.lv.Λ.norm_sq_of_G_eq_j_times_v γ (U.lv.doubly_stoch_matrix_field γ) (card_le_bound γ)
    rw [hn₂, h_map_im_eq] at h
    have h2 : 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y ≤ sc.T * sc.T := by
      have := mul_le_mul modular_difference_expression_derivative sc.log_bound_13 h_log_y_eq (zero_le_one.trans analytic_approx_3)
      linarith
    nlinarith
  have hsplit := (iterative_sequence_structure.compatible_family_truncated_gauge_approximation.part_decomposition_and_variance_identity U.lv.Λ U.lv.doubly_stoch_matrix_field hX).2.2.2
  rw [hsplit]
  calc ∑ γ, p_adic_norm_formula (U.lv.Λ.part γ (U.lv.doubly_stoch_matrix_field γ)) ^ 2 ≤ ∑ sum_over_gamma : extended_index_type_main_existence_theorem κ Ps sc.n, 2 * sc.T ^ 2 :=
        Finset.sum_le_sum fun γ _ => valuation_bound_estimate_discriminant_solution_decomposition γ
    _ = (Fintype.card (extended_index_type_main_existence_theorem κ Ps sc.n) : ℝ) * (2 * sc.T ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ sc.T ^ 4 / 2 * (2 * sc.T ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = sc.T ^ 6 := by ring

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_main_existence_2
