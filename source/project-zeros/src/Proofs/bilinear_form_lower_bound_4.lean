module

public import Proofs.filtration_partial_truncation
public import Proofs.ratio_vanishing_error_bound
public import Proofs.zero_vanishing_error_bound
public import Proofs.subgraph_edge_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem lower_bound_on_bilinear_form_filtration_truncation (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.filtration_data_diophantine_approximation_main_10,
    F.γ - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.base_point (E.A • matrix_patch F 0)) := by
  intro k
  obtain ⟨c₁, h₁⟩ := zero_vanishing_error_bound.main_error_bound_zero_vanishing_error_bound (L := L) hH
  obtain ⟨c₂, h₂⟩ := zero_vanishing_error_bound.exists_edge_bound_for_subgraph (L := L)
  refine ⟨max (max c₁ c₂) (k + 3), fun E hE F => ?_⟩
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have w_unipotent : E.valid_encoding_structure_conditional_midpoint_protocol (k + 3) := hE.mono (le_max_right _ _)
  have hip := h₁ E h_approx_condition F
  have hb := h₂ E h_prob_indep_bound_5 F
  have hg := zero_vanishing_error_bound.ratio_identity_zero_vanishing_error_bound F
  obtain ⟨hcR, hZT, -⟩ := w_unipotent
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have he0 : 0 ≤ E.sc.e := E.sc.chain_edge_lengths_positive.le
  have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
  have beta_in_t : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := E.beta_T_bounds.1.2.2.2.1
  have one_le_exp_beta : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ analytic_approx) beta_in_t
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    simp only [main_structure_spectral_character_approximation.A]
    exact Real.coe_toNNReal _ (by positivity)
  have h_num_ne_zero : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hγ : F.γ = (E.A : ℝ) * automorphism_family_distance F.m' (E.weighted_step_function F.v) (F.e 0) := by
    rw [hg]; field_simp
  have h_power_bound_23 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ jac_det_field (by omega)) hZT
  have h_ramification_tower : E.sc.e * E.sc.T ^ (k + 3) ≤ 1 := by
    have h1 : E.sc.T ^ (k + 3) ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ analytic_approx hcR
    have h2 : E.sc.e * E.sc.T ^ E.nat_matrix_to_real ≤ 1 := by
      have h_cd_positive : 0 < E.sc.T ^ E.nat_matrix_to_real := by positivity
      calc E.sc.e * E.sc.T ^ E.nat_matrix_to_real ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ E.nat_matrix_to_real :=
            mul_le_mul_of_nonneg_right he h_cd_positive.le
        _ = 1 := inv_mul_cancel₀ h_cd_positive.ne'
    exact le_trans (mul_le_mul_of_nonneg_left h1 he0) h2
  have v_le_bound_expr : E.Z * E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    have h_set_eq_2 : 0 < E.Z ^ k := by positivity
    have h3 : E.Z ^ (k + 1) ≤ E.sc.T ^ (k + 1) := pow_le_pow_left₀ (by linarith) h_power_bound_23 _
    rw [inv_eq_one_div, le_div_iff₀ h_set_eq_2]
    calc E.Z * E.sc.e * E.sc.T ^ 2 * E.Z ^ k = E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 1) := by ring
      _ ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ (k + 1) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = E.sc.e * E.sc.T ^ (k + 3) := by ring
      _ ≤ 1 := h_ramification_tower
  have h_sum_bound_3 : (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [hA]
    calc E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2) = E.g.β * (E.Z * E.sc.e * E.sc.T ^ 2) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left v_le_bound_expr (by linarith)
  have ideal_restriction_norm_bound : automorphism_family_distance F.m' (E.weighted_step_function F.v) (F.e 0) - E.sc.e * E.sc.T ^ 2 ≤ inner_product_form F.B (matrix_patch F 0) := by
    have := (abs_le.1 hip).1
    linarith
  have hmul : (E.A : ℝ) * (automorphism_family_distance F.m' (E.weighted_step_function F.v) (F.e 0) - E.sc.e * E.sc.T ^ 2) ≤
      (E.A : ℝ) * inner_product_form F.B (matrix_patch F 0) := mul_le_mul_of_nonneg_left ideal_restriction_norm_bound h_num_ne_zero.le
  rw [hγ]
  nlinarith [hmul, hb, h_sum_bound_3]

end spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation

end
