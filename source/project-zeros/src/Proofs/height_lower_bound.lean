module
public import Proofs.additive_combination_sieve
import Proofs.distance_correction_invariance

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

variable (w : main_construction_data_additive_combinatorics_sieve)

theorem height_lower_bound_inequality {y_coord Y_function_t_eq_s_plus_one analytic_apply_shift pB Φ yh : w.A.M.F} {R₁ integral_element_in_integral_closure_valuation_integral_closure theta_matrix_first_moment B₁ δ E E' span_of_rational_lattice derivation_approximation_framework : ℝ}
    (ν : matroid_structure_entropy_decomposition_determinant_3.geometric_data w.A) (hA : IsRat w.d y_coord R₁ integral_element_in_integral_closure_valuation_integral_closure) (hB : IsRat w.d Y_function_t_eq_s_plus_one R₁ theta_matrix_first_moment) (hR : 1 ≤ R₁)
    (h_val_bound_6 : w.d.corrected_integral_def ν y_coord ≤ span_of_rational_lattice) (h_dep : w.d.corrected_integral_def ν Y_function_t_eq_s_plus_one ≤ derivation_approximation_framework) (h_val_nonneg : dist y_coord analytic_apply_shift ≤ E) (d_le_b : dist Y_function_t_eq_s_plus_one pB ≤ E)
    (phi_zero : Φ.step_mean = 0) (hΦ : w.approximation_sequence Φ R₁ B₁ δ) (hd : dist ((analytic_apply_shift ⊞₂ Φ) ⊞₂ (pB ⊞₂ Φ)) yh ≤ E')
    (hy0 : yh.step_mean = 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ span_of_rational_lattice + derivation_approximation_framework + 2 * B₁ - 2 * field_element_sum ν Φ + field_element_sum ν yh + 10 ^ 6 * R₁ * Real.log (100 * R₁ / δ) +
      (2 * E + E' + 60 * δ) * weighted_log_distance ν := by
  have ht := lipschitz_constant_nonneg ν
  obtain ⟨v₁, hv₁, h_good_hypotheses_3, h_approx_pair_3⟩ := rational_approximation_pair w hA phi_zero hΦ hδ hδ1 hR hR rfl rfl
  obtain ⟨v₂, hv₂, h_good_hypotheses_2, h_approx_pair⟩ := rational_approximation_pair w hB phi_zero hΦ hδ hδ1 hR hR rfl rfl
  have approximation_seq : w.approximation_sequence v₂ (2 * (R₁ + R₁ + 4)) (w.d.D v₂) 0 :=
    ⟨v₂, ⟨hv₂.fin, hv₂.mean, hv₂.range, le_rfl⟩, (dist_self v₂).le⟩
  have hS₁ : (1 : ℝ) ≤ 2 * (R₁ + R₁ + 4) := by linarith
  obtain ⟨v₃, v_le_one, h_approximation, h_approx_pair_2⟩ := rational_approximation_pair w hv₁ hv₂.mean approximation_seq hδ hδ1 hS₁ hS₁ rfl rfl
  have h₁ := h_approx_pair_3 ν
  have h₂ := h_approx_pair ν
  have h₃ := h_approx_pair_2 ν
  rw [map_decomposition_field_galois_approximation w.d ν v₃] at h₃
  rw [map_decomposition_field_galois_approximation w.d ν v₂] at h₂
  have h_cardinality_bound : 0 ≤ w.d.D v₃ := w.d.nonneg_D_when_N_zero v_le_one.fin
  have hd₁ : dist v₁ (analytic_apply_shift ⊞₂ Φ) ≤ δ + 8 * δ + E := by
    have := normed_smul_metric_space.op_lipschitz y_coord Φ analytic_apply_shift Φ
    rw [dist_self, add_zero] at this
    linarith [dist_triangle v₁ (y_coord ⊞₂ Φ) (analytic_apply_shift ⊞₂ Φ)]
  have hd₂ : dist v₂ (pB ⊞₂ Φ) ≤ δ + 8 * δ + E := by
    have := normed_smul_metric_space.op_lipschitz Y_function_t_eq_s_plus_one Φ pB Φ
    rw [dist_self, add_zero] at this
    linarith [dist_triangle v₂ (Y_function_t_eq_s_plus_one ⊞₂ Φ) (pB ⊞₂ Φ)]
  have hd₃ : dist v₃ yh ≤ 2 * E + E' + 26 * δ := by
    have h12 := normed_smul_metric_space.op_lipschitz v₁ v₂ (analytic_apply_shift ⊞₂ Φ) (pB ⊞₂ Φ)
    linarith [dist_triangle v₃ (v₁ ⊞₂ v₂) ((analytic_apply_shift ⊞₂ Φ) ⊞₂ (pB ⊞₂ Φ)),
      dist_triangle v₃ ((analytic_apply_shift ⊞₂ Φ) ⊞₂ (pB ⊞₂ Φ)) yh]
  have hb : field_element_sum ν v₃ ≤ field_element_sum ν yh + dist v₃ yh * weighted_log_distance ν := by
    have := lipschitz_bound_on_w_function ν v₃ yh
    linarith [le_abs_self (field_element_sum ν v₃ - field_element_sum ν yh)]
  have hb' : dist v₃ yh * weighted_log_distance ν ≤ (2 * E + E' + 26 * δ) * weighted_log_distance ν :=
    mul_le_mul_of_nonneg_right hd₃ ht
  set option_bool_fin_pair_type := Real.log (100 * R₁ / δ) with h_indicator_sum
  have hR₀ : 0 ≤ R₁ := by linarith
  have height_bound_4 : ∀ S : ℝ, 1 ≤ S → S ≤ 28 * R₁ → 2 * S / δ ≤ 100 * R₁ / δ →
      2000 * S * Real.log (2 * S / δ) ≤ 2000 * (28 * R₁) * option_bool_fin_pair_type := by
    intro S hS1 hS h_basic_open
    have hpos : 0 < 2 * S / δ := by positivity
    have h_log_nonneg_59 : 0 ≤ Real.log (2 * S / δ) := Real.log_nonneg (by
      rw [le_div_iff₀ hδ]; linarith)
    have nonvanishing_log_representation : Real.log (2 * S / δ) ≤ option_bool_fin_pair_type := Real.log_le_log hpos h_basic_open
    have := mul_le_mul hS nonvanishing_log_representation h_log_nonneg_59 (by linarith)
    nlinarith
  have hK₁ := height_bound_4 (R₁ + R₁ + 4) (by linarith) (by linarith)
    (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have h_linear_bound_5 : (2 * (R₁ + R₁ + 4) + 2 * (R₁ + R₁ + 4) + 4 : ℝ) ≤ 28 * R₁ := by linarith
  have hK₃ := height_bound_4 (2 * (R₁ + R₁ + 4) + 2 * (R₁ + R₁ + 4) + 4) (by linarith) h_linear_bound_5
    (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have h_aux_eq_log : 0 ≤ option_bool_fin_pair_type := Real.log_nonneg (by rw [le_div_iff₀ hδ]; nlinarith)
  have hr_applied : 0 ≤ R₁ * option_bool_fin_pair_type := mul_nonneg hR₀ h_aux_eq_log
  have h_delta_le_t : 0 ≤ δ * weighted_log_distance ν := mul_nonneg hδ.le ht
  nlinarith [h₁, h₂, h₃, h_cardinality_bound, hb, hb', hK₁, hK₃, hr_applied, h_delta_le_t]

end additive_combinatorics_sieve
