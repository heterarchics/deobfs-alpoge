import Proofs.diophantine_height_bounds_4
import Proofs.diophantine_composition
import Proofs.bivariate_coeff_encoding
import Proofs.house_function_properties

noncomputable section
namespace bounded_height_framework.diophantine_height_bounds
open NumberField Polynomial D

theorem diagonalization_property {c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index : ℕ → ℕ → ℕ → ℕ} (h1 : infinite_place_shift_bounds c1) (h3 : p_adic_factorization_statement matrix_divisibility_implies_subspace_preservation)
    (h4 : auxiliary_inequality_system c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index) (h5 : p_adic_lift_statement shifted_cl_index) : auxiliary_prop_3 (D.combined_degree_bound_root_height_bounds_3 c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index) := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst h_det_norm_lower_bound hJt
  obtain ⟨moller_column_decomposition, hX1, hXD, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := h1 a N d F hd G α β lam hD s t hst
  have h_cell_property : ((D.combined_degree_bound_root_height_bounds_3 c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index a N d * (0 + Q + 1) : ℕ) : ℝ) * complexity_measure_root_height_bounds_3 G α β lam < diophantine_approximation_height_bounds.ht t := by
    rw [zero_add]
    exact h_det_norm_lower_bound
  have pow_le_house_pow : c1 a N d ≤ D.combined_degree_bound_root_height_bounds_3 c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index a N d * (0 + Q + 1) :=
    le_trans (Nat.le_succ _) (divisibility_lower_bounds c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index a N d 0 Q).2.2.2.1
  have hcR : (c1 a N d : ℝ) * complexity_measure_root_height_bounds_3 G α β lam ≤
      ((D.combined_degree_bound_root_height_bounds_3 c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index a N d * (0 + Q + 1) : ℕ) : ℝ) * complexity_measure_root_height_bounds_3 G α β lam :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast pow_le_house_pow) (by linarith)
  rcases aeval_homogeneous_scaling_span_integrality_transcendence with h_j_bound_5 | ⟨index_type_b_index_type_construction, α₁, β₁, h_aux_5, m0, z, h_ring, h_nonvanishing_4, power_series_homogenized_eval, nonvanishing_persists, h_conjugation_transfer, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, preservation, h_preservation_2, hz, hlo, bound_monotone_exponent, hm0, norm_nonneg_z,
    height_zero_one_bound, hxz⟩
  · exfalso
    linarith
  have hΛ : 0 ≤ (c1 a N d : ℝ) * complexity_measure_root_height_bounds_3 G α β lam := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hL : 0 ≤ diophantine_approximation_height_bounds.ht t + c1 a N d * complexity_measure_root_height_bounds_3 G α β lam := by linarith
  obtain ⟨E₃, lie_adj_intertwining, obtain_e3_result, h_frobenius_result⟩ := h3 a N d F hd index_type_b_index_type_construction α₁ β₁ h_aux_5 _ hΛ h_ring h_nonvanishing_4 height_zero_one_bound power_series_homogenized_eval nonvanishing_persists h_conjugation_transfer nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have h_z_ne_zero_2 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ diophantine_approximation_height_bounds.ht t + c1 a N d * complexity_measure_root_height_bounds_3 G α β lam := by
    simpa [wt] using hz 0
  have log_house_bound_4 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ diophantine_approximation_height_bounds.ht t + c1 a N d * complexity_measure_root_height_bounds_3 G α β lam := by
    simpa [wt] using hz 2
  obtain ⟨E, h_e_eq_zero, h_e_exists, h_log_bound_5, h_trunc_error_bound⟩ := h5 a N d F hd index_type_b_index_type_construction m0 z E₃ _ _ hΛ hL lie_adj_intertwining h_ring power_series_homogenized_eval preservation h_z_ne_zero_2 log_house_bound_4 hm0 norm_nonneg_z height_zero_one_bound hxz
    (fun q => (h_preservation_2 q).2.2)
  obtain ⟨h_pos_2, -, image_bound_2, one_minus_eps_commutes_with_ad, g_nonzero_tau, h_entropy_bound_8, h_eps_prop, comm_cond, rank_subset_le, h_mem_12, term_erkdhj⟩ :=
    h4 a N d 0 Q hD.a1 hD.N2 moller_column_decomposition (complexity_measure_root_height_bounds_3 G α β lam) (diophantine_approximation_height_bounds.ht t) (negation_vector (Algebra.norm ℤ (z 0))) (negation_vector E) hX1 h_cell_property hlo bound_monotone_exponent
      (by linarith)
  have hm1 : (1 : ℝ) ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_left a d
    have := hD.a1
    exact_mod_cast (by omega : 1 ≤ 10 * max a d)
  have h_period_domain_exists : (J₀ : ℝ) ≤ ((10 * max a d : ℕ) : ℝ) * diophantine_approximation_height_bounds.ht t :=
    le_trans hJt (le_mul_of_one_le_left (le_trans (Nat.cast_nonneg J₀) hJt) hm1)
  generalize ((10 * max a d : ℕ) : ℝ) * diophantine_approximation_height_bounds.ht t = J at *
  generalize (diophantine_approximation_height_bounds.ht t + c1 a N d * complexity_measure_root_height_bounds_3 G α β lam) / J = τ at *
  refine ⟨J, index_type_b_index_type_construction, m0, z, τ, E, h_period_domain_exists, ?_, g_nonzero_tau, ?_, ?_, rank_subset_le, h_mem_12, h_e_eq_zero, term_erkdhj, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)) image_bound_2
  · intro l
    constructor
    · calc Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (diophantine_approximation_height_bounds.ht t + c1 a N d * complexity_measure_root_height_bounds_3 G α β lam) := hz l
        _ = _ := by linear_combination (-(wt a l)) * h_entropy_bound_8
    · fin_cases l <;> simp [wt] <;> linarith
  · intro i
    refine ⟨(h_preservation_2 i).1, fun m => ?_, (h_preservation_2 i).2.2⟩
    exact le_trans (mul_le_mul_of_nonneg_left ((h_preservation_2 i).2.1 m) (Nat.cast_nonneg Q)) one_minus_eps_commutes_with_ad
  · intro p _ σ h_mem_filter_snd hkp
    obtain ⟨h_first_2, h_sigma_prop_5, h_bound_30, hx', hm', h_alg_extension_eq⟩ := h_trunc_error_bound p σ h_mem_filter_snd
    have hp3 : ¬ (p : ℤ) ∣ E₃ := fun h => h_mem_filter_snd (dvd_trans h h_e_exists)
    exact ⟨_, _, _, h_first_2, h_frobenius_result p σ hp3 hkp, h_sigma_prop_5, h_bound_30, hx', hm', h_alg_extension_eq⟩

theorem auxiliary_prop_4_theorem : resultant_height_implication_chain := fun hs hq =>
  diagonalization_property (combined_function_satisfies_property (cr_satisfies_property hs) hq)
    (combined_satisfies_property (main_growth_bound_root_height_bounds_3 rank_preservation_via_bounded_house resultant_map_commutes_root_height_bounds_3 hs)
      (main_result_with_hypotheses_root_height_bounds_3 main_rank_conjecture_holds height_log_bound_holds_unconditionally rank_preservation_via_bounded_house irreducible_separability_statement_root_height_bounds_3_3 valuation_factor_preservation_result))
    (auxiliary_inequality_system_application _ _ _) (auxiliary_bound_under_height_hypotheses resultant_map_commutes_root_height_bounds_3 hs)

end bounded_height_framework.diophantine_height_bounds
