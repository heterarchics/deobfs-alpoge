module
public import Proofs.zmod_tuple_bijections
import Proofs.sieve_auxiliary_monotone
import Proofs.scale_param_reduction
import Proofs.bilinear_form_vanishing
import Proofs.independent_local_vanishing
import Proofs.extension_existence
import Proofs.locality_independence
import Proofs.entropy_cardinality_bound
import Proofs.outer_measure_bounds_2
import Proofs.vanishing_independence
import Proofs.sqrt_coefficient_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.main_inequality_bound_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem main_inequality_decay (hH : uniform_nonempty_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, pairwise_ord_bounded * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 →
    ∀ (X₀ : product_finite_type → lifted_state 𝓔 N) (D : product_finite_type → (is_norm_on_R2 κ m → ZMod N₁)), uniform_random_variable (fun o => (X₀ o, D o)) →
    ∀ u : w.A.M.F, u.step_mean = 0 → stabilizer_of_coloring X₀ u →
      inner_product_form ((project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y fun o => shift_modular (X₀ o) (D o)) u ≤
        zmod_equidistribution_main.sieve_decay_power sc 4 * norm_from_origin u := by
  obtain ⟨algebraic_height_bounds_3, cs, hS2⟩ := scale_param_reduction.main_distance_bound_scale_param_reduction hH
  obtain ⟨galois_orbit_finiteness_2, cf, zmod_two_2⟩ := bilinear_vanishing.filter_bilinear_form_vanishing hH
  obtain ⟨C_normalized, cm, hM⟩ := measure_cardinality_and_power_bounds.main_approximation_error_bound_measure_cardinality_and_power_bounds hH
  obtain ⟨low_rank_decomposition_circuit_complexity_encoding_3, tau_to_symplectic, hX⟩ := vanishing_independence.main_vanishing_and_independence hH
  obtain ⟨ce, hE⟩ := entropy_cardinality_bounds.main_entropy_bound_existence
  refine ⟨algebraic_height_bounds_3 + galois_orbit_finiteness_2 + C_normalized + low_rank_decomposition_circuit_complexity_encoding_3, cs + cf + cm + tau_to_symplectic + ce + 11, ?_⟩
  intro w sc g h_infimum_bound_2 ε Θ r κ m N valuation_bound_submodule_2 ϖ i₀ kl uniform_zero_bound hS 𝓔 hinj pairwise_ord_bounded h_in_field_range h_log_pow_eq Q h_log_height_nonneg_2 h_q_plus_one_bound card_lower_bound_5 J N₁ h_n1_nonneg_2 hN₁ hN₁' X₀ D
    hXD u hu0 hu
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  obtain ⟨B', h_cubic⟩ := extension_existence.entropy_dual_neg (Q := Q) X₀ D hXD
  obtain ⟨hUX, h_single_family, h_log_d_le_e, h_lam_ne_zero, h_single_family_2, hi₁, hi₂, hf₁, hf₂⟩ := independence_and_locality_preservation.sum_elim_family_construction X₀ D B' h_cubic
  have hQ' : ∀ c' : ℕ, c' ≤ cs + cf + cm + tau_to_symplectic + ce + 11 → ∀ i, pairwise_ord_bounded * sc.T ^ c' ≤ Q i :=
    fun c' hc' i => pow_le_of_le_pow sc (Nat.cast_nonneg _) hc' (h_q_plus_one_bound i)
  have h_indep_family_2 : ((galois_orbit_finiteness_2 : ℝ) / ε) ^ r * sc.T ^ cf ≤ N₁ := by
    have h1 := power_bound_monotone_sieve_constructions (C := algebraic_height_bounds_3 + galois_orbit_finiteness_2 + C_normalized + low_rank_decomposition_circuit_complexity_encoding_3) (C' := galois_orbit_finiteness_2) (c := cs + cf + cm + tau_to_symplectic + ce + 11)
      (c' := cf + 11) (r := r) sc hS.ε_pos (by omega) (by omega)
    have h2 := hS.n_at_least_eight
    set A : ℝ := ((galois_orbit_finiteness_2 : ℝ) / ε) ^ r * sc.T ^ cf with hA
    have h_poly_coeff_nonneg : 0 ≤ A := by
      have := hS.ε_pos
      positivity
    have e : ((galois_orbit_finiteness_2 : ℝ) / ε) ^ r * sc.T ^ (cf + 11) = A * sc.T ^ 10 * sc.T := by
      rw [hA]; ring
    rw [e] at h1
    have h3 : A * sc.T ^ 10 * sc.T ≤ 2 * N₁ * sc.T ^ 10 := by linarith
    have hp : 0 < sc.T ^ 10 := by positivity
    have h4 : (A * sc.T) * sc.T ^ 10 ≤ (2 * N₁) * sc.T ^ 10 := by linarith
    have h5 : A * sc.T ≤ 2 * N₁ := le_of_mul_le_mul_right h4 hp
    have h_n1_nonneg : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
    nlinarith
  have hst := hS2 w sc g (h_infimum_bound_2.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound (hS.mono (by omega) (by omega)) 𝓔 hinj pairwise_ord_bounded
    h_in_field_range h_log_pow_eq Q (hQ' cs (by omega)) card_lower_bound_5 J B' (fun o => shift_modular (X₀ o) (D o)) hUX
  have infimum_related_value := hM w sc g (h_infimum_bound_2.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound (hS.mono (by omega) (by omega)) 𝓔 hinj pairwise_ord_bounded
    h_in_field_range h_log_pow_eq Q (hQ' cm (by omega)) card_lower_bound_5 J N₁ hN₁ hN₁' X₀ D B' h_cubic
  have h_morphism_eval_4 := (zmod_two_2 w sc g (h_infimum_bound_2.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound (hS.mono (by omega) (by omega)) 𝓔 hinj
    pairwise_ord_bounded h_in_field_range h_log_pow_eq Q (hQ' cf (by omega)) card_lower_bound_5 J N₁ hN₁ h_indep_family_2 X₀ D B' h_cubic).1
  obtain ⟨hx0, h_alpha_coord_eq, hxF, rational_in_zmultiples_implies_zero, in_tsch_eval⟩ := hX w sc g (h_infimum_bound_2.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound
    (hS.mono (by omega) (by omega)) 𝓔 hinj pairwise_ord_bounded h_in_field_range h_log_pow_eq Q (hQ' tau_to_symplectic (by omega)) card_lower_bound_5 J N₁ hN₁ hN₁' X₀ D B' h_cubic
  obtain ⟨h_sigma_9, sum_nonneg_2⟩ := hE (algebraic_height_bounds_3 + galois_orbit_finiteness_2 + C_normalized + low_rank_decomposition_circuit_complexity_encoding_3) sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound (hS.mono le_rfl (by omega)) 𝓔 hinj pairwise_ord_bounded
    h_in_field_range h_log_pow_eq Q card_lower_bound_5
  have hd : dist (((project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y fun o => shift_modular (X₀ o) (D o)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') (((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y
            (fun o => zmod_shift_add (Q := fun α : is_norm_on_R2 κ m => Q α.2) (q := fun _ => N₁) (shift_by_integer_modulus 1 (B' o) (X₀ o)) (D o))) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ 2 * zmod_equidistribution_main.sieve_decay_power sc 2 := by
    have ht := dist_triangle (((project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y fun o => shift_modular (X₀ o) (D o)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
      ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => shift_by_integer_modulus 1 (B' o) (shift_modular (X₀ o) (D o))) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
      (((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y
            (fun o => zmod_shift_add (Q := fun α : is_norm_on_R2 κ m => Q α.2) (q := fun _ => N₁) (shift_by_integer_modulus 1 (B' o) (X₀ o)) (D o))) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
    have h1 : dist (((project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y fun o => shift_modular (X₀ o) (D o)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
      ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => shift_by_integer_modulus 1 (B' o) (shift_modular (X₀ o) (D o))) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ zmod_equidistribution_main.sieve_decay_power sc 2 := hst
    linarith
  have hΛ : (1 : ℝ) ≤ sc.T ^ (1 / 18 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have key := jacobian_chart_compatibility_lifting.independent_local_vanishing.main_distance_bound_independent_local_vanishing w.A h_single_family h_log_d_le_e h_lam_ne_zero h_single_family_2 hi₁ hi₂ hf₁ hf₂ (h_sigma_9 X₀ h_single_family) (sum_nonneg_2 B' h_lam_ne_zero)
    (sum_nonneg_2 _ h_single_family_2) hx0 h_alpha_coord_eq hxF rational_in_zmultiples_implies_zero in_tsch_eval (by linarith [sc9_nonneg sc 2]) (sc9_nonneg sc 1) hΛ hd h_morphism_eval_4 u hu0 hu
  exact key.trans (mul_le_mul_of_nonneg_right (sqrt_coefficient_bound.color_count sc h_infimum_bound_2.main_hypothesis_implies_conclusion_main_hypothesis_bundle) (norm_nonneg_normed_cone_structure_3 u))

end spectral_character_approximation.Filter.main_inequality_bound_2
