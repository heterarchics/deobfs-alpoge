module
public import Proofs.cone_max_gaussian_bounds
public import Proofs.cone_relation_decomposition
public import Proofs.cone_measure_decomposition
public import Proofs.cone_measure_decomposition_2
public import Proofs.cone_partition_approx
public import Proofs.cone_entropy_bound
public import Proofs.cone_variance_bounds
public import Proofs.cone_evaluation_bounds
public import Proofs.cone_measurable_integral
public import Proofs.p_adic_grid_approximation
public import Proofs.modular_pair_convolution
public import Proofs.kernel_equivariance_local
public import Proofs.measure_integrability_bounds
public import Proofs.integral_decomposition_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.approximation_error_and_energy_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : saturation_set → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : saturation_set → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : saturation_set → ZMod (p ^ n)}


def sum_range_truncated_energy (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, integral_single p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_defect_term N (a - c) m))

set_option maxHeartbeats 800000 in
theorem main_energy_inequality_approximation_error_and_energy_bounds (hW : prime_interval_and_condition_prop) (ha : ∀ w, decreasing_truncated_sequence_prop n (a w)) (hc : ∀ w, decreasing_truncated_sequence_prop n (c w))
    (hac : ∀ w m, ∀ μ ∈ support_interval p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ) (hk : 3 ≤ N.card)
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (boolean_component_weight : v ∉ N) (hF : cone_relation E₁ E₂ v L L') (t : ℝ≥0) {Δ' : Type} {Z' : saturation_set → Δ'}
    (hZ' : Indep L Z') :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ)
      (a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (γ : ℕ → ι → ℝ≥0) (φ : ℕ → ℝ → ℝ≥0),
      (∀ i, MeasurableSet (U i)) → Pairwise (Function.onFun Disjoint U) → (⋃ i, U i) = support_interval p →
      (∀ i, ∃ lo : ℝ, 0 < lo ∧ U i ⊆ Set.Icc lo ((1 + δ) * lo)) →
      (∀ w, decreasing_truncated_sequence_prop n (a' w) ∧ decreasing_truncated_sequence_prop n (c' w)) →
      (∀ w m, ∀ μ ∈ support_interval p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ) →
      (∀ w m, ∀ μ ∈ support_interval p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ) →
      (∀ m, n ≤ m → γ m = 0) → decreasing_truncated_sequence_prop n φ →
      (∀ m, ∀ μ ∈ support_interval p, (1 - 2 * (N.card : ℝ≥0)⁻¹) * cone_weighted_sum_def U γ m μ = cone_defect_term N (a' - c') m μ ∧
        cone_cumulative_sum_def n U γ φ m μ + (N.card : ℝ≥0)⁻¹ * cone_weighted_sum_def U γ m μ = cone_lower_bound_cone_evaluation_decomposition_2 N a' c' m μ) →
      t * lift_sum_formula p n (cone_lower_bound_cone_evaluation_decomposition_2 N a c) +
          ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_defect_term N (a - c) m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => min t μ.toNNReal) +
          N.card * t * fin_sum_inclusion (gamma_condition W (pair_height_add L Z')) y₀ - 3 * t * sum_range_truncated_energy p n N a c / (N.card - 2) - K * δ ≤
        ∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) *
            martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p v) (t • gamma_condition W (pair_height_add L Z')) (cone_normalized_average S n N (U q.2) q.1 E₁ E₂) +
          fin_sum_inclusion (t • gamma_condition W (pair_height_add L Z')) (cone_construction_cone_evaluation_decomposition_2 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) +
          fin_sum_inclusion (t • gamma_condition W (pair_height_add L Z')) ((N.card : ℝ≥0) • y₀) := by
  classical
  set k : ℝ := (N.card : ℝ) with k_def
  set Λ : ℝ := (inverse_measure_on_Ico p).real Set.univ with h_lambda_def
  set G : ℝ := sum_range_truncated_energy p n N a c with h_zero_2
  have k_at_least_three : (3 : ℝ) ≤ k := by rw [k_def]; exact_mod_cast hk
  have h_norm_nonzero : 0 ≤ Λ := measureReal_nonneg
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := t.2
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨10 * t * n * k * Λ + t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ), ?_⟩
  intro δ hδ hδ1 ι _ U a' c' γ φ h_chi_mul_2 pairwise_disjoint_x hUc h_uv_bound hst a_le_c nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation hγ hφ hrel
  have hUI : ∀ i, U i ⊆ support_interval p := fun i => hUc ▸ Set.subset_iUnion U i
  choose lo h_lo_nonneg_2 hlo using h_uv_bound
  have ha' : ∀ w, decreasing_truncated_sequence_prop n (a' w) := fun w => (hst w).1
  have hc' : ∀ w, decreasing_truncated_sequence_prop n (c' w) := fun w => (hst w).2
  set e : ℝ := k⁻¹ with euler_eval_def
  have he0 : 0 ≤ e := by positivity
  have h_div_le_2 : e * k = 1 := by rw [euler_eval_def]; field_simp
  have h_ratio_bound_4 : 3 * e ≤ 1 := by
    have : e * 3 ≤ e * k := mul_le_mul_of_nonneg_left k_at_least_three he0
    linarith
  have heR : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = e := by simp [euler_eval_def, k_def]
  have h2_applied : 2 * (N.card : ℝ≥0)⁻¹ ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; rw [← k_def, ← euler_eval_def]; linarith
  have hcR : ((1 - 2 * (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 - 2 * e := by
    rw [NNReal.coe_sub h2_applied]; push_cast; rw [← k_def, ← euler_eval_def]
  set hi : ι → ℝ := fun i => (1 + δ) * lo i with hi_def
  set ℓ : ι → ℝ := fun i => integral_single p (indicator_nnreal_module_map_teichmuller (U i)) with h_lift_sum
  set sc_inv_lam_pow_c : ι → ℝ := fun i => ((min t (hi i).toNNReal : ℝ≥0) : ℝ) with h_sc_inv_lam
  have nonneg_l : ∀ i, 0 ≤ ℓ i := fun i => integral_nonneg fun μ => NNReal.coe_nonneg _
  have hti : ∀ i, 0 ≤ sc_inv_lam_pow_c i ∧ sc_inv_lam_pow_c i ≤ t := fun i => ⟨NNReal.coe_nonneg _, by
    simp only [h_sc_inv_lam, NNReal.coe_min]; exact min_le_left _ _⟩
  have obtain_witness_2 : ∀ i, ∀ μ ∈ U i, μ ≤ hi i := fun i μ hμ => (hlo i hμ).2
  have h_ratio_nonneg : ∀ i, 0 ≤ hi i := fun i => by simp only [hi_def]; nlinarith [h_lo_nonneg_2 i]
  have hρ : ∀ i, 0 ≤ 1 - lo i / hi i ∧ 1 - lo i / hi i ≤ δ := fun i => by
    have hl := h_lo_nonneg_2 i
    have hq : lo i / hi i = 1 / (1 + δ) := by
      simp only [hi_def]; field_simp
    rw [hq]
    constructor
    · rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · have h1 : 1 - δ ≤ 1 / (1 + δ) := by rw [le_div_iff₀ (by linarith)]; nlinarith
      linarith
  set x : W.M.F := t • gamma_condition W (pair_height_add L Z') with h_x_def
  have h_finite_set_3 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (γ q.1 q.2 : ℝ) * (q.1 * t * ℓ q.2 + sc_inv_lam_pow_c q.2 * ℓ q.2 * (1 - 3 * e)) -
          (γ q.1 q.2 : ℝ) * (t * ℓ q.2 * (2 * n + 1) * δ) ≤
        (γ q.1 q.2 : ℝ) * martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p v) x (cone_normalized_average S n N (U q.2) q.1 E₁ E₂) := by
    intro q hq
    have hm : q.1 < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    have h := main_lower_bound_approximation_error_and_energy_bounds S (N := N) hW (h_chi_mul_2 q.2) (hUI q.2) (h_lo_nonneg_2 q.2) (h_ratio_nonneg q.2) (hlo q.2) hm hk hE boolean_component_weight hF t hZ'
    rw [← k_def, ← euler_eval_def] at h
    have h_diag_bound_2 : (0 : ℝ) ≤ γ q.1 q.2 := (γ q.1 q.2).2
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ h_diag_bound_2
    have hm' : (q.1 : ℝ) + 1 ≤ n := by exact_mod_cast hm
    have hb : sc_inv_lam_pow_c q.2 * ℓ q.2 * ((2 * q.1 + 1) * (1 - lo q.2 / hi q.2)) ≤ t * ℓ q.2 * (2 * n + 1) * δ := by
      have h1 : (2 * (q.1 : ℝ) + 1) * (1 - lo q.2 / hi q.2) ≤ (2 * n + 1) * δ :=
        mul_le_mul (by linarith) (hρ q.2).2 (hρ q.2).1 (by linarith)
      have h2 : 0 ≤ (2 * (q.1 : ℝ) + 1) * (1 - lo q.2 / hi q.2) := mul_nonneg (by positivity) (hρ q.2).1
      calc sc_inv_lam_pow_c q.2 * ℓ q.2 * ((2 * q.1 + 1) * (1 - lo q.2 / hi q.2))
          ≤ t * ℓ q.2 * ((2 * q.1 + 1) * (1 - lo q.2 / hi q.2)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hti q.2).2 (nonneg_l q.2)) h2
        _ ≤ t * ℓ q.2 * ((2 * n + 1) * δ) := mul_le_mul_of_nonneg_left h1 (mul_nonneg height_of_finite_family_nonneg (nonneg_l q.2))
        _ = t * ℓ q.2 * (2 * n + 1) * δ := by ring
    simp only [h_lift_sum, h_sc_inv_lam] at h hb ⊢
    linarith
  have h_extra_19 := Finset.sum_le_sum h_finite_set_3
  rw [Finset.sum_sub_distrib] at h_extra_19
  set Q := Finset.range n ×ˢ (Finset.univ : Finset ι) with hQ
  set theta_function_properties_trace_identities_and_valuation_bounds : ℝ := ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * (q.1 * ℓ q.2) with cost_eq
  set S0 : ℝ := ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * ℓ q.2 with s0_def
  set St : ℝ := ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * sc_inv_lam_pow_c q.2 * ℓ q.2 with h_st_def
  have hP1 : ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * (q.1 * t * ℓ q.2 + sc_inv_lam_pow_c q.2 * ℓ q.2 * (1 - 3 * e)) =
      t * theta_function_properties_trace_identities_and_valuation_bounds + (1 - 3 * e) * St := by
    rw [cost_eq, h_st_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hP2 : ∑ q ∈ Q, (γ q.1 q.2 : ℝ) * (t * ℓ q.2 * (2 * n + 1) * δ) = t * (2 * n + 1) * δ * S0 := by
    rw [s0_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [hP1, hP2] at h_extra_19
  have h_exists_polynomial : 0 ≤ S0 := Finset.sum_nonneg fun q _ => mul_nonneg (γ q.1 q.2).2 (nonneg_l q.2)
  have h_st_le_t_s0 : St ≤ t * S0 := by
    rw [h_st_def, s0_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => by
      have h1 := mul_le_mul_of_nonneg_right (hti q.2).2 (nonneg_l q.2)
      have h_diag_bound_2 : (0 : ℝ) ≤ γ q.1 q.2 := (γ q.1 q.2).2
      have h2 := mul_le_mul_of_nonneg_left h1 h_diag_bound_2
      linarith
  have hτ : ∀ m, integral_single p (cone_weighted_sum_def U γ m) = ∑ i, (γ m i : ℝ) * ℓ i := fun m => (integrability_and_integral_formula_approximation_error_and_energy_bounds hW h_chi_mul_2 hUI γ m).2
  have local_smoothness : ∑ m ∈ Finset.range n, (m : ℝ) * integral_single p (cone_weighted_sum_def U γ m) = theta_function_properties_trace_identities_and_valuation_bounds := by
    rw [cost_eq, hQ, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hτ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h_eq_2 : ∑ m ∈ Finset.range n, integral_single p (cone_weighted_sum_def U γ m) = S0 := by
    rw [s0_def, hQ, Finset.sum_product]
    exact Finset.sum_congr rfl fun m _ => hτ m
  have top_val_exp_bound : lift_sum_formula p n (cone_lower_bound_cone_evaluation_decomposition_2 N a' c') = lift_sum_formula p n φ + theta_function_properties_trace_identities_and_valuation_bounds + e * S0 := by
    rw [integral_decomposition_with_error hW h_chi_mul_2 hUI γ hφ ((N.card : ℝ≥0)⁻¹) (C := cone_lower_bound_cone_evaluation_decomposition_2 N a' c') fun m μ hμ => (hrel m μ hμ).2, heR]
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, local_smoothness, h_eq_2]
    ring
  have hG' : sum_range_truncated_energy p n N a' c' = (1 - 2 * e) * S0 := by
    unfold sum_range_truncated_energy
    rw [← h_eq_2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_scaling_by_constant hUI γ m _ fun μ hμ => (hrel m μ hμ).1, hcR]
  have h_sum_teichmuller_bound : ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_defect_term N (a' - c') m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => min t μ.toNNReal) ≤
      (1 - 2 * e) * St := by
    rw [h_st_def, hQ, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have h := truncated_integral_bound_approximation_error_and_energy_bounds hW h_chi_mul_2 hUI γ m _ (fun μ hμ => (hrel m μ hμ).1) t obtain_witness_2
    rw [hcR] at h
    exact h
  set D' : ℝ := n * (k * (2 * δ)) * Λ with hd'_def
  have hD0 : 0 ≤ k * (2 * δ) := by positivity
  have top_val_eq_2 : lift_sum_formula p n (cone_lower_bound_cone_evaluation_decomposition_2 N a c) ≤ lift_sum_formula p n (cone_lower_bound_cone_evaluation_decomposition_2 N a' c') + D' := by
    have eval2_homogeneous_scaling_compatible_embedding_lifting : ∑ _j ∈ Finset.range n, k * (2 * δ) * Λ = D' := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hd'_def]; ring
    unfold additive_combinatorics_sieve.Cone.lift_sum_formula
    rw [← eval2_homogeneous_scaling_compatible_embedding_lifting, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨hm1, C1, spectrum_map_comp_3⟩ := measurable_and_uniformly_bounded_integral (N := N) ha hc j
    obtain ⟨exponential_inverse_for_level_two, main_rank_bound, implication_chain_4⟩ := measurable_and_uniformly_bounded_integral (N := N) ha' hc' j
    refine sum_bound_by_log hm1 exponential_inverse_for_level_two spectrum_map_comp_3 implication_chain_4 hD0 fun μ hμ => ?_
    have := combined_aggregated_difference_bounded (N := N) j μ fun w => nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation w j μ hμ
    rw [← k_def] at this
    linarith [le_abs_self ((cone_lower_bound_cone_evaluation_decomposition_2 N a c j μ : ℝ) - cone_lower_bound_cone_evaluation_decomposition_2 N a' c' j μ)]
  have hgm : ∀ (a₁ c₁ : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0), (∀ w, decreasing_truncated_sequence_prop n (a₁ w)) → (∀ w, decreasing_truncated_sequence_prop n (c₁ w)) →
      ∀ m, Measurable (cone_defect_term N (a₁ - c₁) m) := fun a₁ c₁ h1 h2 m =>
    measurable_aggregated_function m fun w => ((h1 w).1 m).sub ((h2 w).1 m)
  have h_sum_le_2 : ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_defect_term N (a - c) m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => min t μ.toNNReal) ≤
      ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_defect_term N (a' - c') m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p fun μ => min t μ.toNNReal) +
        D' * t := by
    have eval2_homogeneous_scaling_compatible_embedding_lifting : ∑ _j ∈ Finset.range n, k * (2 * δ) * t * Λ = D' * t := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hd'_def]; ring
    rw [← eval2_homogeneous_scaling_compatible_embedding_lifting, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    have h := entropy_bound_by_log (hgm a c ha hc m) (hgm a' c' ha' hc' m) (fun μ hμ => aggregated_function_bounded (N := N) hW _ m hμ)
      (fun μ hμ => aggregated_function_bounded (N := N) hW _ m hμ) hD0 (fun μ hμ => by
        have := aggregated_difference_bounded (N := N) m μ fun w => nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation w m μ hμ
        rw [← k_def] at this
        linarith [le_abs_self ((cone_defect_term N (a - c) m μ : ℝ) - cone_defect_term N (a' - c') m μ)]) t
    exact h
  have sum_truncated_energy_bound : sum_range_truncated_energy p n N a' c' ≤ G + D' := by
    rw [h_zero_2]
    have eval2_homogeneous_scaling_compatible_embedding_lifting : ∑ _j ∈ Finset.range n, k * (2 * δ) * Λ = D' := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hd'_def]; ring
    unfold sum_range_truncated_energy
    rw [← eval2_homogeneous_scaling_compatible_embedding_lifting, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    refine sum_bound_by_log (hgm a' c' ha' hc' m) (hgm a c ha hc m) (fun μ hμ => aggregated_function_bounded (N := N) hW _ m hμ)
      (fun μ hμ => aggregated_function_bounded (N := N) hW _ m hμ) hD0 fun μ hμ => ?_
    have := aggregated_difference_bounded (N := N) m μ fun w => nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation w m μ hμ
    rw [← k_def] at this
    linarith [neg_abs_le ((cone_defect_term N (a - c) m μ : ℝ) - cone_defect_term N (a' - c') m μ)]
  have h_phi_coeff_eq := scaled_weight_upper_bound S hφ hE hF t hZ'
  have hy : fin_sum_inclusion x ((N.card : ℝ≥0) • y₀) = k * t * fin_sum_inclusion (gamma_condition W (pair_height_add L Z')) y₀ := by
    rw [h_x_def, bracket_group_invariant, NNReal.coe_natCast, ← k_def]; ring
  have transfer_prop_a : 1 ≤ k - 2 := by linarith
  have e2_intertwining : 1 - 2 * e = e * (k - 2) := by linarith [h_div_le_2]
  have z_sub_x_ne_zero : 3 * t * sum_range_truncated_energy p n N a' c' / (k - 2) = 3 * t * e * S0 := by
    rw [hG', e2_intertwining]; field_simp
  have eval_homogeneous_division_equivalence : 3 * t * sum_range_truncated_energy p n N a' c' / (k - 2) ≤ 3 * t * G / (k - 2) + 3 * t * D' := by
    have e1 : 3 * t * sum_range_truncated_energy p n N a' c' / (k - 2) - 3 * t * G / (k - 2) =
        3 * t * (sum_range_truncated_energy p n N a' c' - G) / (k - 2) := by ring
    have e2 : 3 * t * (sum_range_truncated_energy p n N a' c' - G) / (k - 2) ≤ 3 * t * D' / (k - 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [sum_truncated_energy_bound]) (by positivity : (0 : ℝ) ≤ 3 * t))
        (by linarith)
    have g_inverse_lipschitz : 3 * t * D' / (k - 2) ≤ 3 * t * D' := div_le_self (by positivity) transfer_prop_a
    linarith
  have h_s0_bound : S0 ≤ 3 * (G + 2 * k * n * Λ) := by
    have h1 : (1 - 2 * e) * S0 ≤ G + D' := hG' ▸ sum_truncated_energy_bound
    have h2 : D' ≤ 2 * k * n * Λ := by
      rw [hd'_def]
      have : n * (k * (2 * δ)) * Λ = 2 * k * n * Λ * δ := by ring
      rw [this]
      have h0 : 0 ≤ 2 * k * n * Λ := by positivity
      have := mul_le_mul_of_nonneg_left hδ1 h0
      linarith
    have h3 : S0 ≤ 3 * ((1 - 2 * e) * S0) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * (1 - 2 * e) - 1) h_exists_polynomial
      linarith
    linarith
  have d_prime_eq : D' = 2 * n * k * Λ * δ := by rw [hd'_def]; ring
  have nonlattice_tuple_shift : t * (2 * n + 1) * δ * S0 ≤ t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ) * δ := by
    have h0 : 0 ≤ t * (2 * n + 1) * δ := by positivity
    calc t * (2 * n + 1) * δ * S0 ≤ t * (2 * n + 1) * δ * (3 * (G + 2 * k * n * Λ)) :=
          mul_le_mul_of_nonneg_left h_s0_bound h0
      _ = t * (2 * n + 1) * 3 * (G + 2 * k * n * Λ) * δ := by ring
  have h_minkowski_growth : t * D' + D' * t + 3 * t * D' ≤ 10 * t * n * k * Λ * δ :=
    le_of_eq (by rw [d_prime_eq]; ring)
  have nonneg_t_e_s0 : 0 ≤ t * e * S0 := by positivity
  have h_scaled_bound_7 : e * St ≤ t * e * S0 := by
    have := mul_le_mul_of_nonneg_left h_st_le_t_s0 he0
    linarith
  have hA1 : t * lift_sum_formula p n (cone_lower_bound_cone_evaluation_decomposition_2 N a c) ≤ t * (lift_sum_formula p n φ + theta_function_properties_trace_identities_and_valuation_bounds + e * S0 + D') :=
    mul_le_mul_of_nonneg_left (by linarith [top_val_eq_2, top_val_exp_bound]) height_of_finite_family_nonneg
  rw [← h_x_def] at h_phi_coeff_eq
  linarith [h_extra_19, h_phi_coeff_eq, hy, h_sum_le_2, h_sum_teichmuller_bound, eval_homogeneous_division_equivalence, z_sub_x_ne_zero, nonlattice_tuple_shift, h_minkowski_growth, h_scaled_bound_7, nonneg_t_e_s0, hA1]


end additive_combinatorics_sieve.approximation_error_and_energy_bounds
