module

public import Proofs.sieve_hypothesis_bundle
public import Proofs.locality_smoothed_measure
public import Proofs.zmod_sieve_equidistribution
public import Proofs.uniform_independence_norm
public import Proofs.counting_lower_bound
public import Proofs.norm_associativity_bounds
public import Proofs.equidistribution_scalar_mult
public import Proofs.sieve_equidistribution_estimate

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

def main_variance_bound_statement : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_real_value US zc : ℝ} {q_one_2 Q₂ Q q₁ select_dimension : ℕ} [NeZero q_one_2] [NeZero Q₂] [NeZero Q] [NeZero q₁] [NeZero select_dimension],
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q₂ ≤ q_one_2 → h_real_value ≤ Real.log q_one_2 → Real.log q_one_2 + 10 * Real.log sc.T ≤ US →
    Real.log Q ≤ US → zc ≤ Real.log q₁ → Real.log q₁ ≤ z →
    ∀ J₂ : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc q_one_2 ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η),
      ∀ ζ : ∀ x : integral_section_main Φ β r, structure_with_cell_distance_bound w sc q₁ ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η), (∀ x, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ x)) →
        ∀ (v : Fin 3) (A : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂) (B' : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q)
          (Z : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension), uniform_random_variable (fun o => (A o, (B' o, Z o))) →
          norm_from_origin ((half_sum_def (some (three_point_finset v)) Q₂ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J₂ x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y A) ^ 2 ≤ C * sc.T ^ (1 / 1000 : ℝ) * (Fintype.card (integral_section_main Φ β r) : ℝ) ∧
            norm_from_origin ((half_sum_def (some (three_point_finset v)) select_dimension (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction)).Y Z) ^ 2 ≤ C * sc.T ^ (1 / 1000 : ℝ) * (Fintype.card (integral_section_main Φ β r) : ℝ) ∧
            norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ^ 2 ≤ C * sc.T ^ (1 / 1000 : ℝ) * (Fintype.card (integral_section_main Φ β r) : ℝ)

namespace norm_and_weighted_sum_bounds

theorem sum_bound_by_theta_times_card {c : ℕ} {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {k₀ : ℤ} {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure : ℕ} [NeZero integral_fixed_point_structure]
    (hR : main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0)
    (J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η)) :
    (∑ x : integral_section_main Φ β r, weighted_integral_sum_additive_combinatorics_sieve sc.n ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η) ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η)) ≤
      Θ * (Fintype.card (integral_section_main Φ β r) : ℝ) := by
  obtain ⟨X, Y, hXY, -⟩ := additive_combinatorics_sieve.mod_p_independence_counting.exists_pair_loc_and_nondeg integral_fixed_point_structure integral_fixed_point_structure
  have hX : uniform_random_variable X := entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.fst_2 hXY
  calc (∑ x : integral_section_main Φ β r, weighted_integral_sum_additive_combinatorics_sieve sc.n ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η) ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η))
        ≤ ∑ _x : integral_section_main Φ β r, Θ :=
        Finset.sum_le_sum fun x _ => (spectral_character_approximation.zmod_equidistribution_main.norm_associativity_integrability.log_bound_norm_associativity_integrability (J x) hX).trans hR.env.h_log_bound_137
    _ = Θ * (Fintype.card (integral_section_main Φ β r) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl


theorem norm_smul_homogeneous_norm_and_weighted_sum_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] (c : ℝ≥0) (y : approximation_data_field_sieve_construction w Γ) :
    y_common_value (approximation_data_field_sieve_construction.smul c y) = c * y_common_value y := by
  unfold y_common_value
  split_ifs with h
  · exact norm_smul_nnreal _ _
  · simp

theorem norm_nonneg_norm_and_weighted_sum_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] (y : approximation_data_field_sieve_construction w Γ) : 0 ≤ y_common_value y := by
  unfold y_common_value
  split_ifs
  · exact norm_nonneg_normed_cone_structure_3 _
  · exact le_refl _

theorem projection_norm_decreases {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {q select_dimension : ℕ} [NeZero q]
    [NeZero select_dimension] (v : Fin 3) (P : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => q)) :
    y_common_value (half_sum_def (β := β) (some (three_point_finset v)) select_dimension P) ≤ y_common_value P := by
  unfold half_sum_def
  rw [norm_smul_homogeneous_norm_and_weighted_sum_bounds]
  have h1 := sieve_equidistribution.transform_does_not_increase_complexity (q' := fun _ : integral_section_main Φ β r => select_dimension) (some (three_point_finset v)) (2 * r : ℝ≥0)
    (approximation_data_field_sieve_construction.smul (total_step_count β r : ℝ≥0) P)
  rw [norm_smul_homogeneous_norm_and_weighted_sum_bounds] at h1
  by_cases hρ : (total_step_count β r : ℝ≥0) = 0
  · rw [hρ, inv_zero, NNReal.coe_zero, zero_mul]
    exact norm_nonneg_norm_and_weighted_sum_bounds _
  · calc ((total_step_count β r : ℝ≥0)⁻¹ : ℝ≥0) * y_common_value _ ≤ ((total_step_count β r : ℝ≥0)⁻¹ : ℝ≥0) * ((total_step_count β r : ℝ≥0) * y_common_value P) :=
          mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)
      _ = y_common_value P := by
          rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]

theorem tensor_norm_squared_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ x, NeZero (q x)]
    (F : ∀ x, approximation_data_field_sieve_construction w (ZMod (q x))) (b : σ → ℝ) (corollary_Q : ∀ x, 0 ≤ b x)
    (hb : ∀ x (X : product_finite_type → ZMod (q x)), uniform_random_variable X → norm_from_origin ((F x).Y X) ^ 2 ≤ b x) :
    y_common_value (approximation_data_field_sieve_construction.iInf_mem_x F) ^ 2 ≤ ∑ x, b x := by
  have r_nonneg : 0 ≤ ∑ x, b x := Finset.sum_nonneg fun x _ => corollary_Q x
  unfold y_common_value
  split_ifs with h
  · obtain ⟨hU, hI⟩ := (indep_pi_iff (E := fun x o => h.choose o x)).mp h.choose_spec
    have hx : ∀ x, ((F x).Y fun o => h.choose o x).step_mean = 0 ∧ stabilizer_of_coloring (fun o => h.choose o x) ((F x).Y fun o => h.choose o x) :=
      fun x => ⟨(F x).mean _ (hU x), (F x).fix _ (hU x)⟩
    obtain ⟨-, hn, -⟩ := block_2 hI hx hx
    show norm_from_origin (span_of_finset_pairwise Finset.univ fun x => (F x).Y fun o => h.choose o x) ^ 2 ≤ _
    rw [hn]
    exact Finset.sum_le_sum fun x _ => hb x _ (hU x)
  · simpa using r_nonneg

theorem root_bound_from_power_norm_and_weighted_sum_bounds {Θ T : ℝ} {c : ℕ} (hT : 1 ≤ T) (hc : 1000 ≤ c) (hΘ : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 1000 : ℝ) := by
  rcases le_or_gt Θ 1 with h1 | h1
  · exact h1.trans (Real.one_le_rpow hT (by norm_num))
  · have h_finrank_bound_4 : Θ ^ (1000 : ℕ) ≤ T := (pow_le_pow_right₀ h1.le hc).trans hΘ
    have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
    calc Θ = (Θ ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h_cast_nonneg_4]
          norm_num
      _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h_finrank_bound_4 (by norm_num)

theorem nonneg_norm_and_weighted_sum_bounds (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ weighted_integral_sum_additive_combinatorics_sieve n a b := by
  unfold weighted_integral_sum_additive_combinatorics_sieve
  exact Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
    div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)

end norm_and_weighted_sum_bounds

open norm_and_weighted_sum_bounds in
theorem round_gamma_bounds : main_variance_bound_statement := by
  refine ⟨1000, 101, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc q_one_2 Q₂ Q q₁ select_dimension _ _ _ _ _ hN hR bounded_section_degree l_ne_one linear_le_tower h_witness_37 log_4_le_3 h_norm_bound_22
    J₂ ζ hζ v A B' Z hU
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have hΘ : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := root_bound_from_power_norm_and_weighted_sum_bounds analytic_approx (le_refl _) hR.env.theta_power_bound_5
  have hu1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow analytic_approx (by norm_num)
  set M : ℝ := (Fintype.card (integral_section_main Φ β r) : ℝ) with h_m_def_2
  have omega1_relation : 0 ≤ M := Nat.cast_nonneg _
  have gram_det_result := sum_bound_by_theta_times_card hR J₂
  obtain ⟨hA, h_omega_bound_2, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  obtain ⟨hB', one_point_weighted_sum_probabilistic_independence_bounds, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_omega_bound_2
  have h_ramification_tower : sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ 1000)⁻¹ := hR.env.linear_log_cubic_bound
    have h2 : (sc.T ^ 1000)⁻¹ ≤ sc.T⁻¹ :=
      inv_anti₀ valuation_subring_integral (le_self_pow₀ analytic_approx (by norm_num))
    have h3 : sc.e * sc.T ≤ sc.T⁻¹ * sc.T := mul_le_mul_of_nonneg_right (h1.trans h2) valuation_subring_integral.le
    rwa [inv_mul_cancel₀ valuation_subring_integral.ne'] at h3
  have he0 : 0 ≤ sc.e := sc.chain_edge_lengths_positive.le
  set G := ∑ x : integral_section_main Φ β r, weighted_integral_sum_additive_combinatorics_sieve sc.n ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η)
    ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η) with h_iterative_join_3
  have height_sum_bound_6 : ∀ t : ℝ, ∑ x : integral_section_main Φ β r, (weighted_integral_sum_additive_combinatorics_sieve sc.n ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η)
      ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η) + t) = G + M * t := by
    intro t
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_theta_m_bound : Θ * M ≤ sc.T ^ (1 / 1000 : ℝ) * M := mul_le_mul_of_nonneg_right hΘ omega1_relation
  refine ⟨?_, ?_, ?_⟩
  · rw [← y_common_value_witness _ A hA]
    refine le_trans (pow_le_pow_left₀ (norm_nonneg_norm_and_weighted_sum_bounds _) (projection_norm_decreases v _) 2) ?_
    refine le_trans (tensor_norm_squared_bound (fun x => (J₂ x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
      (fun x => weighted_integral_sum_additive_combinatorics_sieve sc.n ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η) ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η) +
        100 * sc.e * sc.T) (fun x => add_nonneg (nonneg_norm_and_weighted_sum_bounds _ _ _) (by positivity))
      (fun x X hX => sub_le_iff_le_add'.1 (abs_le.1 ((J₂ x).squared_norm_approx_error_bound w hX)).2)) ?_
    rw [height_sum_bound_6]
    nlinarith
  · rw [← y_common_value_witness _ Z one_point_weighted_sum_probabilistic_independence_bounds]
    refine le_trans (pow_le_pow_left₀ (norm_nonneg_norm_and_weighted_sum_bounds _) (projection_norm_decreases v _) 2) ?_
    refine le_trans (tensor_norm_squared_bound (fun x => (ζ x).toapproximation_data_field_sieve_construction)
      (fun x => weighted_integral_sum_additive_combinatorics_sieve sc.n ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η) ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η) +
        1 / sc.T) (fun x => add_nonneg (nonneg_norm_and_weighted_sum_bounds _ _ _) (by positivity))
      (fun x X hX => sub_le_iff_le_add'.1 (abs_le.1 ((hζ x).sq_norm_eq_integral_sq _ hX)).2)) ?_
    rw [height_sum_bound_6]
    have h_one_in_sup : 1 / sc.T ≤ 1 := by rw [div_le_one valuation_subring_integral]; exact analytic_approx
    nlinarith
  · have h1 := norm_sq_W_eq_H (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hB'.1
    rw [uniform_random_variable.H hB', Fintype.card_pi] at h1
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ] at h1
    rw [Nat.cast_pow, Real.log_pow] at h1
    rw [h1]
    have hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := h_witness_37.trans hR.us_le_sc_bound
    have h2 : (Fintype.card (integral_section_main Φ β r) : ℝ) * Real.log Q ≤ M * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left hQ omega1_relation
    nlinarith

end spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds
