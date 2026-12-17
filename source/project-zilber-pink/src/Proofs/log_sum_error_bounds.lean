module
public import Proofs.local_weight_approximation
public import Proofs.foldr_filter_sum_bounds
public import Proofs.cone_norm_identity
public import Proofs.galois_approximation_bound_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.approximation_error_and_lift
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

private theorem log_bound_coefficient {sc : sieve_parameter_context} {ν : Type} {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (restrict_theta_to_j : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ restrict_theta_to_j, a i = 0)
    (J : ∀ i : restrict_theta_to_j, w.field_sieve_data sc i.1.2 (algebraic_closure_Q_in_C i.1.1) (a i.1)) {P : Nat.Primes} (h_weighted_homog_sum : P ∈ sc.ω.S) (γ : ν)
    (τ' : L ≃ₐ[ℚ] L) : weighted_integral_sum_additive_combinatorics_sieve sc.n (a (γ, τ')) (a (γ, τ')) ≤ sc.n * Real.log sc.Y := by
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.prime_lower_bound_2 P h_weighted_homog_sum
  have h_r_bound_le_qy : 1 ≤ sc.Y := by linarith [(sc.scaled_component_has P h_weighted_homog_sum).2]
  by_cases h : (γ, τ') ∈ restrict_theta_to_j
  · have Ji := J ⟨(γ, τ'), h⟩
    have hs : ∀ m μ, a (γ, τ') m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h' =>
      ⟨(Ji.supp m μ h').1, by linarith [(Ji.supp m μ h').2, (sc.scaled_component_has P h_weighted_homog_sum).1, (sc.scaled_component_has P h_weighted_homog_sum).2]⟩
    exact self_bound_by_log Ji.iterative_join.1 Ji.le_one h_r_bound_le_qy hs
  · rw [ha0 _ h]
    have : weighted_integral_sum_additive_combinatorics_sieve sc.n (0 : ℕ → ℝ → ℝ≥0) 0 = 0 := by simp [weighted_integral_sum_additive_combinatorics_sieve]
    rw [this]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h_r_bound_le_qy)

theorem approximation_error_bound_approximation_error_and_lift {sc : sieve_parameter_context} {ν : Type} {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (restrict_theta_to_j : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ restrict_theta_to_j, a i = 0)
    (J : ∀ i : restrict_theta_to_j, w.field_sieve_data sc i.1.2 (algebraic_closure_Q_in_C i.1.1) (a i.1)) (hc : w.supported_by_K_only ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} (hX : proper_analytic_action_data X) :
    |p_adic_norm_formula (w.truncated_sum_operator restrict_theta_to_j J γ X) ^ 2 - main_construction_data_additive_combinatorics_sieve.sum_local_weights_squared sc a γ| ≤ o := by
  classical
  obtain ⟨P, h_weighted_homog_sum, s, hs, E, hE, hd⟩ := galois_approximation_and_cone_norm.approximate_sum_over_galois_decomposition w restrict_theta_to_j ha0 J hc γ hX
  have h7 := sc.ω.prime_lower_bound_2 P h_weighted_homog_sum
  have hlo : sc.lo ≤ (P : ℝ) := (sc.scaled_component_has P h_weighted_homog_sum).1
  have left_kernel_of_one_minus_eps : ∀ τ' ∈ s, (γ, τ') ∈ restrict_theta_to_j := fun τ' h => (hs τ').1 h
  have hcone := galois_approximation_and_cone_norm.cone_squared_norm_identity_galois_approximation_and_cone_norm w P h7 s (a := fun τ' => a (γ, τ'))
    (fun τ' h => (J ⟨(γ, τ'), left_kernel_of_one_minus_eps τ' h⟩).iterative_join) hE
  have weighted_monomial_function : main_construction_data_additive_combinatorics_sieve.sum_local_weights_squared sc a γ = ∑ τ' ∈ s, weighted_integral_sum_additive_combinatorics_sieve sc.n (a (γ, τ')) (a (γ, τ')) := by
    unfold main_construction_data_additive_combinatorics_sieve.sum_local_weights_squared
    refine (Finset.sum_subset (Finset.subset_univ s) fun τ' _ h => ?_).symm
    rw [ha0 _ fun h' => h ((hs τ').2 h')]
    simp [weighted_integral_sum_additive_combinatorics_sieve]
  have norm_inv_two_complex_le_one : p_adic_norm_formula (span_of_finset_pairwise s fun τ' => w.omega_is_good.span_membership_set P sc.n (a (γ, τ')) (E τ')) ^ 2 = main_construction_data_additive_combinatorics_sieve.sum_local_weights_squared sc a γ := by
    rw [hcone, weighted_monomial_function]
    refine Finset.sum_congr rfl fun τ' h => ?_
    have Ji := J ⟨(γ, τ'), left_kernel_of_one_minus_eps τ' h⟩
    exact cone_eq w.implies_cohomological_bound_hypotheses_3 hlo Ji.supp Ji.supp
  set c := p_adic_norm_formula (span_of_finset_pairwise s fun τ' => w.omega_is_good.span_membership_set P sc.n (a (γ, τ')) (E τ')) with h_c_def_4
  set x := p_adic_norm_formula (w.truncated_sum_operator restrict_theta_to_j J γ X)
  set D : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with hD
  have hD1 : 1 ≤ D := by
    rw [hD]; exact_mod_cast Fintype.card_pos
  have hT := sc.sc_T_lower_bound
  have he := sc.chain_edge_lengths_positive
  have h_ramification_tower : sc.e * sc.T ≤ 1 := by
    have := mul_le_mul_of_nonneg_right sc.degree_bound_under_map_over_morphism (by linarith : (0 : ℝ) ≤ sc.T)
    rwa [div_mul_cancel₀ 1 (by linarith : sc.T ≠ 0)] at this
  have h_cutoff_estimate : main_construction_data_additive_combinatorics_sieve.sum_local_weights_squared sc a γ ≤ D * sc.T := by
    unfold main_construction_data_additive_combinatorics_sieve.sum_local_weights_squared
    calc ∑ τ', weighted_integral_sum_additive_combinatorics_sieve sc.n (a (γ, τ')) (a (γ, τ')) ≤ ∑ h_sum_lt_one : L ≃ₐ[ℚ] L, sc.T :=
          Finset.sum_le_sum fun τ' _ => (log_bound_coefficient w restrict_theta_to_j ha0 J h_weighted_homog_sum γ τ').trans sc.log_bound_13
      _ = D * sc.T := by simp [hD]
  have hc0 : 0 ≤ c := norm_nonneg_normed_cone_structure_3 _
  have c_le_d_times_sc : c ≤ D * sc.T := by
    have h1 : 1 ≤ D * sc.T := by nlinarith
    nlinarith [norm_inv_two_complex_le_one, h_cutoff_estimate]
  have hx0 : 0 ≤ x := norm_nonneg_normed_cone_structure_3 _
  set δ := 100 * D * sc.e * sc.T with hδ
  have h_delta_nonneg_3 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 100 * D := by
    rw [hδ, mul_assoc (100 * D)]; nlinarith
  have hxc : x ≤ c + δ := by linarith [(abs_le.1 hd).2]
  have hsq : |x ^ 2 - c ^ 2| ≤ δ * (2 * c + δ) := by
    rw [show x ^ 2 - c ^ 2 = (x - c) * (x + c) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ x + c)]
    exact mul_le_mul hd (by linarith) (by linarith) h_delta_nonneg_3
  rw [← norm_inv_two_complex_le_one]
  refine hsq.trans ?_
  have hk : 0 ≤ D ^ 2 * sc.e * sc.T := by positivity
  calc δ * (2 * c + δ) ≤ δ * (2 * (D * sc.T) + 100 * D) := by gcongr
    _ = 200 * (D ^ 2 * sc.e * sc.T ^ 2) + 10000 * (D ^ 2 * sc.e * sc.T) := by rw [hδ]; ring
    _ ≤ 1000 * D ^ 2 * sc.e * sc.T ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hT hk]
    _ ≤ o := ho

theorem squared_sum_upper_bound {sc : sieve_parameter_context} {ν : Type} {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (restrict_theta_to_j : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ restrict_theta_to_j, a i = 0)
    (J : ∀ i : restrict_theta_to_j, w.field_sieve_data sc i.1.2 (algebraic_closure_Q_in_C i.1.1) (a i.1)) (hc : w.supported_by_K_only ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} (hX : proper_analytic_action_data X) (h_eq_image : o ≤ 1) :
    p_adic_norm_formula (w.truncated_sum_operator restrict_theta_to_j J γ X) ^ 2 ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 := by
  classical
  obtain ⟨P, h_weighted_homog_sum, -⟩ := galois_approximation_and_cone_norm.approximate_sum_over_galois_decomposition w restrict_theta_to_j ha0 J hc γ hX
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.prime_lower_bound_2 P h_weighted_homog_sum
  have h_r_bound_le_qy : 1 ≤ sc.Y := by linarith [(sc.scaled_component_has P h_weighted_homog_sum).2]
  have hg := approximation_error_bound_approximation_error_and_lift w restrict_theta_to_j ha0 J hc ho γ hX
  have hk : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, w.card_D_eq_finrank]
  have from_membership : (1 : ℝ) ≤ Fintype.card w.D := by
    rw [← hk]; exact_mod_cast Fintype.card_pos
  have hnl : 0 ≤ (sc.n : ℝ) * Real.log sc.Y := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h_r_bound_le_qy)
  have weighted_monomial_function : main_construction_data_additive_combinatorics_sieve.sum_local_weights_squared sc a γ ≤ Fintype.card w.D * (sc.n * Real.log sc.Y) := by
    unfold main_construction_data_additive_combinatorics_sieve.sum_local_weights_squared
    calc ∑ τ', weighted_integral_sum_additive_combinatorics_sieve sc.n (a (γ, τ')) (a (γ, τ')) ≤ ∑ h_sum_lt_one : L ≃ₐ[ℚ] L, (sc.n * Real.log sc.Y) :=
          Finset.sum_le_sum fun τ' _ => log_bound_coefficient w restrict_theta_to_j ha0 J h_weighted_homog_sum γ τ'
      _ = Fintype.card w.D * (sc.n * Real.log sc.Y) := by simp [← hk]
  have degree_le_x : (Fintype.card w.D : ℝ) ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 := by nlinarith
  have := (abs_le.1 hg).2
  calc p_adic_norm_formula (w.truncated_sum_operator restrict_theta_to_j J γ X) ^ 2 ≤ Fintype.card w.D * (sc.n * Real.log sc.Y) + 1 := by linarith
    _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * (sc.n * Real.log sc.Y) + 1 := by gcongr
    _ = 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 := by ring

end additive_combinatorics_sieve.Field.field_galois_approximation.approximation_error_and_lift
