module
public import Proofs.box_lift_integral_sums
public import Proofs.cell_distance_bound
public import Proofs.sieve_weighted_measure
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.multidim_sieve_data
public import Proofs.sieve_equidistribution_bounds
public import Proofs.sieve_equidistribution_error
public import Proofs.diophantine_lower_bound
public import Proofs.step_intersection_bounds
public import Proofs.uniqueness_threshold_bound
public import Proofs.sieve_error_bound
public import Proofs.additive_sieve_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair

theorem main_approximation_existence_multidimensional_sieve (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      (∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) →
        dist ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y (fun o => zmod_shift_add (B' o) (Z o)) ⊞₂
            kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
          ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ (sc.T ^ c₁)⁻¹) ∧
      (∀ Z : product_finite_type → Box N, uniform_random_variable Z →
        |norm_from_origin ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z) ^ 2 - sum_st_diagonal sc.n st| ≤ (sc.T ^ c₁)⁻¹) ∧
      (∀ Z : product_finite_type → Box N, uniform_random_variable Z → ∀ B : partition_block, B.Is Z → norm_from_origin (B.top w.A.toadmissible_structure_entropy_decomposition_determinant) ^ 2 ≤ sc.T ^ 2 →
        -(∑ α, single_weight_integral_sum sc.n (st α)) - (sc.T ^ c₁)⁻¹ ≤
          inner_product_form ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z) (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant)) ∧
      (∀ Z : product_finite_type → Box N, uniform_random_variable Z →
        w.approximation_sequence ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z) (sc.G ^ 5) (sc.G ^ 5) (sc.T ^ c₁)⁻¹) ∧
      (∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q' H →
        ∀ J' : ∀ α, w.field_sieve_data sc (Q' α) (st α),
          matrix_word_data.corner_distance_structure (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N)
            (step_intersection e (fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N) (sc.T ^ c₁)⁻¹) := by
  obtain ⟨c1, h1⟩ := sieve_equidistribution_uniqueness.main_inequality_k_points hS c₁
  obtain ⟨c2, h2⟩ := sieve_equidistribution_uniqueness.equidistribution_error_bound_sieve_equidistribution_uniqueness hS c₁
  obtain ⟨matrix_divisibility_implies_subspace_preservation, h3⟩ := sieve_equidistribution_uniqueness.lower_bound_diophantine_approximation hS c₁
  obtain ⟨four_element_fin_vector, h4⟩ := sieve_equidistribution_uniqueness.y_component_bounded_by_g5 hS c₁
  obtain ⟨linear_bound_coefficient, h5⟩ := sieve_equidistribution_uniqueness.main_uniqueness_bound hS c₁
  refine ⟨max c1 (max c2 (max matrix_divisibility_implies_subspace_preservation (max four_element_fin_vector linear_bound_coefficient))), ?_⟩
  intro c hc w sc g hR hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu
  exact ⟨h1 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h2 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h3 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h4 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h5 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu⟩

theorem sieve_data_structure_multidimensional_sieve.mono {c c' : ℕ} (hcc : c ≤ c') {sc : sieve_parameter_context} {g : Parameters} (hR : main_hypothesis_bundle_main_sieve_estimate c' sc g)
    {Pl h_pl_type σ : Type} [Fintype σ] {e : root_continuity_and_factorization Pl h_pl_type σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ}
    {H : ℝ} (h : sieve_data_structure_multidimensional_sieve c' sc g e st m l L q₀ N Q H) : sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ analytic_approx) hR.2.2.2.1
  have h_product_ge_one : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have house_pow_le_pow_house : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ analytic_approx hcc
  have c_power_form : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_product_ge_one hcc
  have hH : 0 ≤ H := le_trans zero_le_one h.H_at_least_one
  refine { h with
    n_at_least_eight := fun α => le_trans (mul_le_mul_of_nonneg_left house_pow_le_pow_house (by positivity)) (h.n_at_least_eight α)
    q_lower_bound := fun α => le_trans (mul_le_mul_of_nonneg_left house_pow_le_pow_house (Nat.cast_nonneg _)) (h.q_lower_bound α)
    q_lower_bound_4 := fun α => ?_
    j_n_bound := fun π => le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left c_power_form hH) zero_le_one) (Nat.cast_nonneg _)) (h.j_n_bound π) }
  rcases le_total 0 (sc.Y ^ sc.n) with hY | hY
  · exact le_trans (mul_le_mul_of_nonneg_left c_power_form hY) (h.q_lower_bound_4 α)
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hY (pow_nonneg (le_trans zero_le_one h_product_ge_one) _))
      (Nat.cast_nonneg _)

theorem approximation_error_bound_multidimensional_sieve (hS : uniform_nonempty_property) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (ζ : ∀ α, structure_with_cell_distance_bound w sc (N α) (st α)) (analytic_tangent_kernel_series : ℝ), 2 ≤ analytic_tangent_kernel_series →
      h_j_n_bound_condition e N (|u| * analytic_tangent_kernel_series) 1 →
      matrix_word_data.corner_distance_structure (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N) (lift_zmod_to_box e (fun α => (ζ α).toapproximation_data_field_sieve_construction) u)
        (√(Fintype.card σ) * (5 * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + 10 / sc.T)) := by
  obtain ⟨c₀, h₀⟩ := sieve_equidistribution_uniqueness.main_sieve_error_bound_sieve_equidistribution_uniqueness hS
  refine ⟨c₀, ?_⟩
  intro c hc w sc g hR hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hC
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ analytic_approx) hR.2.2.2.1
  have h_product_ge_one : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  exact h₀ w sc g (main_hypothesis_bundle_main_sieve_estimate.mono hc hR) ((pow_le_pow_right₀ h_product_ge_one hc).trans hG) e st m l L q₀ N Q H
    (hC.mono hc hR)

end spectral_character_approximation.global_zeta_properties
