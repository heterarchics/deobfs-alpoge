module

public import Proofs.box_lift_integral_sums
public import Proofs.cell_distance_bound
public import Proofs.sieve_weighted_measure
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.multidim_sieve_data
public import Proofs.sieve_equidistribution_bounds
public import Proofs.entropy_box_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

theorem lower_bound_diophantine_approximation (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ Z : product_finite_type → Box N, uniform_random_variable Z → ∀ B : partition_block, B.Is Z → norm_from_origin (B.top w.A.toadmissible_structure_entropy_decomposition_determinant) ^ 2 ≤ sc.T ^ 2 →
        -(∑ α, single_weight_integral_sum sc.n (st α)) - (sc.T ^ c₁)⁻¹ ≤
          inner_product_form ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z) (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) := by
  obtain ⟨tuple_x, hb⟩ := main_inequality_k_points hS (c₁ + 2)
  refine ⟨max tuple_x (c₁ + 6), ?_⟩
  intro c hc w sc g hR hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu Z one_point_weighted_sum_probabilistic_independence_bounds B h_omega_bound_2 _hB
  have hchain := entropy_inner_product_bounds.lower_bound_on_inner_product e st N Q J u Z one_point_weighted_sum_probabilistic_independence_bounds B h_omega_bound_2
    (fun B' hP => hb c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z hP)
    (fun B' hB' => entropy_inner_product_bounds.entropy_sum_le_sc_T_sq hC one_point_weighted_sum_probabilistic_independence_bounds hB')
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have he0 : 0 < sc.e := sc.chain_edge_lengths_positive
  have hcard := entropy_inner_product_bounds.card_sigma_le_sc_T hC
  set P : ℝ := sc.T ^ c₁ with h_p_def_3
  have hP : 0 < P := by positivity
  have house_pow_le_pow_house : P * sc.T ^ 6 ≤ sc.T ^ c := by
    rw [h_p_def_3, ← pow_add]
    exact pow_le_pow_right₀ analytic_approx (le_of_max_le_right hc)
  have h_ramification_bound : sc.e * (P * sc.T ^ 6) ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    calc sc.e * (P * sc.T ^ 6) ≤ sc.e * sc.T ^ c := mul_le_mul_of_nonneg_left house_pow_le_pow_house he0.le
      _ ≤ (sc.T ^ c)⁻¹ * sc.T ^ c := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hA : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * (P * sc.T ^ 2) ≤ 1 := by
    have lam_ge_hundred : (Fintype.card σ : ℝ) * 100 ≤ sc.T * sc.T := mul_le_mul hcard hT (by norm_num) valuation_subring_integral.le
    have hnn : 0 ≤ sc.e * sc.T ^ 2 * (P * sc.T ^ 2) := by positivity
    calc (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * (P * sc.T ^ 2)
        = ((Fintype.card σ : ℝ) * 100) * (sc.e * sc.T ^ 2 * (P * sc.T ^ 2)) := by ring
      _ ≤ (sc.T * sc.T) * (sc.e * sc.T ^ 2 * (P * sc.T ^ 2)) := mul_le_mul_of_nonneg_right lam_ge_hundred hnn
      _ = sc.e * (P * sc.T ^ 6) := by ring
      _ ≤ 1 := h_ramification_bound
  have hA' : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) ≤ (2 * P)⁻¹ := by
    rw [show (2 * P)⁻¹ = 1 / (2 * P) by ring, le_div_iff₀ (by positivity)]
    have h2 : (2 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have hnn : 0 ≤ (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * P := by positivity
    calc (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * (2 * P)
        = (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * P * 2 := by ring
      _ ≤ (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * P * sc.T ^ 2 := mul_le_mul_of_nonneg_left h2 hnn
      _ = (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * (P * sc.T ^ 2) := by ring
      _ ≤ 1 := hA
  have hB' : sc.T * (sc.T ^ (c₁ + 2))⁻¹ ≤ (2 * P)⁻¹ := by
    have h_intro_var_7 : sc.T ^ (c₁ + 2) = P * sc.T ^ 2 := by rw [h_p_def_3, pow_add]
    rw [h_intro_var_7, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h3 : (2 * P)⁻¹ * (P * sc.T ^ 2) = sc.T ^ 2 / 2 := by field_simp <;> ring
    rw [h3]
    nlinarith
  have hsum : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) + sc.T * (sc.T ^ (c₁ + 2))⁻¹ ≤ P⁻¹ := by
    have h4 : (2 * P)⁻¹ + (2 * P)⁻¹ = P⁻¹ := by field_simp <;> ring
    linarith
  linarith

end spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness
