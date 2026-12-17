module

public import Proofs.multidimensional_sieve_approximation
public import Proofs.box_character_product
public import Proofs.threshold_bound_existence
public import Proofs.entropy_support_bounds
public import Proofs.linear_form_height_bounds
public import Proofs.stabilizer_approx_bounds
import Proofs.rational_approximation_bounds_5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.lattice_approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

theorem algebraic_inequality_main_lattice_approximation_bounds {k K a ε σ' T e₀ M Θ c iterate_99 h_finite_place_log δ₁ sM D : ℝ}
    (hk : 1 ≤ k) (hK0 : 0 ≤ K) (hK : K ≤ k + 1) (ha0 : 0 ≤ a) (h_18 : a ≤ T) (ha : a ≤ 2 * (sM * Θ))
    (hA1 : sM * Θ ≤ M * Θ ^ 2) (hA2 : sM * Θ ≤ sM * Θ ^ 2) (h_theta_m_bound : 0 ≤ M * Θ ^ 2) (h_nonneg_smt : 0 ≤ sM * Θ ^ 2)
    (hc : 200 ≤ c) (hε0 : 0 ≤ ε) (epsilon_minus_one_mem : ε ≤ 1) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (he₀ : 0 ≤ e₀)
    (hD0 : 0 ≤ D) (h_d_in_adjoin : D ≤ T) (hnx : iterate_99 ≤ a + ε) (hδ : δ₁ = 1 + D * σ' * ε)
    (log_lead_exists : h_finite_place_log ≤ K * δ₁ + 3 * k * σ' * T) :
    iterate_99 * (K * (δ₁ + 4) + 10 * K) + a * (K * (e₀ + 2)) + (h_finite_place_log + (K * (δ₁ + 4) + 10 * K)) * ε ≤
      c * Θ ^ 2 * (M * k + (k + 1) * e₀ * sM) / 2 + k * σ' * (3 * T ^ 2 * ε) := by
  subst hδ
  have transition_matrix_existence : 0 ≤ k := by linarith
  have h_sigma_exists : 0 ≤ σ' := by linarith
  have valuation_subring_integral : 0 ≤ T := by linarith
  have hP : 0 ≤ k * σ' * ε := by positivity
  have hK2 : K ≤ 2 * k := by linarith
  have hW : 0 ≤ K * (1 + D * σ' * ε + 4) + 10 * K := by positivity
  have pair_zero_eq_encode_decode_state : iterate_99 * (K * (1 + D * σ' * ε + 4) + 10 * K) ≤ (a + ε) * (K * (1 + D * σ' * ε + 4) + 10 * K) :=
    mul_le_mul_of_nonneg_right hnx hW
  have g1 : K * D * a ≤ 2 * k * T * T :=
    mul_le_mul (mul_le_mul hK2 h_d_in_adjoin hD0 (by positivity)) h_18 ha0 (by positivity)
  have f1 : K * D * a * (σ' * ε) ≤ 2 * k * T * T * (σ' * ε) := mul_le_mul_of_nonneg_right g1 (by positivity)
  have g2 : K * D ≤ 2 * k * T := mul_le_mul hK2 h_d_in_adjoin hD0 (by positivity)
  have h_mul_le_mul_20 : K * D * (σ' * ε) ≤ 2 * k * T * (σ' * ε) := mul_le_mul_of_nonneg_right g2 (by positivity)
  have f2 : K * D * (σ' * ε) * ε ≤ K * D * (σ' * ε) :=
    mul_le_of_le_one_right (by positivity) epsilon_minus_one_mem
  have swap_first_second_components : K * ε ≤ 2 * k * σ' * ε := by
    have := mul_le_mul hK2 hσ (by norm_num) (by positivity)
    nlinarith
  have pair_four_eq_and : K * a ≤ 2 * k * (2 * (sM * Θ)) := mul_le_mul hK2 ha ha0 (by positivity)
  have pair_five_eq_ex : K * e₀ * a ≤ (k + 1) * e₀ * (2 * (sM * Θ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hK he₀) ha ha0 (by positivity)
  have G_property_6 : k * (sM * Θ) ≤ k * (M * Θ ^ 2) := mul_le_mul_of_nonneg_left hA1 transition_matrix_existence
  have G_property_7 : (k + 1) * e₀ * (sM * Θ) ≤ (k + 1) * e₀ * (sM * Θ ^ 2) :=
    mul_le_mul_of_nonneg_left hA2 (by positivity)
  have g_satisfies_property_8 : 200 * (k * (M * Θ ^ 2)) ≤ c * (k * (M * Θ ^ 2)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have g_satisfies_property_9 : 200 * ((k + 1) * e₀ * (sM * Θ ^ 2)) ≤ c * ((k + 1) * e₀ * (sM * Θ ^ 2)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have pair_product_some_none_is_coord : k * σ' * ε * (9 * T + 62) ≤ k * σ' * ε * T ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hP
  have h_coeff_eq_3 : h_finite_place_log * ε ≤ (K * (1 + D * σ' * ε) + 3 * k * σ' * T) * ε := mul_le_mul_of_nonneg_right log_lead_exists hε0
  have symmetry_instance_2 : K * D * (σ' * ε) * ε ≤ 2 * k * T * (σ' * ε) := f2.trans h_mul_le_mul_20
  have hX1 : 0 ≤ k * (M * Θ ^ 2) := mul_nonneg transition_matrix_existence h_theta_m_bound
  have hX2 : 0 ≤ (k + 1) * e₀ * (sM * Θ ^ 2) := by positivity
  linarith [pair_zero_eq_encode_decode_state, f1, swap_first_second_components, pair_four_eq_and, pair_five_eq_ex, G_property_6, G_property_7, g_satisfies_property_8, g_satisfies_property_9, pair_product_some_none_is_coord, h_coeff_eq_3, symmetry_instance_2]

theorem dist_scaled_y_to_round {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] (y : approximation_data_field_sieve_construction w Γ) {t : ℝ≥0} (ht : 1 ≤ t) {R : ℕ} {o : ℝ}
    (hy : matrix_word_data.approximable_by_ball y ((R : ℝ) / t) o) (X : product_finite_type → Γ) (hX : uniform_random_variable X) :
    dist (t • y.Y X) (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • y.Y X)) ≤ 2 * (t * o) + 1 := by
  obtain ⟨u, hu, hd⟩ := hy X hX
  have height_of_finite_family_nonneg : t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  have pred_trace : (0 : ℝ) < t := lt_of_lt_of_le one_pos (by exact_mod_cast ht)
  have hu' : step_function_threshold_probabilistic_independence_bounds (t • u) (R : ℝ) := by
    have := pairwise_distinct_projections.scalar_mul_radius hu height_of_finite_family_nonneg
    rwa [mul_div_cancel₀ _ pred_trace.ne'] at this
  have hd' : dist (t • y.Y X) (t • u) ≤ t * o := by
    rw [normed_smul_metric_space.dist_smul_nnreal, dist_comm]
    exact mul_le_mul_of_nonneg_left hd pred_trace.le
  have h1 := pairwise_distinct_projections.truncation_distance_bound_stabilizer_approximation_bounds (x := t • y.Y X) hu'
  have h2 := pairwise_distinct_projections.dist_to_rounded_le_dist_plus_one R (t • y.Y X)
  linarith

theorem dist_sum_rounding_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ₁ Γ₂ : Type} {X₁ : product_finite_type → Γ₁} {X₂ : product_finite_type → Γ₂} (h1 : Loc X₁) (h2 : Loc X₂)
    {T δ : ℝ} (hT : 1 ≤ T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hn1 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X₁) ≤ T)
    (hn2 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X₂) ≤ T) (t : ℝ≥0) {R : ℕ}
    (hR : (t : ℝ) * (2 * (20 * T * (1 + Real.log (T / δ)))) ≤ R) :
    dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X₁ ⊞₂ t • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X₂))
      (t • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X₁ ⊞₂ t • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X₂) ≤ 4 * t * δ + 1 := by
  have one_le_h : H X₁ ≤ T ^ 2 := by
    rw [← norm_sq_W_eq_H (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h1]
    exact pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) hn1 2
  have h_coeff_vanishes_2 : H X₂ ≤ T ^ 2 := by
    rw [← norm_sq_W_eq_H (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h2]
    exact pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) hn2 2
  obtain ⟨y₁, hy₁, hd₁, -⟩ := rational_approximation_of_family w.f_prime_additive h1 hT hδ hδ1 one_le_h
  obtain ⟨y₂, hy₂, hd₂, -⟩ := rational_approximation_of_family w.f_prime_additive h2 hT hδ hδ1 h_coeff_vanishes_2
  set x := t • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X₁ ⊞₂ t • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X₂ with hx
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := t.2
  have hu : step_function_threshold_probabilistic_independence_bounds (t • y₁ ⊞₂ t • y₂) ((R : ℕ) : ℝ) :=
    ((hy₁.range.smul t).box (hy₂.range.smul t)).mono (by linarith)
  have hd : dist x (t • y₁ ⊞₂ t • y₂) ≤ 2 * t * δ := by
    have e := normed_smul_metric_space.op_lipschitz (t • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X₁) (t • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X₂) (t • y₁) (t • y₂)
    rw [normed_smul_metric_space.dist_smul_nnreal, normed_smul_metric_space.dist_smul_nnreal, dist_comm (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X₁), dist_comm (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X₂)] at e
    have e1 := mul_le_mul_of_nonneg_left hd₁ height_of_finite_family_nonneg
    have e2 := mul_le_mul_of_nonneg_left hd₂ height_of_finite_family_nonneg
    linarith
  have h3 := pairwise_distinct_projections.truncation_distance_bound_stabilizer_approximation_bounds (x := x) hu
  have h4 := pairwise_distinct_projections.dist_to_rounded_le_dist_plus_one R x
  rw [dist_comm]
  linarith

theorem box_card_log_bound {σ : Type} [Fintype σ] [DecidableEq σ] {N : σ → ℕ} [∀ α, NeZero (N α)] {T : ℝ}
    (hT : 0 ≤ T) (hM : (Fintype.card σ : ℝ) ≤ T) (hN : ∀ α, Real.log (N α) ≤ T / 100) :
    Real.log (Fintype.card (Box N)) ≤ T ^ 2 := by
  have hcard : ((Fintype.card (Box N) : ℕ) : ℝ) = ∏ α, (N α : ℝ) := by
    simp only [canonical_submodule_pair.Box, Fintype.card_pi, ZMod.card]
    push_cast
    rfl
  rw [hcard, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]
  have hsum : ∑ α, Real.log (N α) ≤ Fintype.card σ * (T / 100) := by
    have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hN α
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  nlinarith

end spectral_character_approximation.global_zeta_properties.lattice_approximation_bounds
