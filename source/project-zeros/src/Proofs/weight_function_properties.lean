module

public import Proofs.indicator_bilinear_bounds
import Proofs.map_distance_parallelogram

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace weight_function_properties

def wt {M : ℕ} (j : Fin M) (a b : ℝ≥0) : Fin M → ℝ≥0 := fun i => if i = j then a else b

theorem weight_function_bounded_weight_function_properties {M : ℕ} (j : Fin M) {a b : ℝ≥0} (ha : a ≤ 1) (hb : b ≤ 1) : wt j a b ≤ 1 := by
  intro i
  unfold wt
  split_ifs
  · exact ha
  · exact hb

theorem weight_function_ones {M : ℕ} (j : Fin M) : wt j 1 1 = 1 := by
  funext i
  simp [wt]

theorem weight_function_single {M : ℕ} (j : Fin M) : wt j 1 0 = Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst h
    simp [wt]
  · simp [wt, h]

theorem weight_function_inner_product {M : ℕ} (j : Fin M) (a b a' b' : ℝ≥0) :
    ∑ i, (wt j a b i : ℝ) * wt j a' b' i = M * ((b : ℝ) * b') + ((a : ℝ) * a' - (b : ℝ) * b') := by
  have h : ∀ i, (wt j a b i : ℝ) * wt j a' b' i =
      (b : ℝ) * b' + if i = j then (a : ℝ) * a' - (b : ℝ) * b' else 0 := by
    intro i
    unfold wt
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]

theorem weight_function_norm_squared {M : ℕ} (j : Fin M) (a b : ℝ≥0) :
    ∑ i, (wt j a b i : ℝ) ^ 2 = M * (b : ℝ) ^ 2 + ((a : ℝ) ^ 2 - (b : ℝ) ^ 2) := by
  have h : ∀ i, (wt j a b i : ℝ) ^ 2 = (b : ℝ) ^ 2 + if i = j then (a : ℝ) ^ 2 - (b : ℝ) ^ 2 else 0 := by
    intro i
    unfold wt
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]

theorem square_le_implies_le {d a : ℝ} (ha : 0 ≤ a) (h : d ^ 2 ≤ a ^ 2) : d ≤ a := by
  nlinarith

theorem power_decay_bound_weight_function_properties {Z x : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 1 ≤ Z) {κ : ℕ} (hx : x ≤ Z ^ (κ + 2)) (k : ℕ) :
    x * (Z ^ (k + κ + 2))⁻¹ ≤ (Z ^ k)⁻¹ := by
  have h_z_nonneg : 0 < Z := lt_of_lt_of_le one_pos one_point_weighted_sum_probabilistic_independence_bounds
  have h_z_nonneg_2 : Z ≠ 0 := h_z_nonneg.ne'
  calc x * (Z ^ (k + κ + 2))⁻¹ ≤ Z ^ (κ + 2) * (Z ^ (k + κ + 2))⁻¹ :=
        mul_le_mul_of_nonneg_right hx (inv_nonneg.2 (pow_pos h_z_nonneg _).le)
    _ = (Z ^ k)⁻¹ := by
        rw [show Z ^ (k + κ + 2) = Z ^ k * Z ^ (κ + 2) by ring]
        field_simp

theorem six_times_power_le_power {Z : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ Z) (κ : ℕ) : 6 * Z ^ κ ≤ Z ^ (κ + 2) := by
  have h_z_nonneg : 0 ≤ Z := by linarith
  have h_transform_inv_cancel : 6 ≤ Z * Z := by nlinarith
  calc 6 * Z ^ κ ≤ (Z * Z) * Z ^ κ := mul_le_mul_of_nonneg_right h_transform_inv_cancel (pow_nonneg h_z_nonneg κ)
    _ = Z ^ (κ + 2) := by ring

end weight_function_properties

theorem approximation_main_diophantine_approximation_main_10 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ j : Fin F.M, inner_product_form (E.S.residual_map F.C) (E.S.residual_map (F.indexed_c j)) ≤ F.count_ones ^ 2 + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := diophantine_approximation_bound_diophantine_approximation_main_10 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₂, h₂⟩ := bilinear_form_lower_bound_diophantine_approximation_main_10 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₃, h₃⟩ := bilinear_form_upper_bound_diophantine_approximation_main_10 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₄, h₄⟩ := invariant_equality (L := L)
  obtain ⟨h_witness_20, h₅⟩ := weight_bound_existence (L := L) κ
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_witness_20, fun E hE F hM j => ?_⟩
  have fourier_parity : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (by omega)
  have implies_euclidean_plane : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (by omega)
  have lie_adj_intertwining : E.valid_encoding_structure_conditional_midpoint_protocol c₃ := hE.mono (by omega)
  have weight_decomp_proximity : E.valid_encoding_structure_conditional_midpoint_protocol c₄ := hE.mono (by omega)
  have valuation_integrality_spectral_2 : E.valid_encoding_structure_conditional_midpoint_protocol h_witness_20 := hE.mono (by omega)
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (E.Z ^ (k + κ + 2))⁻¹ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by rw [hr]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have he : (E.Z ^ ((k + κ + 2) * 2))⁻¹ = r ^ 2 := by rw [hr, pow_mul, inv_pow]
  have hC : F.C = F.idempotent_decomposition_properties (weight_function_properties.wt j 1 1) := by rw [weight_function_properties.weight_function_ones, F.weighted_sum_of_ones]
  have hx : F.indexed_c j = F.idempotent_decomposition_properties (weight_function_properties.wt j 1 0) := by rw [weight_function_properties.weight_function_single, F.weighted_sum_single_basis_construction_and_lipschitz_estimates]
  have h_weight_bounded_2 : weight_function_properties.wt j 1 1 ≤ 1 := weight_function_properties.weight_function_bounded_weight_function_properties j le_rfl le_rfl
  have h_bound_21 : weight_function_properties.wt j 1 0 ≤ 1 := weight_function_properties.weight_function_bounded_weight_function_properties j le_rfl zero_le_one
  have hw01 : weight_function_properties.wt j 0 1 ≤ 1 := weight_function_properties.weight_function_bounded_weight_function_properties j zero_le_one le_rfl
  have hnx : norm_from_origin (F.indexed_c j) = F.count_ones := h₄ E weight_decomp_proximity F j
  have h_cn_nonneg : 0 ≤ F.count_ones := by rw [← hnx]; exact dist_nonneg
  have derivation_valuation_transfer_from_hypotheses : F.count_ones ≤ E.Z ^ (κ + 1) := by
    have := (h₅ E valuation_integrality_spectral_2 F hM _ h_bound_21).2.2
    rwa [← hx, hnx] at this
  have cost_bound_scaled : norm_from_origin F.C ^ 2 ≤ F.M * F.count_ones ^ 2 + r ^ 2 := by
    have := h₃ E lie_adj_intertwining F hM _ h_weight_bounded_2
    rw [weight_function_properties.weight_function_norm_squared, he, ← hC] at this
    push_cast at this
    linarith
  have hny : norm_from_origin (F.idempotent_decomposition_properties (weight_function_properties.wt j 0 1)) ^ 2 ≤ (F.M - 1) * F.count_ones ^ 2 + r ^ 2 := by
    have := h₃ E lie_adj_intertwining F hM _ hw01
    rw [weight_function_properties.weight_function_norm_squared, he] at this
    push_cast at this
    linarith
  have wronskian_valuation_bounds_2 : F.count_ones ^ 2 - r ^ 2 ≤ inner_product_form F.C (F.indexed_c j) := by
    have := h₂ E implies_euclidean_plane F hM _ _ h_weight_bounded_2 h_bound_21
    rw [weight_function_properties.weight_function_inner_product, he, ← hC, ← hx] at this
    push_cast at this
    linarith
  have term_pfijol : (F.M - 1) * F.count_ones ^ 2 - r ^ 2 ≤ inner_product_form F.C (F.idempotent_decomposition_properties (weight_function_properties.wt j 0 1)) := by
    have := h₂ E implies_euclidean_plane F hM _ _ h_weight_bounded_2 hw01
    rw [weight_function_properties.weight_function_inner_product, he, ← hC] at this
    push_cast at this
    linarith
  have hO := h₁ E fourier_parity F hM (weight_function_properties.wt j 0 1) j hw01 (by simp [weight_function_properties.wt])
  rw [he] at hO
  have hxy : inner_product_form (F.indexed_c j) (F.idempotent_decomposition_properties (weight_function_properties.wt j 0 1)) ≤ r ^ 2 :=
    (approximation_bounds_and_height_estimates.map_distance_nonincreasing E.S _ _).trans hO.1
  have moller_column_decomposition : dist F.C (F.indexed_c j ⊞₂ F.idempotent_decomposition_properties (weight_function_properties.wt j 0 1)) ≤ 3 * r := by
    apply weight_function_properties.square_le_implies_le (by linarith)
    have hsq := dist_sq_expansion_normed_cone_structure F.C (F.indexed_c j ⊞₂ F.idempotent_decomposition_properties (weight_function_properties.wt j 0 1))
    have height_product_bound_height_invariance_and_dependence := norm_sq_expansion (F.indexed_c j) (F.idempotent_decomposition_properties (weight_function_properties.wt j 0 1))
    have h_inner_add_le_2 := additive_pairing F.C (F.indexed_c j) (F.idempotent_decomposition_properties (weight_function_properties.wt j 0 1))
    rw [hsq, height_product_bound_height_invariance_and_dependence, hnx]
    linarith
  have modular_difference_expression_derivative : dist (E.S.residual_map (F.indexed_c j ⊞₂ F.idempotent_decomposition_properties (weight_function_properties.wt j 0 1)))
      (E.S.residual_map (F.indexed_c j) ⊞₂ E.S.residual_map (F.idempotent_decomposition_properties (weight_function_properties.wt j 0 1))) ≤ 2 * r := by
    apply weight_function_properties.square_le_implies_le (by linarith)
    have hsq := dense_embedding_data.prime_element_operator_properties.operator_additive_error_bound E.S (F.indexed_c j) (F.idempotent_decomposition_properties (weight_function_properties.wt j 0 1))
    linarith [hO.1, hO.2]
  have hD : dist (E.S.residual_map F.C) (E.S.residual_map (F.indexed_c j) ⊞₂ E.S.residual_map (F.idempotent_decomposition_properties (weight_function_properties.wt j 0 1))) ≤ 5 * r := by
    have h1 := dense_embedding_data.prime_element_operator_properties.operator_nonexpansive E.S F.C (F.indexed_c j ⊞₂ F.idempotent_decomposition_properties (weight_function_properties.wt j 0 1))
    have h2 := dist_triangle (E.S.residual_map F.C) (E.S.residual_map (F.indexed_c j ⊞₂ F.idempotent_decomposition_properties (weight_function_properties.wt j 0 1)))
      (E.S.residual_map (F.indexed_c j) ⊞₂ E.S.residual_map (F.idempotent_decomposition_properties (weight_function_properties.wt j 0 1)))
    linarith
  have hL := entropy_decomposition_determinant.normed_smul_metric_space.inner_lipschitz_in_second_arg (E.S.residual_map (F.indexed_c j)) (E.S.residual_map F.C)
    (E.S.residual_map (F.indexed_c j) ⊞₂ E.S.residual_map (F.idempotent_decomposition_properties (weight_function_properties.wt j 0 1)))
  rw [entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities.inner_op_left, dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm, hnx] at hL
  have h_entropy_bound_8 := mul_le_mul_of_nonneg_left hD h_cn_nonneg
  have hnum : (5 * F.count_ones + 1) * r ≤ (E.Z ^ k)⁻¹ := by
    rw [hr]
    apply weight_function_properties.power_decay_bound_weight_function_properties (by linarith)
    have hp1 : (1 : ℝ) ≤ E.Z ^ (κ + 1) := one_le_pow₀ (by linarith)
    have eval_rename_sum_inr_eq_aeval_map : E.Z ^ (κ + 2) = E.Z ^ (κ + 1) * E.Z := by ring
    rw [eval_rename_sum_inr_eq_aeval_map]
    nlinarith
  have h_r_le_r_prime : r ^ 2 ≤ r := by nlinarith
  rw [inner_symm_normed_cone_structure]
  linarith [hO.1]

theorem convex_combination_approximation (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (j : Fin F.M) (t : ℝ≥0), 1 ≤ t → (t : ℝ) ≤ E.Z ^ κ →
      dist (E.S.residual_map F.C ⊞₂ t • E.S.residual_map (F.indexed_c j))
          ((1 + t) • E.S.residual_map (F.idempotent_decomposition_properties fun i => if i = j then 1 else (1 + t)⁻¹)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₀, h₀⟩ := approximation_main_diophantine_approximation_main_10 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₂, h₂⟩ := bilinear_form_lower_bound_diophantine_approximation_main_10 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₃, h₃⟩ := bilinear_form_upper_bound_diophantine_approximation_main_10 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₄, h₄⟩ := invariant_equality (L := L)
  refine ⟨c₀ + c₂ + c₃ + c₄, fun E hE F hM j t height_eq_one_when_in_ring t_le_z => ?_⟩
  have h_e_eq_zero : E.valid_encoding_structure_conditional_midpoint_protocol c₀ := hE.mono (by omega)
  have implies_euclidean_plane : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (by omega)
  have lie_adj_intertwining : E.valid_encoding_structure_conditional_midpoint_protocol c₃ := hE.mono (by omega)
  have weight_decomp_proximity : E.valid_encoding_structure_conditional_midpoint_protocol c₄ := hE.mono (by omega)
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (E.Z ^ (k + κ + 2))⁻¹ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have he : (E.Z ^ ((k + κ + 2) * 2))⁻¹ = r ^ 2 := by rw [hr, pow_mul, inv_pow]
  have val_eq_one_2 : (1 : ℝ) ≤ t := by exact_mod_cast height_eq_one_when_in_ring
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := t.2
  have hsle : ((1 + t)⁻¹ : ℝ≥0) ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have hs1 : (1 + (t : ℝ)) * (((1 + t)⁻¹ : ℝ≥0) : ℝ) = 1 := by
    have h1t : (0 : ℝ) < 1 + t := by positivity
    push_cast
    field_simp
  have hs0 : (0 : ℝ) ≤ (((1 + t)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  change dist _ ((1 + t) • E.S.residual_map (F.idempotent_decomposition_properties (weight_function_properties.wt j 1 (1 + t)⁻¹))) ≤ _
  have hC : F.C = F.idempotent_decomposition_properties (weight_function_properties.wt j 1 1) := by rw [weight_function_properties.weight_function_ones, F.weighted_sum_of_ones]
  have hx : F.indexed_c j = F.idempotent_decomposition_properties (weight_function_properties.wt j 1 0) := by rw [weight_function_properties.weight_function_single, F.weighted_sum_single_basis_construction_and_lipschitz_estimates]
  have h_weight_bounded_2 : weight_function_properties.wt j 1 1 ≤ 1 := weight_function_properties.weight_function_bounded_weight_function_properties j le_rfl le_rfl
  have h_bound_21 : weight_function_properties.wt j 1 0 ≤ 1 := weight_function_properties.weight_function_bounded_weight_function_properties j le_rfl zero_le_one
  have h_val_ne_zero_2 : weight_function_properties.wt j 1 (1 + t)⁻¹ ≤ 1 := weight_function_properties.weight_function_bounded_weight_function_properties j le_rfl hsle
  have hnx : norm_from_origin (F.indexed_c j) = F.count_ones := h₄ E weight_decomp_proximity F j
  have h_deriv_intbl : inner_product_form (E.S.residual_map F.C) (E.S.residual_map (F.indexed_c j)) ≤ F.count_ones ^ 2 + r ^ 2 := by
    have := h₀ E h_e_eq_zero F hM j
    rwa [he] at this
  have h_fx : inner_product_form F.C (F.indexed_c j) ≤ F.count_ones ^ 2 + r ^ 2 := (approximation_bounds_and_height_estimates.map_distance_nonincreasing E.S _ _).trans h_deriv_intbl
  have cost_bound_scaled : norm_from_origin F.C ^ 2 ≤ F.M * F.count_ones ^ 2 + r ^ 2 := by
    have := h₃ E lie_adj_intertwining F hM _ h_weight_bounded_2
    rw [weight_function_properties.weight_function_norm_squared, he, ← hC] at this
    push_cast at this
    linarith
  have wronskian_valuation_bounds_2 : F.count_ones ^ 2 - r ^ 2 ≤ inner_product_form F.C (F.indexed_c j) := by
    have := h₂ E implies_euclidean_plane F hM _ _ h_weight_bounded_2 h_bound_21
    rw [weight_function_properties.weight_function_inner_product, he, ← hC, ← hx] at this
    push_cast at this
    linarith
  generalize hY : F.idempotent_decomposition_properties (weight_function_properties.wt j 1 (1 + t)⁻¹) = Y
  have h_sep : norm_from_origin Y ^ 2 ≤ (F.M * (((1 + t)⁻¹ : ℝ≥0) : ℝ) ^ 2 + (1 - (((1 + t)⁻¹ : ℝ≥0) : ℝ) ^ 2)) * F.count_ones ^ 2 + r ^ 2 := by
    have := h₃ E lie_adj_intertwining F hM _ h_val_ne_zero_2
    rw [weight_function_properties.weight_function_norm_squared, he, hY] at this
    simpa using this
  have h_count_ones_bound : (F.M * (((1 + t)⁻¹ : ℝ≥0) : ℝ) + (1 - (((1 + t)⁻¹ : ℝ≥0) : ℝ))) * F.count_ones ^ 2 - r ^ 2 ≤ inner_product_form Y F.C := by
    have := h₂ E implies_euclidean_plane F hM _ _ h_val_ne_zero_2 h_weight_bounded_2
    rw [weight_function_properties.weight_function_inner_product, he, ← hC, hY] at this
    simpa using this
  have h_count_ones_sq : F.count_ones ^ 2 - r ^ 2 ≤ inner_product_form Y (F.indexed_c j) := by
    have := h₂ E implies_euclidean_plane F hM _ _ h_val_ne_zero_2 h_bound_21
    rw [weight_function_properties.weight_function_inner_product, he, ← hx, hY] at this
    simpa using this
  generalize hs : (((1 + t)⁻¹ : ℝ≥0) : ℝ) = s at hs1 hs0 h_sep h_count_ones_bound
  have moller_column_decomposition : dist (E.S.residual_map F.C ⊞₂ t • E.S.residual_map (F.indexed_c j)) (E.S.residual_map (F.C ⊞₂ t • F.indexed_c j)) ≤ 2 * t * r := by
    rw [dist_comm]
    apply weight_function_properties.square_le_implies_le (mul_nonneg (by positivity) hr0)
    have hsq := dense_embedding_data.prime_element_operator_properties.operator_additive_error_bound E.S F.C (t • F.indexed_c j)
    rw [dense_embedding_data.prime_element_operator_properties.operator_homogeneity, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure] at hsq
    have h2 : (t : ℝ) * inner_product_form (E.S.residual_map F.C) (E.S.residual_map (F.indexed_c j)) - t * inner_product_form F.C (F.indexed_c j) ≤ t * (2 * r ^ 2) := by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith) height_of_finite_family_nonneg
    have h3 : (t : ℝ) * (2 * r ^ 2) ≤ t * t * (2 * r ^ 2) := by
      have : (t : ℝ) ≤ t * t := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  have modular_difference_expression_derivative : dist (F.C ⊞₂ t • F.indexed_c j) ((1 + t) • Y) ≤ 2 * (1 + t) * r := by
    apply weight_function_properties.square_le_implies_le (mul_nonneg (by positivity) hr0)
    have hsq := dist_sq_expansion_normed_cone_structure (F.C ⊞₂ t • F.indexed_c j) ((1 + t) • Y)
    have height_product_bound_height_invariance_and_dependence := norm_sq_expansion F.C (t • F.indexed_c j)
    rw [norm_smul_nnreal, inner_smul_right_normed_cone_structure, inner_symm_normed_cone_structure (F.C ⊞₂ t • F.indexed_c j) Y] at hsq
    rw [norm_smul_nnreal, inner_smul_right_normed_cone_structure, hnx] at height_product_bound_height_invariance_and_dependence
    have h_inner_add_le_2 := additive_pairing Y F.C (t • F.indexed_c j)
    rw [inner_smul_right_normed_cone_structure] at h_inner_add_le_2
    rw [hsq, height_product_bound_height_invariance_and_dependence]
    push_cast at h_inner_add_le_2 ⊢
    have hA : (1 + (t : ℝ)) ^ 2 * norm_from_origin Y ^ 2 ≤
        (1 + (t : ℝ)) ^ 2 * ((F.M * s ^ 2 + (1 - s ^ 2)) * F.count_ones ^ 2 + r ^ 2) :=
      mul_le_mul_of_nonneg_left h_sep (by positivity)
    have hB0 : (F.M * s + (1 - s)) * F.count_ones ^ 2 - r ^ 2 + t * (F.count_ones ^ 2 - r ^ 2) ≤ inner_product_form Y (F.C ⊞₂ t • F.indexed_c j) := by
      have := mul_le_mul_of_nonneg_left h_count_ones_sq height_of_finite_family_nonneg
      linarith
    have hB : (1 + (t : ℝ)) * ((F.M * s + (1 - s)) * F.count_ones ^ 2 - r ^ 2 + t * (F.count_ones ^ 2 - r ^ 2)) ≤
        (1 + t) * inner_product_form Y (F.C ⊞₂ t • F.indexed_c j) :=
      mul_le_mul_of_nonneg_left hB0 (by positivity)
    have hc_quotient : (t : ℝ) * inner_product_form F.C (F.indexed_c j) ≤ t * (F.count_ones ^ 2 + r ^ 2) := mul_le_mul_of_nonneg_left h_fx height_of_finite_family_nonneg
    have full_sum_bounds_and_degree_inequality : (1 + (t : ℝ)) ^ 2 * ((F.M * s ^ 2 + (1 - s ^ 2)) * F.count_ones ^ 2 + r ^ 2) =
        (F.M + (1 + t) ^ 2 - 1) * F.count_ones ^ 2 + (1 + t) ^ 2 * r ^ 2 := by
      linear_combination (F.M - 1) * ((1 + t) * s + 1) * F.count_ones ^ 2 * hs1
    have doubled_fin : (1 + (t : ℝ)) * ((F.M * s + (1 - s)) * F.count_ones ^ 2 - r ^ 2 + t * (F.count_ones ^ 2 - r ^ 2)) =
        (F.M + t) * F.count_ones ^ 2 + t * (1 + t) * F.count_ones ^ 2 - (1 + t) ^ 2 * r ^ 2 := by
      linear_combination (F.M - 1) * F.count_ones ^ 2 * hs1
    have pred_trace : 0 ≤ (t : ℝ) ^ 2 * r ^ 2 := by positivity
    linarith only [hA, hB, hc_quotient, full_sum_bounds_and_degree_inequality, doubled_fin, cost_bound_scaled, pred_trace]
  have h_poly_expr : dist (E.S.residual_map (F.C ⊞₂ t • F.indexed_c j)) ((1 + t) • E.S.residual_map Y) ≤ 2 * (1 + t) * r := by
    rw [← dense_embedding_data.prime_element_operator_properties.operator_homogeneity]
    exact (dense_embedding_data.prime_element_operator_properties.operator_nonexpansive E.S _ _).trans modular_difference_expression_derivative
  have hnum : (2 + 4 * (t : ℝ)) * r ≤ (E.Z ^ k)⁻¹ := by
    rw [hr]
    apply weight_function_properties.power_decay_bound_weight_function_properties (by linarith)
    have reduction_coordinate_height_dichotomy := weight_function_properties.six_times_power_le_power one_point_weighted_sum_probabilistic_independence_bounds κ
    linarith
  have distance_triangle_ineq := dist_triangle (E.S.residual_map F.C ⊞₂ t • E.S.residual_map (F.indexed_c j)) (E.S.residual_map (F.C ⊞₂ t • F.indexed_c j))
    ((1 + t) • E.S.residual_map Y)
  linarith


end spectral_character_approximation.main_structure_spectral_character_approximation

end
