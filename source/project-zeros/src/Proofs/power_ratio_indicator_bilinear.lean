module

public import Proofs.independent_galois_extension
public import Proofs.partial_sum_triangle_bound
public import Proofs.weighted_sum_distributivity
public import Proofs.restricted_function_eval
public import Proofs.diophantine_approx_bound
public import Proofs.indicator_bilinear_bounds
public import Proofs.bilinear_form_subadditivity_2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace power_ratio_indicator_bilinear_form

theorem mul_inv_power_le_inv {Z x : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 1 ≤ Z) {κ : ℕ} (hx : x ≤ Z ^ κ) (j : ℕ) :
    x * (Z ^ (j + κ))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have h_z_nonneg : 0 < Z := lt_of_lt_of_le one_pos one_point_weighted_sum_probabilistic_independence_bounds
  calc x * (Z ^ (j + κ))⁻¹ ≤ Z ^ κ * (Z ^ (j + κ))⁻¹ :=
        mul_le_mul_of_nonneg_right hx (inv_nonneg.2 (pow_pos h_z_nonneg _).le)
    _ = (Z ^ j)⁻¹ := by rw [pow_add]; field_simp

theorem power_inverse_doubling_bound {Z : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 2 ≤ Z) (j : ℕ) : 2 * (Z ^ (j + 1))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have h_z_nonneg : 0 < Z := by linarith
  have hq : 0 < Z ^ j := pow_pos h_z_nonneg j
  rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
  have : 2 * Z⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one h_z_nonneg]; exact one_point_weighted_sum_probabilistic_independence_bounds
  calc (Z ^ j)⁻¹ * (2 * Z⁻¹) ≤ (Z ^ j)⁻¹ * 1 := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hq.le)
    _ = (Z ^ j)⁻¹ := mul_one _

def of_submodule {M : ℕ} (A : Finset (Fin M)) : Fin M → ℝ≥0 := fun j => if j ∈ A then 1 else 0

theorem finset_indicator_le_one {M : ℕ} (A : Finset (Fin M)) : of_submodule A ≤ 1 := by
  intro j
  unfold of_submodule
  split_ifs
  · exact le_rfl
  · exact zero_le_one

theorem single_le_one {M : ℕ} (i : Fin M) : (Pi.single i 1 : Fin M → ℝ≥0) ≤ 1 := by
  intro j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem inv_le_one' {M : ℕ} : (fun _ : Fin M => (M : ℝ≥0)⁻¹) ≤ 1 := by
  intro j
  exact inv_le_one_of_one_le₀ (by exact_mod_cast j.pos)

theorem scaled_sum_equals_bilinear_form {E : main_structure_spectral_character_approximation L} (F : E.construction_parameters_structure) (A : Finset (Fin F.M)) :
    decays_at_infinity_with_integrable_weight.color_indicator Finset.univ F.indexed_c A = F.idempotent_decomposition_properties (of_submodule A) := by
  unfold decays_at_infinity_with_integrable_weight.color_indicator construction_parameters_structure.idempotent_decomposition_properties of_submodule
  congr 1
  funext j
  split_ifs <;> simp

theorem sum_squared_inv_times_x {M : ℕ} (x : ℝ) : (∑ _j : Fin M, (((M : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2) * x = x / M := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_inv,
    NNReal.coe_natCast]
  rcases Nat.eq_zero_or_pos M with h0 | h0
  · simp [h0]
  · have : (M : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    field_simp

theorem single_times_inv_sum {M : ℕ} (j : Fin M) :
    (∑ i : Fin M, ((Pi.single j 1 : Fin M → ℝ≥0) i : ℝ) * (((M : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) = (M : ℝ)⁻¹ := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro h
    exact absurd (Finset.mem_univ j) h

end power_ratio_indicator_bilinear_form

theorem approximation_bound_diophantine_approximation_main_10_3 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ n : E.S.X, E.S.lub_value n = 0 → dist n filtration_data_field_galois_approximation.o ≤ E.A * E.Z ^ κ →
        ∑ j, E.S.b (F.indexed_c j) n ≤ E.S.b F.C n + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h₁⟩ := subadditivity_b_function (L := L) (κ + 1) (k + κ)
  obtain ⟨c₂, h₂⟩ := diophantine_approximation_bound_diophantine_approximation_main_10 hH κ (k' + 1)
  obtain ⟨c₃, h₃⟩ := weight_bound_existence (L := L) κ
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM n quadratic_form_real_part_nonnegativity hnd => ?_⟩
  have fourier_parity : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_max_left _ _)
  have implies_euclidean_plane : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have lie_adj_intertwining : E.valid_encoding_structure_conditional_midpoint_protocol c₃ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have one_point_weighted_sum_probabilistic_independence_bounds : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith
  have omega1_relation : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have hβ : 0 ≤ E.g.β := E.g.beta_pos_x.le
  set δ : ℝ := E.g.β * (E.Z ^ (k + κ))⁻¹ with hδ
  have h_not_diff : dist n filtration_data_field_galois_approximation.o ≤ E.A * E.Z ^ (κ + 1) :=
    hnd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ jac_det_field (Nat.le_succ κ)) (E.A).2)
  have corollary_Q : E.S.b 0 n = 0 := by
    have e := E.S.pair_equiv_fin_mul.b_scales_linearly 0 0 (0 : E.w.W.M.F) n
    rw [normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self, NNReal.coe_zero, zero_mul] at e
    exact e
  have key : ∑ j ∈ Finset.univ, E.S.b (F.indexed_c j) n ≤
      E.S.b (decays_at_infinity_with_integrable_weight.color_indicator Finset.univ F.indexed_c Finset.univ) n + ((Finset.univ : Finset (Fin F.M)).card : ℝ) * δ := by
    refine decays_at_infinity_with_integrable_weight.finset_induction_by_insertion Finset.univ (fun A => ∑ j ∈ A, E.S.b (F.indexed_c j) n ≤
      E.S.b (decays_at_infinity_with_integrable_weight.color_indicator Finset.univ F.indexed_c A) n + (A.card : ℝ) * δ) ?_ ?_
    · simp [decays_at_infinity_with_integrable_weight.partial_sum_empty_is_zero, corollary_Q]
    · intro A k₀ _ _ h_mul_le_mul_21 fiber_product_construction hQ
      show ∑ j ∈ insert k₀ A, E.S.b (F.indexed_c j) n ≤
        E.S.b (decays_at_infinity_with_integrable_weight.color_indicator Finset.univ F.indexed_c (insert k₀ A)) n + ((insert k₀ A).card : ℝ) * δ
      rw [fiber_product_construction _ F.indexed_c, Finset.sum_insert h_mul_le_mul_21, Finset.card_insert_of_notMem h_mul_le_mul_21, power_ratio_indicator_bilinear_form.scaled_sum_equals_bilinear_form]
      rw [power_ratio_indicator_bilinear_form.scaled_sum_equals_bilinear_form] at hQ
      obtain ⟨-, integrality_result, h_y_pow_ne_zero⟩ := h₃ E lie_adj_intertwining F hM (Pi.single k₀ 1) (power_ratio_indicator_bilinear_form.single_le_one k₀)
      rw [F.weighted_sum_single_basis_construction_and_lipschitz_estimates] at integrality_result h_y_pow_ne_zero
      obtain ⟨-, obtain_decomp, h_z_eq_neg_sum⟩ := h₃ E lie_adj_intertwining F hM (power_ratio_indicator_bilinear_form.of_submodule A) (power_ratio_indicator_bilinear_form.finset_indicator_le_one A)
      have ho := h₂ E implies_euclidean_plane F hM (power_ratio_indicator_bilinear_form.of_submodule A) k₀ (power_ratio_indicator_bilinear_form.finset_indicator_le_one A) (by simp [power_ratio_indicator_bilinear_form.of_submodule, h_mul_le_mul_21])
      have h_main_bound_3 : inner_product_form (E.S.residual_map (F.indexed_c k₀)) (E.S.residual_map (F.idempotent_decomposition_properties (power_ratio_indicator_bilinear_form.of_submodule A))) - inner_product_form (F.indexed_c k₀) (F.idempotent_decomposition_properties (power_ratio_indicator_bilinear_form.of_submodule A)) ≤
          (E.Z ^ k')⁻¹ := by
        have := power_ratio_indicator_bilinear_form.power_inverse_doubling_bound one_point_weighted_sum_probabilistic_independence_bounds k'
        linarith [ho.1, ho.2]
      have hs := h₁ E fourier_parity (F.indexed_c k₀) (F.idempotent_decomposition_properties (power_ratio_indicator_bilinear_form.of_submodule A)) n integrality_result obtain_decomp h_y_pow_ne_zero h_z_eq_neg_sum h_main_bound_3 quadratic_form_real_part_nonnegativity h_not_diff
      push_cast
      linarith
  rw [decays_at_infinity_with_integrable_weight.partial_sum_full_set_equals_sum, Finset.card_univ, Fintype.card_fin] at key
  have hC : span_of_finset_pairwise Finset.univ F.indexed_c = F.C := rfl
  rw [hC] at key
  have hnum : (F.M : ℝ) * δ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [hδ, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (power_ratio_indicator_bilinear_form.mul_inv_power_le_inv jac_det_field hM k) hβ
  linarith

theorem distance_squared_bound_with_polynomial_error (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ j : Fin F.M, dist (F.indexed_c j) F.C_normalized ^ 2 ≤ F.count_ones_squared_times_one_minus_inverse_m + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := bilinear_form_upper_bound_diophantine_approximation_main_10 hH κ (k + 2)
  obtain ⟨c₂, h₂⟩ := bilinear_form_lower_bound_diophantine_approximation_main_10 hH κ (k + 2)
  obtain ⟨c₃, h₃⟩ := invariant_equality (L := L)
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM j => ?_⟩
  have fourier_parity : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_max_left _ _)
  have implies_euclidean_plane : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have lie_adj_intertwining : E.valid_encoding_structure_conditional_midpoint_protocol c₃ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have one_point_weighted_sum_probabilistic_independence_bounds : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have hn := h₁ E fourier_parity F hM _ power_ratio_indicator_bilinear_form.inv_le_one'
  rw [F.weighted_sum_of_inverse_card, power_ratio_indicator_bilinear_form.sum_squared_inv_times_x] at hn
  have hi := h₂ E implies_euclidean_plane F hM (Pi.single j 1) _ (power_ratio_indicator_bilinear_form.single_le_one j) power_ratio_indicator_bilinear_form.inv_le_one'
  rw [F.weighted_sum_single_basis_construction_and_lipschitz_estimates, F.weighted_sum_of_inverse_card, power_ratio_indicator_bilinear_form.single_times_inv_sum] at hi
  have hd := dist_sq_expansion_normed_cone_structure (F.indexed_c j) F.C_normalized
  rw [h₃ E lie_adj_intertwining F j] at hd
  have he : 3 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have a := power_ratio_indicator_bilinear_form.power_inverse_doubling_bound one_point_weighted_sum_probabilistic_independence_bounds (k + 1)
    have b := power_ratio_indicator_bilinear_form.power_inverse_doubling_bound one_point_weighted_sum_probabilistic_independence_bounds k
    have c0 : 0 ≤ (E.Z ^ (k + 2))⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith) _)
    linarith
  have hρ : F.count_ones_squared_times_one_minus_inverse_m = F.count_ones ^ 2 * (1 - (F.M : ℝ)⁻¹) := rfl
  rw [hρ]
  have log_height_division_bound : F.count_ones ^ 2 / F.M = (F.M : ℝ)⁻¹ * F.count_ones ^ 2 := by rw [div_eq_inv_mul]
  rw [log_height_division_bound] at hn
  nlinarith

theorem variance_bound_diophantine_approximation_main_10 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ →
      norm_from_origin F.C_normalized ^ 2 ≤ F.count_ones ^ 2 / F.M + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := bilinear_form_upper_bound_diophantine_approximation_main_10 hH κ k
  refine ⟨c₁, fun E hE F hM => ?_⟩
  have hn := h₁ E hE F hM _ power_ratio_indicator_bilinear_form.inv_le_one'
  rwa [F.weighted_sum_of_inverse_card, power_ratio_indicator_bilinear_form.sum_squared_inv_times_x] at hn

end spectral_character_approximation.main_structure_spectral_character_approximation

end
