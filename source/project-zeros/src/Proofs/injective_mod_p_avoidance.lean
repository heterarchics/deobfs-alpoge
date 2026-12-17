module

public import Proofs.snoc_multilinear_bound
public import Proofs.fiberwise_sum_injectivity

@[expose] public section

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.injective_modular_avoidance

open additive_combinatorics_sieve spectral_character_approximation.global_zeta_properties

theorem injective_modular_construction (ω : prime_weight_structure) {k : ℕ} (ν : Fin k → ℤ) (h_neq_filter : Function.Injective ν) {H : ℝ} (one_le_h : 1 ≤ H)
    (diff_helper : ∀ u, (|ν u| : ℝ) ≤ H) (s : ℤ) (h_exp_bound_35 : (|s| : ℝ) ≤ H) (h_sum_bound_5 : ∀ u, s ≠ ν u) (v : ℤ)
    (boolean_component_weight : v = 0 ∨ v = 1) (nu_lt_one : ∀ u, ν u ≠ v) (integrality_under_hasse_derivative_property : s ≠ v) :
    ω.weight_exception_sum_bound (((k : ℝ) + 2) ^ 2 * Real.log (2 * H) / ω.Λ) fun P =>
      Function.Injective (fun u => ((snoc_extension_multilinear_bound.threshold_Y_S ν v u : ℤ) : ZMod (P : ℕ))) ∧
      ∀ u, ((snoc_extension_multilinear_bound.threshold_Y_S ν v u : ℤ) : ZMod (P : ℕ)) ≠ ((s : ℤ) : ZMod (P : ℕ)) := by
  classical
  have h_log_nonneg_59 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hΛ := ω.h_lambda_positive
  have h_snoc_injective : Function.Injective (snoc_extension_multilinear_bound.threshold_Y_S ν v) := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b =>
        simp only [snoc_extension_multilinear_bound.snoc_last_eq_appended_value, snoc_extension_multilinear_bound.snoc_cast_succ_eq_original] at hab
        exact absurd hab.symm (nu_lt_one b)
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        simp only [snoc_extension_multilinear_bound.snoc_last_eq_appended_value, snoc_extension_multilinear_bound.snoc_cast_succ_eq_original] at hab
        exact absurd hab (nu_lt_one a)
      | cast b =>
        simp only [snoc_extension_multilinear_bound.snoc_cast_succ_eq_original] at hab
        rw [h_neq_filter hab]
  have hs : ∀ u : Fin (k + 1), s ≠ snoc_extension_multilinear_bound.threshold_Y_S ν v u := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [snoc_extension_multilinear_bound.snoc_last_eq_appended_value]; exact integrality_under_hasse_derivative_property
    | cast u => rw [snoc_extension_multilinear_bound.snoc_cast_succ_eq_original]; exact h_sum_bound_5 u
  have hsN : s ∉ Finset.univ.image (snoc_extension_multilinear_bound.threshold_Y_S ν v) := by
    rw [Finset.mem_image]; rintro ⟨u, -, hu⟩; exact hs u hu.symm
  have nat_le_mul_height : ∀ x ∈ Finset.univ.image (snoc_extension_multilinear_bound.threshold_Y_S ν v), |(x : ℝ)| ≤ H := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨u, -, rfl⟩ := hx
    induction u using Fin.lastCases with
    | last =>
      rw [snoc_extension_multilinear_bound.snoc_last_eq_appended_value]
      rcases boolean_component_weight with h | h <;> rw [h] <;> norm_num <;> linarith
    | cast u => rw [snoc_extension_multilinear_bound.snoc_cast_succ_eq_original]; exact diff_helper u
  have hcard : (((Finset.univ.image (snoc_extension_multilinear_bound.threshold_Y_S ν v)).card : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 2) ^ 2 := by
    have h1 : (Finset.univ.image (snoc_extension_multilinear_bound.threshold_Y_S ν v)).card ≤ k + 1 :=
      Finset.card_image_le.trans (by simp)
    have h2 : ((Finset.univ.image (snoc_extension_multilinear_bound.threshold_Y_S ν v)).card : ℝ) ≤ k + 1 := by exact_mod_cast h1
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  refine prime_weight_structure.weight_exception_sum_bound.mono ω (inj_on_zmod_modulus_bound ω one_le_h nat_le_mul_height hsN h_exp_bound_35)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard h_log_nonneg_59) hΛ.le)
    fun P _ hP => ⟨fun a b hab => h_snoc_injective ?_, fun u hu => hs u ?_⟩
  · exact hP (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ b))) hab
  · exact (hP (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ u))) hu.symm)

theorem linear_log_bound_x_squared {T σ' lo snoc_extend S a P X : ℝ} (hT : 100 ≤ T) (h_sigma_exists : 0 ≤ σ') (h_lo_nonneg_2 : 0 ≤ lo) (hlo : lo ≤ σ' * T / 4)
    (hsn : snoc_extend ≤ T) (hS : S ≤ 4 * T ^ 2) (ha : a ≤ 6 * T ^ 2) (h_x_cubed_le : σ' * T * T ^ 4 ≤ X ^ 3)
    (h_snoc_nonneg : 0 ≤ snoc_extend) (h_j_bound_2 : ∀ A : ℝ, 0 ≤ A → 2 * A ≤ X ^ 3 → A ≤ P) :
    8 * snoc_extend * (σ' * S + lo * a) ≤ P := by
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have choice_2_aI1_n1_le_k0_2T := mul_le_mul_of_nonneg_left hS h_sigma_exists
  have choice_a_n1_bound := mul_le_mul_of_nonneg_left ha h_lo_nonneg_2
  have card_le_two_pow_T := mul_le_mul_of_nonneg_right hlo (show (0 : ℝ) ≤ 6 * T ^ 2 by positivity)
  have hI : σ' * S + lo * a ≤ 2 * (σ' * T ^ 3) := by
    have h5 : 0 ≤ σ' * T ^ 2 := by positivity
    have bounded_height_and_index_main_implication : σ' * T ^ 3 = T * (σ' * T ^ 2) := by ring
    have nonzero_weight_existence_main_implication_chains_2 : σ' * T / 4 * (6 * T ^ 2) = 3 / 2 * (σ' * T ^ 3) := by ring
    have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_right hT h5
    nlinarith only [choice_2_aI1_n1_le_k0_2T, choice_a_n1_bound, card_le_two_pow_T, h5, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2, reduction_coordinate_height_dichotomy]
  have hS0 : 0 ≤ 2 * (σ' * T ^ 3) := by positivity
  have c1 := mul_le_mul_of_nonneg_left hI (by positivity : (0 : ℝ) ≤ 8 * snoc_extend)
  have c2 := mul_le_mul_of_nonneg_right (show 8 * snoc_extend ≤ 8 * T by linarith) hS0
  refine c1.trans (c2.trans (h_j_bound_2 _ (by positivity) ?_))
  have h5 : 0 ≤ σ' * T ^ 4 := by positivity
  have bounded_rational_projection_from_linear_map : σ' * T * T ^ 4 = T * (σ' * T ^ 4) := by ring
  have nonzero_weight_existence_main_implication_chains_2 : 2 * (8 * T * (2 * (σ' * T ^ 3))) = 32 * (σ' * T ^ 4) := by ring
  have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_right hT h5
  nlinarith only [bounded_rational_projection_from_linear_map, nonzero_weight_existence_main_implication_chains_2, h5, reduction_coordinate_height_dichotomy, h_x_cubed_le]

end spectral_character_approximation.global_zeta_properties.injective_modular_avoidance
