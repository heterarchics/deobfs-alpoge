module

public import Proofs.zmod_tuple_bijections
public import Proofs.approximate_covering_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.filter_existence_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter


private theorem bounded_linear_combination_bound_bounded_combination_entropy_bounds {m : ℕ} (a : ℤ) (ha : |a| ≤ 2) (Z : Fin (m + 1) → ℤ) (R : ℤ)
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ j, |Z j| ≤ R) (l : Fin (m + 1)) : |binomial_power_matrix a Z l| ≤ (m + 1) * 4 ^ m * R := by
  have log_height_bound : ∀ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| ≤ 4 ^ m * R := by
    intro j
    have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.1 j.2
    have hc : (((j : ℕ).choose l : ℕ) : ℤ) ≤ 2 ^ m := by
      have := (Nat.choose_le_two_pow (j : ℕ) l).trans (Nat.pow_le_pow_right (by norm_num) hj)
      exact_mod_cast this
    have hp : |a| ^ ((j : ℕ) - l) ≤ 2 ^ m := by
      calc |a| ^ ((j : ℕ) - l) ≤ 2 ^ ((j : ℕ) - l) := pow_le_pow_left₀ (abs_nonneg a) ha _
        _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    calc (((j : ℕ).choose l : ℕ) : ℤ) * |a| ^ ((j : ℕ) - l) * |Z j| ≤ 2 ^ m * 2 ^ m * R := by
          apply mul_le_mul (mul_le_mul hc hp (by positivity) (by positivity)) (one_point_weighted_sum_probabilistic_independence_bounds j) (abs_nonneg _)
            (by positivity)
      _ = 4 ^ m * R := by rw [← mul_pow]; norm_num
  have hsum : binomial_power_matrix a Z l = ∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j := by
    simp [binomial_power_matrix, binomial_lower_triangular_matrix, Matrix.mulVec, dotProduct]
  rw [hsum]
  calc |∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j|
      ≤ ∑ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin (m + 1), 4 ^ m * R := Finset.sum_le_sum fun j _ => log_height_bound j
    _ = (m + 1) * 4 ^ m * R := by simp [Finset.sum_const, Finset.card_univ]; ring

private theorem bounded_partial_sum_bound {Φ : Type} {m : ℕ} (v : option_int_type) (boolean_component_weight : v = some (-1) ∨ v = some (-2) ∨ v = none)
    (i : ℕ) (x : Φ × Fin (m + 1) → ℤ) (F₀ : ℤ) (hF₀ : 0 ≤ F₀) (hx : ∀ α, |x α| ≤ F₀)
    (p : Φ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) :
    |filter_truncation v i x p| ≤ (m + 1) * 4 ^ m * F₀ := by
  rcases boolean_component_weight with rfl | rfl | rfl
  · exact bounded_linear_combination_bound_bounded_combination_entropy_bounds (-1) (by norm_num) _ F₀ (fun j => hx _) _
  · exact bounded_linear_combination_bound_bounded_combination_entropy_bounds (-2) (by norm_num) _ F₀ (fun j => hx _) _
  · have h1 : F₀ ≤ (m + 1) * 4 ^ m * F₀ := by
      have : (1 : ℤ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
      have : (1 : ℤ) ≤ (m + 1) * 4 ^ m := by nlinarith
      nlinarith
    exact (hx _).trans h1

private theorem entropy_upper_bound_single {κ m N : ℕ} [NeZero N] {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} {pairwise_ord_bounded : ℝ} (h1 : 1 ≤ pairwise_ord_bounded)
    (hR : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) (v : option_int_type) (boolean_component_weight : v = some (-1) ∨ v = some (-2) ∨ v = none)
    (i : ℕ) (X : product_finite_type → lifted_state 𝓔 N) (hX : uniform_random_variable X) :
    H (fun o => filter_truncation v i (lifted_eval 𝓔 N (X o))) ≤
      Real.log 2 + κ * (m + 1) * Real.log (3 * ((m + 1) * 4 ^ m * pairwise_ord_bounded)) := by
  classical
  set F₀ : ℤ := ⌊pairwise_ord_bounded⌋ with f_zero
  have h_floor_ge_one : 1 ≤ F₀ := Int.le_floor.mpr (by simpa using h1)
  have h_floor_le_2 : (F₀ : ℝ) ≤ pairwise_ord_bounded := Int.floor_le pairwise_ord_bounded
  have hx : ∀ x α, |lifted_eval 𝓔 N x α| ≤ F₀ := fun x α =>
    Int.le_floor.mpr (by rw [Int.cast_abs]; exact hR x α)
  set F : ℤ := (m + 1) * 4 ^ m * F₀ with h_theta_zero_linear
  have hmem : ∀ x p, filter_truncation v i (lifted_eval 𝓔 N x) p ∈ Finset.Icc (-F) F := by
    intro x p
    have h := bounded_partial_sum_bound v boolean_component_weight i (lifted_eval 𝓔 N x) F₀ (by omega) (hx x) p
    rw [abs_le] at h
    exact Finset.mem_Icc.mpr h
  let g : lifted_state 𝓔 N → (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ↥(Finset.Icc (-F) F)) :=
    fun x p => ⟨filter_truncation v i (lifted_eval 𝓔 N x) p, hmem x p⟩
  have h_local_analytic_frac : Loc (fun o => g (X o)) := Loc.comp hX.1 g
  have h_sum_elim_eq : H (fun o => filter_truncation v i (lifted_eval 𝓔 N (X o))) ≤ H (fun o => g (X o)) := by
    refine entropy_deterministic_map h_local_analytic_frac fun ω ω' h => ?_
    funext p
    have := congrArg Subtype.val (congrFun h p)
    simpa [g] using this
  have spectrum_map_composition_2 : 1 ≤ F := by
    have : (1 : ℤ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    have : (1 : ℤ) ≤ (m + 1) * 4 ^ m := by nlinarith
    nlinarith
  have h_card_icc : (((Finset.Icc (-F) F).card : ℕ) : ℤ) = 2 * F + 1 := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    ring
  have h_card_eq_2 : (((Finset.Icc (-F) F).card : ℕ) : ℝ) = 2 * (F : ℝ) + 1 := by exact_mod_cast h_card_icc
  have hdom : Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) ≤ κ * (m + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans (by simp))
  have hcard : Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ↥(Finset.Icc (-F) F)) =
      (Finset.Icc (-F) F).card ^ Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) := by
    rw [Fintype.card_fun, Fintype.card_coe]
  have h_ring : (F : ℝ) ≤ (m + 1) * 4 ^ m * pairwise_ord_bounded := by
    rw [h_theta_zero_linear]; push_cast
    exact mul_le_mul_of_nonneg_left h_floor_le_2 (by positivity)
  have u_lower_bound : (1 : ℝ) ≤ F := by exact_mod_cast spectrum_map_composition_2
  have hle : 2 * (F : ℝ) + 1 ≤ 3 * ((m + 1) * 4 ^ m * pairwise_ord_bounded) := by linarith
  have h_last_bound_3 : 0 ≤ Real.log (2 * (F : ℝ) + 1) := Real.log_nonneg (by linarith)
  have nonvanishing_log_representation := Real.log_le_log (by linarith) hle
  have card_le_bound : (Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) : ℝ) ≤ κ * (m + 1) := by
    exact_mod_cast hdom
  have hlc : Real.log (Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ↥(Finset.Icc (-F) F)) : ℝ) ≤
      κ * (m + 1) * Real.log (3 * ((m + 1) * 4 ^ m * pairwise_ord_bounded)) := by
    rw [hcard, Nat.cast_pow, Real.log_pow, h_card_eq_2]
    calc (Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) : ℝ) * Real.log (2 * (F : ℝ) + 1)
        ≤ (κ * (m + 1)) * Real.log (2 * (F : ℝ) + 1) := mul_le_mul_of_nonneg_right card_le_bound h_last_bound_3
      _ ≤ κ * (m + 1) * Real.log (3 * ((m + 1) * 4 ^ m * pairwise_ord_bounded)) :=
          mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)
  have hc0 : 0 ≤ Real.log (Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ↥(Finset.Icc (-F) F)) : ℝ) := by
    rw [hcard, Nat.cast_pow, Real.log_pow, h_card_eq_2]
    positivity
  have third_component_4 := entropy_bound_by_cardinality h_local_analytic_frac (fun _ => ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have zero_character_bounded_denominator := independent_family_measure.nonneg_modular_update_probability (fun ω => g (X ω) ≠ fun _ => ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have integral_valued_implies_bounded_denominator := independent_family_measure.probability_at_most_one (fun ω => g (X ω) ≠ fun _ => ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have hb := Real.binEntropy_le_log_two (p := probability_x (fun ω => g (X ω) ≠ fun _ => ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩))
  have hqc := mul_le_of_le_one_left hc0 integral_valued_implies_bounded_denominator
  linarith

theorem smul_bounded_existence : ∃ C : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {κ m N : ℕ} [NeZero N] (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (Θ pairwise_ord_bounded : ℝ),
    100 ≤ Θ → (κ : ℝ) ≤ Θ → (m : ℝ) ≤ Θ → (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ o : ℝ, 0 < o → o ≤ 1 → ∀ R : ℝ, Θ ^ C * (1 + Real.log o⁻¹) ≤ R →
    ∀ v : option_int_type, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (make_filter_object (w := w) m v (lifted_eval 𝓔 N))) R o := by
  refine ⟨8, ?_⟩
  intro w κ m N _ 𝓔 Θ pairwise_ord_bounded hΘ kappa_le_theta h_m_le_theta h_lifted_eval_bound h_log_pow_eq o ho h_eq_image R hR v boolean_component_weight
  set h_max_ord : ℝ := max pairwise_ord_bounded 1 with max_bound_def
  have h1 : 1 ≤ h_max_ord := le_max_right _ _
  have hR' : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ h_max_ord := fun x α => (h_lifted_eval_bound x α).trans (le_max_left _ _)
  have imaginary_part_lower : Real.log h_max_ord ≤ Θ ^ 2 := by
    rcases le_total pairwise_ord_bounded 1 with h | h
    · rw [max_bound_def, max_eq_right h, Real.log_one]; positivity
    · rw [max_bound_def, max_eq_left h]; exact h_log_pow_eq
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_nonneg_expression : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  set σ : ℝ := 3 * Θ ^ 2 with sigma_def
  have hσ : 1 ≤ σ := by nlinarith
  have hL : Real.log (3 * ((m + 1) * 4 ^ m * h_max_ord)) ≤ 2 * Θ ^ 2 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by linarith),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have a1 : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have a2 : Real.log ((m : ℝ) + 1) ≤ (m + 1) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have a3 : Real.log 4 ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have a_le_t_minus_invR_times_J_with_Q : (m : ℝ) * Real.log 4 ≤ m * 3 := mul_le_mul_of_nonneg_left (by linarith) hm0
    nlinarith
  have l_pos : 0 ≤ Real.log (3 * ((m + 1) * 4 ^ m * h_max_ord)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ (m + 1) * 4 ^ m := by nlinarith
    nlinarith
  have hH : ∀ X : product_finite_type → lifted_state 𝓔 N, uniform_random_variable X → ∀ i < m,
      H (fun o => filter_truncation v i (lifted_eval 𝓔 N (X o))) ≤ σ ^ 2 := by
    intro X hX i _
    refine (entropy_upper_bound_single h1 hR' v boolean_component_weight i X hX).trans ?_
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul kappa_le_theta (by linarith) (by positivity) (by linarith)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * ((m + 1) * 4 ^ m * h_max_ord)) ≤ Θ * (Θ + 1) * (2 * Θ ^ 2) :=
      mul_le_mul e1 hL l_pos (by positivity)
    have choice_q_H_pi_bound : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have eval_rename_sum_inr_eq_aeval_map : Θ * (Θ + 1) * (2 * Θ ^ 2) + 1 ≤ σ ^ 2 := by
      rw [sigma_def]; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4]
    linarith
  set δ : ℝ := o / (4 * (m + 1)) with h_det_eq_6
  have hδ : 0 < δ := by positivity
  have h_val_int_delta : δ * (4 * (m + 1)) = o := by rw [h_det_eq_6]; field_simp
  have hδ₁ : δ ≤ 1 := by nlinarith
  have h := spectral_character_approximation.morphism_structure.smul_bounded_existence (w := w) v (lifted_eval 𝓔 N) (mk_renaming_perm v) hσ hδ hδ₁ hH
  have h_aeval_eq_submodule : ((mk_renaming_perm v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [mk_renaming_perm]
  have h_nonneg_cast_2 : (0 : ℝ) ≤ ((mk_renaming_perm v : ℝ≥0) : ℝ) := (mk_renaming_perm v).2
  have h_sum_bound_3 : ((mk_renaming_perm v : ℝ≥0) : ℝ) * (m * δ) ≤ o := by
    have : (m : ℝ) * δ ≤ o / 4 := by nlinarith
    have h0 : 0 ≤ (m : ℝ) * δ := by positivity
    nlinarith
  have h_log_nonneg_34 : 0 ≤ Real.log o⁻¹ := Real.log_nonneg (one_le_inv₀ ho |>.mpr h_eq_image)
  have hensel_lift_eq : Real.log (σ / δ) = Real.log σ + Real.log (4 * (m + 1)) + Real.log o⁻¹ := by
    have : σ / δ = σ * (4 * (m + 1)) * o⁻¹ := by rw [h_det_eq_6]; field_simp
    rw [this, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  have h_main_agr_result : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have log_4_le_3 : Real.log (4 * ((m : ℝ) + 1)) ≤ 4 * (m + 1) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h_log_nonneg_13 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have h_log_nonneg_41 : 0 ≤ Real.log (4 * ((m : ℝ) + 1)) := Real.log_nonneg (by linarith)
  have h_poly_coeff_nonneg : 0 ≤ 1 + Real.log (σ / δ) := by rw [hensel_lift_eq]; positivity
  have hA : 1 + Real.log (σ / δ) ≤ 4 * Θ ^ 2 * (1 + Real.log o⁻¹) := by
    rw [hensel_lift_eq]; rw [sigma_def] at h_main_agr_result
    have : (1 : ℝ) ≤ 4 * Θ ^ 2 := by nlinarith
    nlinarith
  have hrange : ((mk_renaming_perm v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ R := by
    have ceiling_quotient_formula : 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (4 * Θ ^ 2 * (1 + Real.log o⁻¹)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have degree_formula_local_embedding_approximation : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (20 * σ * (4 * Θ ^ 2 * (1 + Real.log o⁻¹))) :=
      mul_le_mul h_m_le_theta ceiling_quotient_formula (by positivity) (by linarith)
    have unit_shift_lemma : ((mk_renaming_perm v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤
        4 * (Θ * (20 * σ * (4 * Θ ^ 2 * (1 + Real.log o⁻¹)))) :=
      mul_le_mul h_aeval_eq_submodule degree_formula_local_embedding_approximation (by positivity) (by norm_num)
    have pair_four_eq_neg_2 : 4 * (Θ * (20 * σ * (4 * Θ ^ 2 * (1 + Real.log o⁻¹)))) = 960 * Θ ^ 5 * (1 + Real.log o⁻¹) := by
      rw [sigma_def]; ring
    have pair_five_eq_inv : 960 * Θ ^ 5 ≤ Θ ^ 8 := by
      have : (960 : ℝ) ≤ Θ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 3]
      have h5 : (0 : ℝ) ≤ Θ ^ 5 := by positivity
      calc 960 * Θ ^ 5 ≤ Θ ^ 3 * Θ ^ 5 := mul_le_mul_of_nonneg_right this h5
        _ = Θ ^ 8 := by ring
    have bounded_isotropic_set_cardinality : 960 * Θ ^ 5 * (1 + Real.log o⁻¹) ≤ Θ ^ 8 * (1 + Real.log o⁻¹) :=
      mul_le_mul_of_nonneg_right pair_five_eq_inv (by positivity)
    linarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, step_function_threshold_probabilistic_independence_bounds.mono hu hrange, hd.trans h_sum_bound_3⟩

end spectral_character_approximation.Filter.filter_existence_bound
