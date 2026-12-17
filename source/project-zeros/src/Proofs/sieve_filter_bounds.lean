module

public import Proofs.cone_indicator_filter
public import Proofs.norm_locality_cone_indicator
public import Proofs.quadratic_form_distance_bounds
public import Proofs.independent_family_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.sieve_filter_construction

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.norm_locality_cone_indicator


section Bounds

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

private lemma sup_bound_from_pointwise {Γ : Type} [Fintype Γ] (y : approximation_data_field_sieve_construction w Γ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ X : product_finite_type → Γ, uniform_random_variable X → norm_from_origin (y.Y X) ≤ B) : matrix_word_data.y_common_value y ≤ B := by
  by_cases hX : ∃ X : product_finite_type → Γ, uniform_random_variable X
  · obtain ⟨X, h_det_unit⟩ := hX
    rw [matrix_word_data.y_common_value_witness y X h_det_unit]
    exact h X h_det_unit
  · simp [matrix_word_data.y_common_value, hX, hB]

private lemma single_filter_bound {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (hT : zmod_equidistribution_main.sieve_condition sc)
    (J : w.field_sieve_data sc q a) {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) : norm_from_origin (J.Y X) ≤ 2 * sc.T ^ (1 / 2000 : ℝ) := by
  have h := zmod_equidistribution_main.distance_bounds_composed_maps.quadratic_form_bound_distance_bounds_composed_maps hT J hX
  have valuation_subring_integral : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have hs : (sc.T ^ (1 / 2000 : ℝ)) ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral]
    norm_num
  have h0 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg valuation_subring_integral _
  nlinarith [norm_nonneg_normed_cone_structure_3 (J.Y X)]

private lemma linear_combination_filter_bound {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {B M : ℝ} (F : ∀ α, approximation_data_field_sieve_construction w (Γ α)) (c : σ → ℝ≥0) (hc : ∀ α, (c α : ℝ) ≤ M)
    (hF : ∀ α (Z : product_finite_type → Γ α), uniform_random_variable Z → norm_from_origin ((F α).Y Z) ≤ B) (X : product_finite_type → ∀ α, Γ α) (hX : uniform_random_variable X) :
    norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.smul (c α) (F α)).Y X) ≤ Fintype.card σ * (M * B) := by
  show norm_from_origin (span_of_finset_pairwise Finset.univ fun α => (c α) • (F α).Y fun o => X o α) ≤ _
  refine (finset_sum_norm_triangle _ _).trans ?_
  have proper_analytic_action_4 := ((indep_pi_iff (E := fun α o => X o α)).mp hX).1
  calc ∑ α, norm_from_origin (c α • (F α).Y fun o => X o α) ≤ ∑ _α : σ, M * B := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [norm_smul_nnreal]
        exact mul_le_mul (hc α) (hF α _ (proper_analytic_action_4 α)) (norm_nonneg_normed_cone_structure_3 _) (le_trans (NNReal.coe_nonneg _) (hc α))
    _ = Fintype.card σ * (M * B) := by simp

private lemma nat_sub_cast_le (m i : ℕ) : (((m : ℝ≥0) - (i : ℝ≥0) : ℝ≥0) : ℝ) ≤ m := by
  have h : (m : ℝ≥0) - (i : ℝ≥0) ≤ m := tsub_le_self
  exact_mod_cast h

private lemma multi_filter_bound {sc : sieve_parameter_context} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (hT : zmod_equidistribution_main.sieve_condition sc) (J : ∀ i, w.field_sieve_data sc (Q i) a) (v : option_int_type)
    (X : product_finite_type → ultrametric_germ_davenport (κ := κ) Q) (hX : uniform_random_variable X) :
    norm_from_origin ((filter_construction_from_bijective (κ := κ) J v).Y X) ≤ (Fintype.card (is_norm_on_R2 κ m) : ℝ) * (m * (2 * sc.T ^ (1 / 2000 : ℝ))) := by
  cases v with
  | some b =>
    exact linear_combination_filter_bound (fun α : is_norm_on_R2 κ m => (J α.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun α => (m : ℝ≥0) - (α.2 : ℕ))
      (fun α => nat_sub_cast_le m α.2) (fun α Z one_point_weighted_sum_probabilistic_independence_bounds => single_filter_bound hT (J α.2) one_point_weighted_sum_probabilistic_independence_bounds) (fun o => zmod_polynomial_update b (X o))
      (matrix_word_data.composition_preserves_property_predicate_height_bounds (bijective_implies_surjective_on_fintype (zmod_polynomial_update_bijective b)) X hX)
  | none =>
    exact linear_combination_filter_bound (fun α : is_norm_on_R2 κ m => (J (Fin.rev α.2)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
      (fun α => (m : ℝ≥0) - (α.2 : ℕ)) (fun α => nat_sub_cast_le m α.2)
      (fun α Z one_point_weighted_sum_probabilistic_independence_bounds => single_filter_bound hT (J (Fin.rev α.2)) one_point_weighted_sum_probabilistic_independence_bounds) (fun o => zmod_tuple_reverse_index (X o))
      (matrix_word_data.composition_preserves_property_predicate_height_bounds (bijective_implies_surjective_on_fintype bijective_index_reversal) X hX)

private lemma error_term_bound_sieve_filter_construction {sc : sieve_parameter_context} {g : Parameters} {ε Θ : ℝ} {r κ m N : ℕ} [NeZero N] {ϖ : ℝ≥0}
    {i₀ kl uniform_zero_bound C c : ℕ} (hS : lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound) (h_varpi_ge_forty : (40 : ℝ) ≤ ϖ)
    (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (hinj : Function.Injective (lifted_eval 𝓔 N)) {pairwise_ord_bounded : ℝ}
    (h_lifted_eval_bound : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) (nonvanishing_log_representation : Real.log pairwise_ord_bounded ≤ Θ ^ 2) (R : ℕ)
    (X : product_finite_type → lifted_state 𝓔 N) (h_det_unit : uniform_random_variable X) : norm_from_origin ((filter_refinement (w := w) 𝓔 N ϖ R).Y X) ≤ Θ ^ 4 := by
  have hΘ := hS.hundred_le_Theta
  have v_positive : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
  have h_kappa_ge_one : 1 ≤ κ := by
    rw [hS.kappa_threshold]
    exact Nat.one_le_iff_ne_zero.mpr (by
      have := hS.ε_pos
      exact (Nat.ceil_pos.mpr (by positivity)).ne')
  have r_nonneg : 0 ≤ pairwise_ord_bounded :=
    le_trans (abs_nonneg _) (h_lifted_eval_bound (X (Classical.arbitrary product_finite_type)) (⟨0, h_kappa_ge_one⟩, 0))
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.m_le_r) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.kappa_le_theta_3
  have h_log_two_nonneg : Real.log (2 * pairwise_ord_bounded + 1) ≤ 2 * Θ ^ 2 := by
    rcases le_or_gt pairwise_ord_bounded 1 with h1 | h1
    · have : Real.log (2 * pairwise_ord_bounded + 1) ≤ Real.log 3 := Real.log_le_log (by linarith) (by linarith)
      have h3 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      nlinarith
    · have h3 : Real.log (2 * pairwise_ord_bounded + 1) ≤ Real.log 3 + Real.log pairwise_ord_bounded := by
        rw [← Real.log_mul (by norm_num) (by linarith)]
        exact Real.log_le_log (by linarith) (by linarith)
      have h4 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      nlinarith
  have h_claim_5 : (0 : ℝ) < Fintype.card (lifted_state 𝓔 N) := by
    have : Nonempty (lifted_state 𝓔 N) := ⟨X (Classical.arbitrary product_finite_type)⟩
    exact_mod_cast Fintype.card_pos
  have hL : Real.log (Fintype.card (lifted_state 𝓔 N)) ≤ 4 * Θ ^ 4 := by
    have hc := card_bound_injective_eval 𝓔 hinj h_lifted_eval_bound r_nonneg
    have h1 : Real.log (Fintype.card (lifted_state 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * pairwise_ord_bounded + 1) := by
      rw [← Real.log_pow]
      exact Real.log_le_log h_claim_5 hc
    have h2 : ((κ * (m + 1) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
      push_cast
      nlinarith
    have h3 : 0 ≤ Real.log (2 * pairwise_ord_bounded + 1) := Real.log_nonneg (by linarith)
    calc Real.log (Fintype.card (lifted_state 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * pairwise_ord_bounded + 1) := h1
      _ ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) := mul_le_mul h2 h_log_two_nonneg h3 (by positivity)
      _ = 4 * Θ ^ 4 := by ring
  have hsq : √(Real.log (Fintype.card (lifted_state 𝓔 N))) ≤ 2 * Θ ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hF : ∀ v (Y : product_finite_type → lifted_state 𝓔 N), uniform_random_variable Y → norm_from_origin ((make_filter_object (w := w) m v (lifted_eval 𝓔 N)).Y Y) ≤ 2 * Θ ^ 3 := by
    intro v Y hY
    refine (construction_norm_log_bound_sieve_constructions v (lifted_eval 𝓔 N) Y hY).trans ?_
    calc (m : ℝ) * √(Real.log (Fintype.card (lifted_state 𝓔 N))) ≤ Θ * (2 * Θ ^ 2) :=
          mul_le_mul hm hsq (Real.sqrt_nonneg _) (by linarith)
      _ = 2 * Θ ^ 3 := by ring
  have hH := approximation_norm_bound_sieve_constructions v_positive R (fun v => make_filter_object (w := w) m v (lifted_eval 𝓔 N)) hF X h_det_unit
  have h_k_g_snd : norm_from_origin ((filter_refinement (w := w) 𝓔 N ϖ R).Y X) ≤ norm_from_origin ((filter_construction_sieve_constructions_2 (w := w) 𝓔 N ϖ R).Y X) :=
    tower_truncation_norm_le _ h_det_unit.1 ((filter_construction_sieve_constructions_2 (w := w) 𝓔 N ϖ R).fix X h_det_unit)
  have hb : norm_from_origin ((filter_refinement (w := w) 𝓔 N ϖ R).Y X) ≤ Θ ^ 4 := by
    have h_sq_le_pow4 : (2 : ℝ) / ϖ + 22 / ϖ ≤ 1 := by
      rw [show (2 : ℝ) / ϖ + 22 / ϖ = 24 / ϖ by ring, div_le_one (by linarith)]
      linarith
    have : norm_from_origin ((filter_construction_sieve_constructions_2 (w := w) 𝓔 N ϖ R).Y X) ≤ 3 * ((4 * (2 * Θ ^ 3) + 2 / ϖ) + 22 / ϖ) := hH
    have theta_cubed_bound : 1 ≤ Θ ^ 3 := one_le_pow₀ (by linarith)
    have h4 : Θ ^ 4 = Θ * Θ ^ 3 := by ring
    have h5 : 100 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right hΘ (by linarith)
    linarith
  exact hb

private lemma final_product_inequality {sc : sieve_parameter_context} {Θ a b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) (hΘ : 100 ≤ Θ)
    (house_pow_le_pow_house : Θ ^ 2916 ≤ sc.T) (ha : a ≤ 48 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) + 2) (hb : b ≤ Θ ^ 4) :
    zmod_equidistribution_main.sieve_decay_power sc 5 * (1 + a + b) ≤ 1 := by
  have h_t_pos_2 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have analytic_approx : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
  have h_scaled_bound_le_threshold : Θ ≤ sc.T ^ (1 / 2916 : ℝ) := by
    have h1 : (Θ ^ 2916 : ℝ) ^ (1 / 2916 : ℝ) ≤ sc.T ^ (1 / 2916 : ℝ) :=
      Real.rpow_le_rpow (by positivity) house_pow_le_pow_house (by norm_num)
    have h2 : (Θ ^ 2916 : ℝ) ^ (1 / 2916 : ℝ) = Θ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_cast_nonneg_4]
      norm_num
    linarith
  have h_submodule_pow_le : ∀ k : ℕ, Θ ^ k ≤ sc.T ^ ((k : ℝ) / 2916) := by
    intro k
    have h1 : Θ ^ k ≤ (sc.T ^ (1 / 2916 : ℝ)) ^ k := pow_le_pow_left₀ h_cast_nonneg_4 h_scaled_bound_le_threshold k
    have h2 : (sc.T ^ (1 / 2916 : ℝ)) ^ k = sc.T ^ ((k : ℝ) / 2916) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_t_pos_2.le]
      congr 1
      ring
    linarith
  set x := sc.T ^ (1 / 486 : ℝ) with hx
  have h3 : Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) ≤ x := by
    have h1 := h_submodule_pow_le 3
    have h2 : sc.T ^ (((3 : ℕ) : ℝ) / 2916) * sc.T ^ (1 / 2000 : ℝ) ≤ x := by
      rw [← Real.rpow_add h_t_pos_2]
      exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) h2
  have h4 : Θ ^ 4 ≤ x :=
    le_trans (h_submodule_pow_le 4) (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))
  have h_mul_le_22 : (52 : ℝ) ≤ x := by
    have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 486 : ℝ) ≤ x := Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 486 : ℝ) = (10 : ℝ) ^ (((5000 : ℕ) : ℝ) * (1 / 486 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have h3 : (10 : ℝ) ^ ((2 : ℕ) : ℝ) ≤ (10 : ℝ) ^ (((5000 : ℕ) : ℝ) * (1 / 486 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_natCast] at h3
    linarith
  have hxx : x * x = sc.T ^ ((1 / 3 : ℝ) ^ 5) := by
    rw [hx, ← Real.rpow_add h_t_pos_2]
    norm_num
  have h_sum_bound_3 : zmod_equidistribution_main.sieve_decay_power sc 5 = (x * x)⁻¹ := by
    rw [hxx]
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [Real.rpow_neg h_t_pos_2.le]
  have hx0 : 0 < x := by linarith
  have hsum : 1 + a + b ≤ x * x := by nlinarith
  rw [h_sum_bound_3, inv_mul_le_iff₀ (by positivity)]
  linarith

end Bounds

theorem main_sieve_theorem_sieve_filter_construction (hH : uniform_nonempty_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], (∀ i, pairwise_ord_bounded * (g.β * sc.T) ^ c ≤ Q' i) →
      (∀ i, sc.T ^ (1 / 2000 : ℝ) ≤ Real.log (Q' i)) → (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ c) Q' →
    ∀ six_condition_conjunction_structure : ∀ i, w.field_sieve_data sc (Q' i) (Cone.truncate_at_j m ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator 1)),
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    zmod_equidistribution_main.sieve_decay_power sc 5 * (1 + matrix_word_data.y_common_value (sieve_construction (κ := κ) six_condition_conjunction_structure ϖ R') + matrix_word_data.y_common_value (filter_refinement (w := w) 𝓔 N ϖ R)) ≤ 1 := by
  refine ⟨0, 2916, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS 𝓔 hinj pairwise_ord_bounded h_lifted_eval_bound nonvanishing_log_representation Q' _ _ _ _ _ six_condition_conjunction_structure R _ _ R' _ _
  have hT := hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have hΘ := hS.hundred_le_Theta
  have hβ : (100 : ℝ) ≤ g.β := by
    have hw := hE.beta_T_bounds.2.2.2.1
    have := sc.sc_T_lower_bound
    have : sc.T ≤ sc.T ^ 2916 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have h_varpi_ge_forty : (40 : ℝ) ≤ ϖ := by
    rw [hS.approx_weight_eq]
    have : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.h_eta_pos_4; positivity)
    nlinarith
  have v_positive : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.m_le_r) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.kappa_le_theta_3
  have hs0 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have hF : ∀ v (Y : product_finite_type → ultrametric_germ_davenport (κ := κ) Q'), uniform_random_variable Y →
      norm_from_origin ((filter_construction_from_bijective (κ := κ) six_condition_conjunction_structure v).Y Y) ≤ 4 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) := by
    intro v Y hY
    refine (multi_filter_bound hT six_condition_conjunction_structure v Y hY).trans ?_
    have hK : (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ 2 * Θ ^ 2 := by
      simp only [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
      push_cast
      nlinarith
    have hM : (m : ℝ) * (2 * sc.T ^ (1 / 2000 : ℝ)) ≤ Θ * (2 * sc.T ^ (1 / 2000 : ℝ)) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    calc (Fintype.card (is_norm_on_R2 κ m) : ℝ) * (m * (2 * sc.T ^ (1 / 2000 : ℝ)))
        ≤ 2 * Θ ^ 2 * (Θ * (2 * sc.T ^ (1 / 2000 : ℝ))) :=
          mul_le_mul hK hM (by positivity) (by positivity)
      _ = 4 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) := by ring
  have hxi : matrix_word_data.y_common_value (sieve_construction (κ := κ) six_condition_conjunction_structure ϖ R') ≤ 48 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) + 2 := by
    refine sup_bound_from_pointwise _ (by positivity) fun X hX => ?_
    have h1 := approximation_norm_bound_sieve_constructions v_positive R' (filter_construction_from_bijective (κ := κ) six_condition_conjunction_structure) hF X hX
    have h2 : norm_from_origin ((sieve_construction (κ := κ) six_condition_conjunction_structure ϖ R').Y X) ≤ norm_from_origin ((scaled_combination_filter ϖ R' (filter_construction_from_bijective (κ := κ) six_condition_conjunction_structure)).Y X) :=
      tower_truncation_norm_le _ hX.1 ((scaled_combination_filter ϖ R' (filter_construction_from_bijective (κ := κ) six_condition_conjunction_structure)).fix X hX)
    have h3 : (72 : ℝ) / ϖ ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h4 : 3 * ((4 * (4 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ)) + 2 / ϖ) + 22 / ϖ) =
        48 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) + 72 / ϖ := by ring
    linarith
  have hum : matrix_word_data.y_common_value (filter_refinement (w := w) 𝓔 N ϖ R) ≤ Θ ^ 4 :=
    sup_bound_from_pointwise _ (by positivity) fun X hX => error_term_bound_sieve_filter_construction hS h_varpi_ge_forty 𝓔 hinj h_lifted_eval_bound nonvanishing_log_representation R X hX
  exact final_product_inequality hT.1 hΘ hS.theta_power_le_threshold hxi hum

end spectral_character_approximation.Filter.sieve_filter_construction
