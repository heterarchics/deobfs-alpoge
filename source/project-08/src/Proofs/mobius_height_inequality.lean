module
public import Proofs.collinear_cospherical_decomposition_2
import Proofs.finite_place_height_lemmas

public section

noncomputable section

namespace valuation_height_bounds_4.collinear_cospherical_decomposition

open NumberField Height IsDedekindDomain Real diophantine_approximation_height_bounds valuation_height_bounds_4.mordell_heights_and_laurent_derivatives finite_place_height_lemmas

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private lemma cross_ratio_three_point_formula {M : ℕ} [NeZero M] {e : Fin M → K} {x : K} (hx : ∀ a, x ≠ e a)
    {k : Fin M} (hk : e k ≠ e (k + 1)) :
    row_update_pair (e k) (e (k + 1)) (e (k + 2)) x = (inverse_differences e x k - inverse_differences e x (k + 2)) /
      (inverse_differences e x k - inverse_differences e x (k + 1)) := by
  have h0 := sub_ne_zero.mpr (hx k)
  have h1 := sub_ne_zero.mpr (hx (k + 1))
  have h2 := sub_ne_zero.mpr (hx (k + 2))
  have height_zero_one_bound := sub_ne_zero.mpr hk
  simp only [inverse_differences]
  rw [inverse_difference_identity_finite_place_height_lemmas (hx k) (hx (k + 2)), inverse_difference_identity_finite_place_height_lemmas (hx k) (hx (k + 1)), row_update_pair]
  field_simp

theorem mobius_height_inequality_main : mobius_height_inequality := by
  intro K _ _ M e e' x hM he hx
  have : NeZero M := ⟨by omega⟩
  set d : ℕ := Module.finrank ℚ K
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  set u := inverse_differences e x
  set P := ∏ᶠ v : FinitePlace K, indicator_weighted_abs_norm (both_saturated_and_x_close e e' x) (FinitePlace.maximalIdeal v)
  set S := ∏ᶠ v : FinitePlace K, indicator_weighted_abs_norm (both_saturated_and_x_exactly_close e e' x) (FinitePlace.maximalIdeal v)
  have hP1 : 1 ≤ P := one_le_finprod fun _ ↦ indicator_weighted_abs_norm_ge_one _ _
  have hS1 : 1 ≤ S := one_le_finprod fun _ ↦ indicator_weighted_abs_norm_ge_one _ _
  have hk := fin_mod_three_distinct (by omega) (M := M)
  have hu : u ≠ 0 := fun h ↦ inv_ne_zero (sub_ne_zero.mpr (hx 0)) (congrFun h 0)
  have hW : ∀ k, pairwise_difference_vector e x k ≠ 0 := fun k h ↦ by
    have h1 := congrFun h 1
    simp only [pairwise_difference_vector, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply,
      sub_eq_zero, inverse_differences, inv_inj, sub_right_inj] at h1
    exact (hk k).1 (he.1 h1)
  have hI0 : ∀ y : Fin 2 → K, ∀ v : InfinitePlace K, 0 ≤ ⨆ j, v (y j) :=
    fun y v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  have hinf : ∏ k, ∏ v : InfinitePlace K, (⨆ j, v (pairwise_difference_vector e x k j)) ^ v.mult ≤
      (2 ^ d * ∏ v : InfinitePlace K, (⨆ a, v (u a)) ^ v.mult) ^ M := by
    have h2 : (2 : ℝ) ^ d = ∏ v : InfinitePlace K, (2 : ℝ) ^ v.mult := by
      rw [Finset.prod_pow_eq_pow_sum, ← NumberField.totalWeight_eq_sum_mult,
        NumberField.totalWeight_eq_finrank]
    rw [Finset.prod_comm, h2, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun v _ ↦ Finset.prod_nonneg fun k _ ↦ pow_nonneg (hI0 _ v) _)
      fun v _ ↦ ?_
    rw [← mul_pow]
    refine (Finset.prod_le_prod₀ (fun k _ ↦ pow_nonneg (hI0 _ v) _) fun k _ ↦
      pow_le_pow_left₀ (hI0 _ v) (infinite_place_sup_bound e x v k) _).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfin : (∏ k, ∏ᶠ v : FinitePlace K, ⨆ j, v (pairwise_difference_vector e x k j)) * P ^ M ≤
      (∏ᶠ v : FinitePlace K, ⨆ a, v (u a)) ^ M * S ^ 3 := by
    have h_log_sum_bound : ∀ k, (fun v : FinitePlace K ↦ ⨆ j, v (pairwise_difference_vector e x k j)).HasFiniteMulSupport :=
      fun k ↦ sup_has_finite_mul_support_finite_place_height_lemmas (hW k)
    have transcendence_basis_implies_intermediate_field_generation := sup_has_finite_mul_support_finite_place_height_lemmas hu
    have hsP := finite_mul_support_of_indicator hx (both_saturated_and_x_close e e' x) fun Q ⟨hg, _, h⟩ ↦
      h.elim (fun hp ↦ ⟨0, by
        rw [Valuation.map_sub_eq_of_lt_left _ (by rw [(hg 0).1]; exact hp)]
        exact hp.ne'⟩) fun ⟨a, ha⟩ ↦ ⟨a, ha.ne⟩
    have hsS := finite_mul_support_of_indicator hx (both_saturated_and_x_exactly_close e e' x) fun Q ⟨_, _, a, ha⟩ ↦
      ⟨a, by simp [ha]⟩
    have field_ext_data : (fun v : FinitePlace K ↦ ∏ k, ⨆ j, v (pairwise_difference_vector e x k j)).HasFiniteMulSupport :=
      Function.HasFiniteMulSupport.prod h_log_sum_bound _
    have h_finite_place_fun : (fun v : FinitePlace K ↦
        indicator_weighted_abs_norm (both_saturated_and_x_close e e' x) (FinitePlace.maximalIdeal v) ^ M).HasFiniteMulSupport :=
      hsP.pow M
    have valuation_ring_eq : (fun v : FinitePlace K ↦ (⨆ a, v (u a)) ^ M).HasFiniteMulSupport := transcendence_basis_implies_intermediate_field_generation.pow M
    have h_germ_eq_s : (fun v : FinitePlace K ↦
        indicator_weighted_abs_norm (both_saturated_and_x_exactly_close e e' x) (FinitePlace.maximalIdeal v) ^ 3).HasFiniteMulSupport :=
      hsS.pow 3
    rw [prod_finprod_comm _ _ fun k _ ↦ h_log_sum_bound k, finprod_pow hsP, finprod_pow transcendence_basis_implies_intermediate_field_generation, finprod_pow hsS,
      ← finprod_mul_distrib field_ext_data h_finite_place_fun, ← finprod_mul_distrib valuation_ring_eq h_germ_eq_s]
    refine finprod_le_finprod₀ (field_ext_data.mul h_finite_place_fun)
      (fun v ↦ mul_nonneg (Finset.prod_nonneg fun k _ ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
        (pow_nonneg (zero_le_one.trans (indicator_weighted_abs_norm_ge_one _ _)) _))
      (valuation_ring_eq.mul h_germ_eq_s) fun v ↦ ?_
    obtain ⟨Q, rfl⟩ : ∃ Q, v = FinitePlace.mk Q := ⟨_, (FinitePlace.mk_maximalIdeal v).symm⟩
    simpa only [FinitePlace.maximalIdeal_mk] using main_inequality_M_ge_six hM hx Q
  have key : (∏ k, mulHeight (pairwise_difference_vector e x k)) * P ^ M ≤ (2 ^ d * mulHeight u) ^ M * S ^ 3 := by
    rw [Finset.prod_congr rfl fun k _ ↦ NumberField.mulHeight_eq (hW k), Finset.prod_mul_distrib,
      NumberField.mulHeight_eq hu, mul_assoc]
    calc _ ≤ (2 ^ d * ∏ v : InfinitePlace K, (⨆ a, v (u a)) ^ v.mult) ^ M *
          ((∏ᶠ v : FinitePlace K, ⨆ a, v (u a)) ^ M * S ^ 3) :=
          mul_le_mul hinf hfin (mul_nonneg (Finset.prod_nonneg fun k _ ↦ finprod_nonneg
            fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _) (by positivity))
            (pow_nonneg (mul_nonneg (by positivity)
              (Finset.prod_nonneg fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun _ ↦
                apply_nonneg _ _) _)) _)
      _ = _ := by ring
  have nonvanishing_log_representation : ∑ k, logHeight (pairwise_difference_vector e x k) + M * log P ≤
      M * (d * log 2 + logHeight u) + 3 * log S := by
    have H_product_rule : 0 < ∏ k, mulHeight (pairwise_difference_vector e x k) :=
      Finset.prod_pos fun k _ ↦ mulHeight_pos _
    have h := Real.log_le_log (mul_pos H_product_rule (by positivity)) key
    rw [Real.log_mul H_product_rule.ne' (by positivity), Real.log_prod
      fun k _ ↦ (mulHeight_pos _).ne', Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_mul (by positivity) (mulHeight_pos _).ne', Real.log_pow] at h
    simpa [logHeight_eq_log_mulHeight] using h
  have h_approx_bound_10 : ∀ k, ht (row_update_pair (e k) (e (k + 1)) (e (k + 2)) x) = logHeight (pairwise_difference_vector e x k) / d :=
    fun k ↦ by rw [cross_ratio_three_point_formula hx (he.1.ne (hk k).1), ht, logHeight₁_div_eq_logHeight]; rfl
  have hex : defect_at_b e e' x = logHeight u / d - log P / d := by
    rw [← sum_log_eq_log_finite_product]
    rfl
  have aeval_homogeneous_scaling_span_integrality_transcendence : exact_distance_height e e' x = log S / d := by
    rw [← sum_log_eq_log_finite_product]
    rfl
  have hsum : ∑ k, ht (row_update_pair (e k) (e (k + 1)) (e (k + 2)) x) ≤
      ∑ _k : Fin M, (defect_at_b e e' x + 3 * exact_distance_height e e' x / M + log 2) := by
    have omega1_relation : (0 : ℝ) < M := by positivity
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [h_approx_bound_10, hex, aeval_homogeneous_scaling_span_integrality_transcendence]
    rw [← Finset.sum_div, div_le_iff₀ hd]
    have fiber_product_construction : (M : ℝ) * (logHeight u / d - log P / d + 3 * (log S / d) / M + log 2) * d =
        M * (d * log 2 + logHeight u) + 3 * log S - M * log P := by
      field_simp
      ring
    linarith
  obtain ⟨k, -, hk'⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨k, k + 1, k + 2, (hk k).1, (hk k).2.1, (hk k).2.2, hk'⟩

end valuation_height_bounds_4.collinear_cospherical_decomposition
