import Proofs.field_jacobian_criterion_3
import Proofs.nonarchimedean_coprime_valuation

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open Polynomial NumberField Module bounded_height_framework.One

private theorem scalar_mul_linearity_field_jacobian_criterion_main {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] {d : ℕ}
    (x₀ : F) (π : k) (u : Fin d → k) : sc_bound_coefficient x₀ (π • u) = algebraMap k F π * sc_bound_coefficient x₀ u := by
  have hsum : (∑ i, C ((π • u) i) * X ^ (i : ℕ)) = π • ∑ i, C (u i) * X ^ (i : ℕ) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, C_mul, smul_eq_C_mul, mul_assoc]
  simp only [sc_bound_coefficient]
  rw [hsum, map_smul, map_smul, Algebra.smul_def]
  ring

private theorem polynomial_eval_scalar_mul {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k) (π : k) (f : MvPolynomial (Fin d) ℚ) :
    partial_derivative_log_ratio t (π • u) f = π * partial_derivative_log_ratio t u f := by
  simp only [partial_derivative_log_ratio, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem polynomial_eval_vanishes_on_kernel {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k) (f : MvPolynomial (Fin d) ℚ)
    (h : MvPolynomial.aeval t f = 0) : partial_derivative_log_ratio t u f = 0 := by
  simp only [partial_derivative_log_ratio, h, div_zero]

private theorem finite_place_is_nonarchimedean_field_jacobian_criterion_main_2 {K : Type} [Field K] [NumberField K] (v : FinitePlace K) :
    IsNonarchimedean v.1 :=
  fun x y => v.add_le x y

private theorem finite_place_int_le_one_valuation_height_bounds_5 {K : Type} [Field K] [NumberField K] (v : FinitePlace K) (n : ℤ) :
    v (n : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := v.1) (by simp) (by simp) (fun a => by simp)
    (finite_place_is_nonarchimedean_field_jacobian_criterion_main_2 v)

theorem is_field_jacobian_criterion_main : subchain_one_dependencies := by
  intro hSB h_prob k F _ _ _ _ _ d x₀ P w π u c e hd hx0 hx1 h_lies_over_5 hπ h_intro_b hc hint
  obtain ⟨m, hm, sup_tangent_det_pos⟩ := h_lies_over_5
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  set N : ℝ := ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)
  have valuation_bound_submodule_2 : 0 < N := zero_lt_one.trans hN1
  have h_p_nonneg : ∀ z : F, 0 ≤ P z := fun z => P.1.nonneg z
  have h_weight_nonneg : ∀ z : k, 0 ≤ w z := fun z => w.1.nonneg z
  have group_action_jet_smoothness : P (sc_bound_coefficient x₀ u) * P (algebraMap k F π) = P (sc_bound_coefficient x₀ (π • u)) := by
    rw [scalar_mul_linearity_field_jacobian_criterion_main, map_mul, mul_comm]
  by_cases pi_ne_zero_2 : π = 0
  · have h0 : P (algebraMap k F π) = 0 := by simp [pi_ne_zero_2]
    simp only [h0, mul_zero]
    have hb : 0 ≤ min (P x₀) (P (1 - x₀)) := le_min (h_p_nonneg _) (h_p_nonneg _)
    exact ⟨mul_nonneg (pow_nonneg (by positivity) _) hb, fun _ _ _ _ => ⟨hb, fun _ => zero_lt_one⟩⟩
  have h_w_eq_inv : w π = N⁻¹ := by
    rw [(h_prob k w).1 π pi_ne_zero_2, hπ, zpow_neg_one]
  obtain ⟨γ, hγ⟩ := h_intro_b π
  have hbound : ∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      P.1 (algebraMap k F (partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) (π • u) f)) ≤ 1 := by
    intro f hf
    change P _ ≤ 1
    rw [polynomial_eval_scalar_mul, sup_tangent_det_pos]
    refine pow_le_one₀ (h_weight_nonneg _) ?_
    by_cases ha : MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f = 0
    · simp [polynomial_eval_vanishes_on_kernel _ _ _ ha]
    have h := hint f hf ha
    set L := partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) u f
    set o : ℤ := order w ((d.factorial : k) ^ e * MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f)
    have hL : w L ≤ N := by
      calc w L = w ((L - c * o) + c * o) := by rw [sub_add_cancel]
        _ ≤ max (w (L - c * o)) (w (c * o)) := w.add_le _ _
        _ ≤ N := by
          refine max_le (h.trans hN1.le) ?_
          rw [map_mul]
          calc w c * w (o : k) ≤ N * 1 :=
                mul_le_mul hc (finite_place_int_le_one_valuation_height_bounds_5          w o) (h_weight_nonneg _) valuation_bound_submodule_2.le
            _ = N := mul_one N
    rw [map_mul, h_w_eq_inv]
    calc N⁻¹ * w L ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hL (inv_nonneg.2 valuation_bound_submodule_2.le)
      _ = 1 := inv_mul_cancel₀ valuation_bound_submodule_2.ne'
  obtain ⟨h1, h2⟩ := hSB k F P.1 d x₀ (π • u) γ hd hx0 hx1 hγ (Or.inl (finite_place_is_nonarchimedean_field_jacobian_criterion_main_2 P)) hbound
  refine ⟨by rw [group_action_jet_smoothness]; exact h1, fun q hq h_q_in_omega_set h_pow_bound_3 => ?_⟩
  obtain ⟨h_abs_bound_3, h2b⟩ := h2 q hq h_q_in_omega_set h_pow_bound_3
  refine ⟨by rw [group_action_jet_smoothness]; exact h_abs_bound_3, fun hx => ?_⟩
  rw [group_action_jet_smoothness]
  have factorial_eq_one_x : P (d.factorial : F) = 1 :=
    bounded_height_framework.field_jacobian_criterion_main.nonarchimedean_coprime_valuation_result F P.1 q d.factorial hq (finite_place_is_nonarchimedean_field_jacobian_criterion_main_2 P) h_pow_bound_3
      (by rw [hq.dvd_factorial, not_le]; exact h_q_in_omega_set)
  have h_factorial_eq_one : w (d.factorial : k) = 1 := by
    have h := sup_tangent_det_pos (d.factorial : k)
    rw [map_natCast, factorial_eq_one_x] at h
    exact (pow_eq_one_iff_of_nonneg (h_weight_nonneg _) hm.ne').1 h.symm
  refine h2b (N ^ m) (π * c) (one_lt_pow₀ hN1 hm.ne') ?_ ?_ hx
  · change P _ ≤ 1
    rw [sup_tangent_det_pos, map_mul, h_w_eq_inv]
    refine pow_le_one₀ (mul_nonneg (inv_nonneg.2 valuation_bound_submodule_2.le) (h_weight_nonneg _)) ?_
    calc N⁻¹ * w c ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hc (inv_nonneg.2 valuation_bound_submodule_2.le)
      _ = 1 := inv_mul_cancel₀ valuation_bound_submodule_2.ne'
  intro f hf ha
  have add_order_eq_n_2 : order w ((d.factorial : k) ^ e * MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f) =
      order w (MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f) := by
    have kernel_nonzero : (d.factorial : k) ^ e * MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 d.factorial_ne_zero)) ha
    have boolean_component_weight := (h_prob k w).1 _ kernel_nonzero
    rw [map_mul, map_pow, h_factorial_eq_one, one_pow, one_mul, (h_prob k w).1 _ ha] at boolean_component_weight
    have := zpow_right_injective₀ valuation_bound_submodule_2 hN1.ne' boolean_component_weight
    omega
  refine ⟨order w (MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f), ?_, ?_⟩
  · change P _ = _
    rw [sup_tangent_det_pos, (h_prob k w).1 _ ha, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  · change P _ < 1
    have h := hint f hf ha
    rw [polynomial_eval_scalar_mul, sup_tangent_det_pos, show π * partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) u f -
        π * c * (order w (MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f) : k) = π * (partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) u f -
        c * (order w ((d.factorial : k) ^ e * MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f) : k)) by rw [add_order_eq_n_2]; ring,
      map_mul, h_w_eq_inv]
    refine pow_lt_one₀ (mul_nonneg (inv_nonneg.2 valuation_bound_submodule_2.le) (h_weight_nonneg _)) ?_ hm.ne'
    calc N⁻¹ * w _ ≤ N⁻¹ * 1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 valuation_bound_submodule_2.le)
      _ = N⁻¹ := mul_one _
      _ < 1 := inv_lt_one_of_one_lt₀ hN1

end bounded_height_framework.field_jacobian_criterion_main
