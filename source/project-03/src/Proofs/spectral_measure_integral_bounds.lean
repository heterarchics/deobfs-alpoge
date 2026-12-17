module

public import Proofs.inner_product_convergence_2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence.Spec
open normed_smul_metric_space katet_metric_space full_equivalence_data lp2_nonneg_cone_analysis
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : full_equivalence_data a} {lo : ℝ} (S : Spec X lo) (hlo : 0 < lo)
instance : IsFiniteMeasure S.n := S.fin
include hlo

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] S in
theorem lo_le_p_mul_lo : lo ≤ p * lo := le_mul_of_one_le_left hlo.le (by exact_mod_cast (Fact.out : p.Prime).one_le)
theorem inverse_is_integrable : good_sequence_properties S.n fun x => x⁻¹ :=
  .bounded_measurable_implies_lp2_nonneg measurable_inv lo⁻¹ (S.supp.mono fun _ hx =>
    ⟨inv_nonneg.2 (hlo.le.trans hx.1), inv_anti₀ hlo hx.1⟩)

theorem lower_bound_integral_inequality {δ t : ℝ} (ht : t ∈ Icc lo (p * lo)) {ψ} (hψ : good_sequence_properties S.n ψ)
    (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    cross_ratio_def X (S.J.I fun x => x⁻¹) (S.J.I ψ) - (f_zero_distance X (S.J.I ψ) - f_zero_distance (S.J.I fun x => x⁻¹) (S.J.I ψ)) / 2 ≤
      (lo ^ 2)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have height_of_finite_family_nonneg : 0 < t := hlo.trans_le ht.1
  have hz := S.inverse_is_integrable hlo
  let c : ℝ≥0 := (p * t).toNNReal⁻¹
  have hc : (c : ℝ) = (p * t)⁻¹ := by simp only [c, NNReal.coe_inv, Real.coe_toNNReal _ (mul_pos hp height_of_finite_family_nonneg).le]
  have hr := (indicator_measure_bound (n := S.n) (p := p) t).smul c
  have h_log_deriv_eq : (fun x => c * hensel_derivative_val_one_factorization p t x) ≤ᵐ[S.n] fun x => x⁻¹ := S.supp.mono fun x hx => by
    have hx0 := hlo.trans_le hx.1
    simp only [hensel_derivative_val_one_factorization, hc]
    split_ifs with h
    · rw [mul_inv_rev, inv_mul_cancel_right₀ hp.ne']
      exact inv_anti₀ hx0 h
    · rw [mul_one]
      exact inv_anti₀ hx0 (hx.2.trans (mul_le_mul_of_nonneg_left ht.1 hp.le))
  have hle := (S.upper t ht.1).smul c
  rw [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2, inv_mul_cancel₀ (Real.toNNReal_pos.2 (mul_pos hp height_of_finite_family_nonneg)).ne', full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2] at hle
  obtain ⟨D, hD⟩ := hle.congr (equiv_symm_inner_product_convergence (S.J.equivalence_preserved_under_scaling c (indicator_measure_bound t) hr (.of_forall fun _ => rfl))) (equiv_refl_inner_product_convergence X)
  have hC := S.J.integral_additive hr (hz.sub_2 hr h_log_deriv_eq) hz (.of_forall fun x => by ring)
  have h := triangle_inequality_bound_inner_product_convergence hD hC (S.base hz).symm (S.J.compat hr hψ) (S.base hψ).symm (S.J.compat hz hψ)
  rw [S.J.inner_product_form (hz.sub_2 hr h_log_deriv_eq) hψ] at h
  refine (sub_le_iff_le_add'.2 h).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae ((hz.sub_2 hr h_log_deriv_eq).linear_gaussian_integrable hψ) (hψ.integrable_2.const_mul _) ?_
  filter_upwards [hs, S.supp, hψ.2] with x h₁ h₂ h₃
  by_cases h0 : ψ x = 0
  · simp [h0]
  refine mul_le_mul_of_nonneg_right ?_ h₃
  obtain ⟨h₄, h₅⟩ := h₁ h0
  have hx0 := hlo.trans_le h₂.1
  rw [hensel_derivative_val_one_factorization, ite_eq_left h₅, hc, mul_inv_rev, inv_mul_cancel_right₀ hp.ne', inv_sub_inv hx0.ne' height_of_finite_family_nonneg.ne',
    inv_mul_eq_div]
  refine div_le_div₀ (by linarith) (by linarith) (by positivity) ?_
  rw [sq]
  exact mul_le_mul h₂.1 ht.1 hlo.le hx0.le

theorem inverse_le_X : Le (S.J.I fun x => x⁻¹) X := by
  have hz := S.inverse_is_integrable hlo
  refine le_criterion (S.base hz) (sub_nonpos.1 (local_bound_with_delta_implies_nonpositive (lo_le_p_mul_lo hlo) one_pos S.supp
    (fun ψ => cross_ratio_def X (S.J.I fun x => x⁻¹) (S.J.I ψ) - (f_zero_distance X (S.J.I ψ) - f_zero_distance (S.J.I fun x => x⁻¹) (S.J.I ψ)) / 2)
    (fun φ ψ χ hφ hψ hχ h => ?_) (fun δ _ t ht ψ hψ hs => S.lower_bound_integral_inequality hlo ht hψ hs) hz))
  have hs := S.J.integral_additive hφ hψ hχ (.of_forall h)
  have h₁ := cross_ratio_subadditive_Y hs X (S.J.I fun x => x⁻¹)
  have h₂ := between_inner_additivity hs (S.base hφ) (S.base hψ)
  have h₃ := between_inner_additivity hs (S.J.compat hφ hz) (S.J.compat hψ hz)
  linarith

omit hlo in
theorem scaled_integral_inequality_spectral_measure_bounds_2 {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ p * lo) {W} (hX : all_four_evals_vanish X W) (h : all_four_evals_vanish (S.J.I (hensel_derivative_val_one_factorization p s)) W) :
    s * f_zero_distance X W ≤ f_zero_distance (S.J.I (hensel_derivative_val_one_factorization p s)) W := by
  have := (S.lower s hs).distance_monotone_le (le_smul_left hX _) h
  rwa [inner_product_smul_left_inner_product_convergence, Real.coe_toNNReal _ h0] at this

theorem upper_bound_integral_inequality {δ t : ℝ} (hδ : δ ∈ Ioo 0 (lo / 2)) (ht : t ∈ Icc lo (p * lo)) {ψ} (hψ : good_sequence_properties S.n ψ)
    (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    f_zero_distance X (S.J.I ψ) - f_zero_distance (S.J.I fun x => x⁻¹) (S.J.I ψ) ≤ (lo / 2 * lo)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hz := S.inverse_is_integrable hlo
  have hs0 : lo / 2 < t - δ := by linarith [hδ.2, ht.1]
  have hs1 : 0 < t - δ := by linarith
  have h₁ := S.scaled_integral_inequality_spectral_measure_bounds_2 hs1.le (by linarith [hδ.1, ht.2]) (S.base hψ).symm (S.J.compat (indicator_measure_bound _) hψ)
  rw [← le_inv_mul_iff₀ hs1, S.J.inner_product_form (indicator_measure_bound _) hψ, ← integral_const_mul] at h₁
  have i₁ := ((indicator_measure_bound (n := S.n) (p := p) (t - δ)).linear_gaussian_integrable hψ).const_mul (t - δ)⁻¹
  refine (sub_le_sub_right h₁ _).trans ?_
  rw [S.J.inner_product_form hz hψ, ← integral_sub i₁ (hz.linear_gaussian_integrable hψ), ← integral_const_mul]
  refine integral_mono_ae (i₁.sub (hz.linear_gaussian_integrable hψ)) (hψ.integrable_2.const_mul _) ?_
  filter_upwards [hs, S.supp, hψ.2] with x h₁ h₂ h₃
  by_cases h0 : ψ x = 0
  · simp [h0]
  obtain ⟨h₄, h₅⟩ := h₁ h0
  have hx0 := hlo.trans_le h₂.1
  rw [hensel_derivative_val_one_factorization, ite_eq_right h₄.not_ge, one_mul, ← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ h₃
  rw [inv_sub_inv hs1.ne' hx0.ne', inv_mul_eq_div]
  exact div_le_div₀ hδ.1.le (by linarith) (by positivity) (mul_le_mul hs0.le h₂.1 hlo.le hs1.le)

theorem inverse_equiv_X : Eqv (S.J.I fun x => x⁻¹) X := by
  have hz := S.inverse_is_integrable hlo
  have a₁ : good_sequence_properties S.n fun _ => 1 := .const zero_le_one
  have h₁ := local_bound_with_delta_implies_nonpositive (lo_le_p_mul_lo hlo) (half_pos hlo) S.supp
    (fun ψ => f_zero_distance X (S.J.I ψ) - f_zero_distance (S.J.I fun x => x⁻¹) (S.J.I ψ)) (fun φ ψ χ hφ hψ hχ h => by
      have hs := S.J.integral_additive hφ hψ hχ (.of_forall h)
      have h₂ := between_inner_additivity hs (S.base hφ) (S.base hψ)
      have h₃ := between_inner_additivity hs (S.J.compat hφ hz) (S.J.compat hψ hz)
      linarith) (fun δ hδ t ht ψ hψ hs => S.upper_bound_integral_inequality hlo hδ ht hψ hs) a₁
  obtain ⟨O, hO⟩ := S.inverse_le_X hlo
  have valuation_char : ∀ {ψ}, good_sequence_properties S.n ψ → all_four_evals_vanish O (S.J.I ψ) := fun hψ => hO.triangle_mem_left_third (S.J.compat hz hψ) (S.base hψ).symm
  have h₂ := hO.f_zero_distance (S.J.compat hz a₁) (valuation_char a₁)
  have h₃ := S.scaled_integral_inequality_spectral_measure_bounds_2 (half_pos hlo).le ((half_le_self hlo.le).trans (lo_le_p_mul_lo hlo)) (between_le_ZY hO)
    (valuation_char (indicator_measure_bound _)).symm
  have h₄ : Eqv (S.J.I (hensel_derivative_val_one_factorization p (lo / 2))) (S.J.I fun _ => 1) := S.J.box_eqv a₁ (indicator_measure_bound _) (S.supp.mono fun x hx => by
    rw [hensel_derivative_val_one_factorization, ite_eq_right ((half_lt_self hlo).trans_le hx.1).not_ge])
  rw [inner_product_respects_equivalence h₄ (equiv_refl_inner_product_convergence O), inner_product_symmetry_inner_product_convergence (S.J.I _) O] at h₃
  have h₅ : f_zero_distance X O ≤ 0 := by
    by_contra h
    linarith [mul_pos (half_pos hlo) (not_le.1 h)]
  have h₆ := hO.f_zero_distance hO.1 (equiv_relation_reflexive O)
  have h₇ := equiv_zero_smul_of_nonneg_self (valuation_char hz) (by linarith [hO.1.distance_nonneg_bounded_linear_combination_extremality])
  exact between_unique_eqv (between_zero_smul (equiv_relation_reflexive _)) (between_respects_eqv hO (equiv_refl_inner_product_convergence _) h₇ (equiv_refl_inner_product_convergence _))

end entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence.Spec
