import Proofs.multiplicity_chart_invariance

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
open main_multivariable_approximation (squared_norm_sum_main_multivariable_approximation)

variable {X : Type} {n : ℕ}

private lemma valuation_nonneg_on_module (U : structure_with_polynomial_data X n) (x : X) : 0 ≤ U.α x := by
  apply Real.log_nonneg
  have : 0 ≤ squared_norm_sum_main_multivariable_approximation (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

private lemma measure_bound_scaling (U : structure_with_polynomial_data X n) {v w : X → ℝ≥0∞} {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∀ x ∈ U.Ω, v x ≤ K * w x) : U.top_val v ≤ K * U.top_val w := by
  unfold structure_with_polynomial_data.top_val
  rw [← lintegral_const_mul' K _ hK]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun x => h x.1 x.2.1

private lemma dim_le_after_multiplication {A B : Set (X → ℂ)} (Ω : Set X) (m : X → ℂ) (hm : ∀ x ∈ Ω, m x ≠ 0)
    (hA : ∀ f ∈ A, ∀ x ∉ Ω, f x = 0) (hAB : ∀ f ∈ A, m * f ∈ B)
    [Module.Finite ℂ (Submodule.span ℂ B)] : dim A ≤ dim B := by
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ f ∈ Submodule.span ℂ A, ∀ x ∉ Ω, f x = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem g hg => exact hA g hg
    | zero => intro x _; rfl
    | add g h _ _ hg hh => intro x hx; simp [hg x hx, hh x hx]
    | smul c g _ hg => intro x hx; simp [hg x hx]
  have is_unit_preserved_under_ring_map : Submodule.span ℂ A ≤ (Submodule.span ℂ B).comap (LinearMap.mulLeft ℂ m) :=
    Submodule.span_le.mpr fun f hf => Submodule.subset_span (hAB f hf)
  let M : Submodule.span ℂ A →ₗ[ℂ] Submodule.span ℂ B :=
    ((LinearMap.mulLeft ℂ m).comp (Submodule.span ℂ A).subtype).codRestrict _ fun f => is_unit_preserved_under_ring_map f.2
  refine LinearMap.finrank_le_finrank_of_injective (f := M) fun f g hfg => ?_
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ Ω
  · have := congrFun (congrArg Subtype.val hfg) x
    exact mul_left_cancel₀ (hm x hx) this
  · rw [house_zero_eq_zero_house_function_and_theta_polynomials f f.2 x hx, house_zero_eq_zero_house_function_and_theta_polynomials g g.2 x hx]

variable [TopologicalSpace X]

private lemma log_eval_linear_bound (infimum_related_value : covering_algebraic_closure_properties) (U : structure_with_polynomial_data X n) (χ : X → ℝ) (hU : U.valid_branch_chart)
    (hχ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation χ) : ∃ (a c : ℕ) (K : ℝ), ∀ x ∈ U.Ω, ∀ t ∈ Icc (-1 : ℝ) 1,
      2 * a * Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖ + t * χ x ≤ K + c * U.α x := by
  obtain ⟨coefficients_realizable_as_mvpolynomials, -, -, -, -, -, -, -, h_cong_lift⟩ := infimum_related_value n X U hU
  obtain ⟨-, a₁, C₁, h₁⟩ := h_cong_lift χ hχ
  obtain ⟨-, a₂, C₂, h₂⟩ := h_cong_lift (-χ) (neg_mem hχ)
  obtain ⟨-, b, B, hB⟩ := coefficients_realizable_as_mvpolynomials U.Δ
  refine ⟨a₁ + a₂, 2 * (a₁ + a₂) * (U.Δ.totalDegree + 1),
    2 * (a₁ + a₂) * max (Real.log B) 0 + |C₁| + |C₂|, fun x hx t ht => ?_⟩
  have hα : 0 ≤ U.α x := valuation_nonneg_on_module U x
  have hpos : 0 < ‖MvPolynomial.eval (U.p x) U.Δ‖ := norm_pos_iff.mpr (hU.2.1 x hx)
  have hR : 0 < 1 + squared_norm_sum_main_multivariable_approximation (U.p x) := by
    have : 0 ≤ squared_norm_sum_main_multivariable_approximation (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  have h_log_le : Real.log B ≤ max (Real.log B) 0 := le_max_left _ _
  have l_pos : 0 ≤ max (Real.log B) 0 := le_max_right _ _
  have hD : (0 : ℝ) ≤ (U.Δ.totalDegree : ℝ) + 1 := by positivity
  have adjoin_decomp_result : 0 ≤ ((U.Δ.totalDegree : ℝ) + 1) * U.α x := mul_nonneg hD hα
  have hℓ : Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖ ≤
      max (Real.log B) 0 + ((U.Δ.totalDegree : ℝ) + 1) * U.α x := by
    have hb_ne_zero := hB x hx
    have b_pos_x : 0 < B := by
      by_contra hneg
      rw [not_lt] at hneg
      have h1 : 0 < ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ b * ‖MvPolynomial.eval (U.p x) U.Δ‖ := by positivity
      have h2 : B * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (b * (U.Δ.totalDegree + 1)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)
      linarith
    have nonvanishing_log_representation := Real.log_le_log (by positivity) hb_ne_zero
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at nonvanishing_log_representation
    have h_alpha_def : U.α x = Real.log (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) := rfl
    rw [← h_alpha_def] at nonvanishing_log_representation
    push_cast at nonvanishing_log_representation
    by_contra hcon
    rw [not_le] at hcon
    have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    nlinarith [mul_le_mul_of_nonneg_left hcon.le hb, mul_nonneg hb l_pos, mul_nonneg hb adjoin_decomp_result]
  have h₁x := h₁ x hx
  have h₂x := h₂ x hx
  simp only [Pi.neg_apply] at h₂x
  set ℓ := Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖
  set L := max (Real.log B) 0
  set G := ((U.Δ.totalDegree : ℝ) + 1) * U.α x - ℓ
  have hG : 0 ≤ G + L := by linarith
  have ha₁ : (0 : ℝ) ≤ a₁ := Nat.cast_nonneg _
  have ha₂ : (0 : ℝ) ≤ a₂ := Nat.cast_nonneg _
  have hC₁ := le_abs_self C₁
  have hC₂ := le_abs_self C₂
  have h_c1_def := neg_abs_le C₁
  have h_lambda := neg_abs_le C₂
  have h_hypothesis_9 := mul_le_mul_of_nonneg_left hℓ (add_nonneg ha₁ ha₂)
  push_cast
  rcases le_total 0 t with h0 | h0
  · have e1 := mul_le_mul_of_nonneg_left h₁x h0
    have e2 : 0 ≤ ((1 - t) * a₁ + a₂) * (G + L) := mul_nonneg (by nlinarith [ht.2]) hG
    have eval_one_neg_three_sum_twelve : 0 ≤ t * a₁ * L := mul_nonneg (mul_nonneg h0 ha₁) l_pos
    have eval_one_plus_three_sum_twelve : t * C₁ ≤ |C₁| := by nlinarith [abs_nonneg C₁, ht.2]
    nlinarith
  · have e1 := mul_le_mul_of_nonneg_left h₂x (neg_nonneg.mpr h0)
    have e2 : 0 ≤ (a₁ + (1 + t) * a₂) * (G + L) := mul_nonneg (by nlinarith [ht.1]) hG
    have eval_one_neg_three_sum_twelve : 0 ≤ -t * a₂ * L := mul_nonneg (mul_nonneg (neg_nonneg.mpr h0) ha₂) l_pos
    have eval_one_plus_three_sum_twelve : -t * C₂ ≤ |C₂| := by nlinarith [abs_nonneg C₂, ht.1]
    nlinarith

theorem main_theorem_box_twist_to_dimension_bound : box_twist_len_implies_dimension_bound_perturbation := by
  intro hL n X _ U χ hU hχ
  obtain ⟨a, c, K, hK⟩ := log_eval_linear_bound hL.weakly_differentiable_of_norm_bounded U χ hU hχ
  refine ⟨c, fun φ hφ t ht => ?_⟩
  obtain ⟨coefficients_realizable_as_mvpolynomials, -, -, -, -, -, weak_diff_bound_3, -, -⟩ := hL.weakly_differentiable_of_norm_bounded n X U hU
  let m : X → ℂ := fun x => MvPolynomial.eval (U.p x) (U.Δ ^ a)
  have hm : ∀ x ∈ U.Ω, m x ≠ 0 := fun x hx => by
    simp only [m, map_pow]
    exact pow_ne_zero _ (hU.2.1 x hx)
  have h_structure_diff : U.monodromy_around_circle m := (coefficients_realizable_as_mvpolynomials (U.Δ ^ a)).1
  have key : ∀ x ∈ U.Ω, ∀ u v : ℝ, 2 * a * Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖ + u ≤ K + v →
      ‖m x‖ ^ 2 * Real.exp u ≤ Real.exp K * Real.exp v := by
    intro x hx u v huv
    have hpos : 0 < ‖MvPolynomial.eval (U.p x) U.Δ‖ := norm_pos_iff.mpr (hU.2.1 x hx)
    have hnorm : ‖m x‖ ^ 2 = Real.exp (2 * a * Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖) := by
      rw [show (2 : ℝ) * a * Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖ =
          ((a * 2 : ℕ) : ℝ) * Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖ by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log hpos, pow_mul]
      simp only [m, map_pow, norm_pow]
    rw [hnorm, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr huv
  have hbound : ∀ x ∈ U.Ω, 2 * a * Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖ + t * χ x ≤ K + c * U.α x :=
    fun x hx => hK x hx t ht
  have h_cong_lift : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (φ + (c : ℝ) • U.α) :=
    add_mem hφ (Submodule.smul_mem _ _ (Submodule.subset_span weak_diff_bound_3))
  obtain ⟨-, hfin⟩ := hL.chart_growth_finiteness n X U hU
  obtain ⟨bilinear_form_add_left_pointwise_product_bilinear_shift, hfb, -⟩ := hfin _ h_cong_lift
  have h_mul_diff_zero : ∀ f, U.monodromy_around_circle f → U.monodromy_around_circle (m * f) := fun f hf O σ hσ => (h_structure_diff O σ hσ).mul (hf O σ hσ)
  have h_support_6 : ∀ f : X → ℂ, (∀ x ∉ U.Ω, f x = 0) → ∀ x ∉ U.Ω, (m * f) x = 0 := fun f hf x hx => by
    simp [hf x hx]
  constructor
  · exact dim_le_after_multiplication U.Ω m hm (fun f hf => hf.2.1) fun f hf => by
      refine ⟨h_mul_diff_zero f hf.1, h_support_6 f hf.2.1, ?_⟩
      refine lt_of_le_of_lt (measure_bound_scaling U (K := ENNReal.ofReal (Real.exp K)) ENNReal.ofReal_ne_top
        fun x hx => ?_) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2.2)
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hk := key x hx (-(φ + (c : ℝ) • U.α) x) (-(φ + t • χ) x) (by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [hbound x hx])
      simp only [Pi.mul_apply, norm_mul, mul_pow]
      nlinarith [sq_nonneg ‖f x‖]
  · exact dim_le_after_multiplication U.Ω m hm (fun f hf => hf.2.1) fun f hf => by
      obtain ⟨hfh, hfz, C, hC⟩ := hf
      refine ⟨h_mul_diff_zero f hfh, h_support_6 f hfz, max C 0 * Real.exp K, fun x hx => ?_⟩
      have hk := key x hx ((φ + t • χ) x) ((φ + (c : ℝ) • U.α) x) (by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [hbound x hx])
      have hc_quotient : ‖f x‖ ^ 2 ≤ max C 0 * Real.exp ((φ + t • χ) x) :=
        (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      simp only [Pi.mul_apply, norm_mul, mul_pow]
      calc ‖m x‖ ^ 2 * ‖f x‖ ^ 2 ≤ ‖m x‖ ^ 2 * (max C 0 * Real.exp ((φ + t • χ) x)) :=
            mul_le_mul_of_nonneg_left hc_quotient (by positivity)
        _ = max C 0 * (‖m x‖ ^ 2 * Real.exp ((φ + t • χ) x)) := by ring
        _ ≤ max C 0 * (Real.exp K * Real.exp ((φ + (c : ℝ) • U.α) x)) :=
            mul_le_mul_of_nonneg_left hk (le_max_right _ _)
        _ = max C 0 * Real.exp K * Real.exp ((φ + (c : ℝ) • U.α) x) := by ring

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
