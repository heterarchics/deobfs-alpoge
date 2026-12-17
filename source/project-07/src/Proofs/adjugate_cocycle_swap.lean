module
public import Proofs.modular_form_coeff_zero

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : cocycle_type p}
  {F : mat2_zmod_p p → mat2_zmod_p p → ℍ → ℂ} {ψ : mat2_zmod_p p}

private theorem adjugate_swap_ab (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (hψ : ψ.det = t) (a : ℤ)
    (b : ZMod p) (d : ℤ) : cocycle_eval c ψ.adjugate a b d = cocycle_eval c ψ d (-b) a := by
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1 (-(a * d)) (matrix_entry_valuation_height_bounds_5 d (-b) a)
  have hX : (matrix_entry_valuation_height_bounds_5 d (-b) a : mat2_zmod_p p).adjugate = matrix_entry_valuation_height_bounds_5 a b d := by
    simp [matrix_entry_valuation_height_bounds_5, Matrix.adjugate_fin_two_of]
  rw [hX] at h
  simp only [cocycle_eval]
  rw [h, mul_comm a d]

private theorem adjugate_swap_neg (hF : fourier_analytic_identities) (H : poincare_series_coefficient_conditions t N₀ m₀ c F)
    (hψ : ψ.det = t) (a : ℤ) (b : ZMod p) (d : ℤ) :
    cocycle_eval c ψ.adjugate a b (-d) = cocycle_eval c ψ d b (-a) := by
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1 (-(a * -d)) (-matrix_entry_valuation_height_bounds_5 d b (-a))
  have hX : (-matrix_entry_valuation_height_bounds_5 d b (-a) : mat2_zmod_p p).adjugate = matrix_entry_valuation_height_bounds_5 a b (-d) := by
    simp [matrix_entry_valuation_height_bounds_5, Matrix.adjugate_fin_two_of]
  rw [hX, H.c_neg_X_eq_c_X hF hψ] at h
  simp only [cocycle_eval]
  rw [h]
  congr 1
  ring

private theorem additive_character_power_symmetry {e : ℤ} (he : (2 * p : ℤ) ∣ e) (b : ZMod p) (u v : ℂ) :
    (u - ZMod.stdAddChar b * v) ^ e = (v - ZMod.stdAddChar (-b) * u) ^ e := by
  obtain ⟨k, rfl⟩ := he
  have h1 : (ZMod.stdAddChar b : ℂ) * ZMod.stdAddChar (-b) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hp : (ZMod.stdAddChar b : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have hfac : u - ZMod.stdAddChar b * v =
      -(ZMod.stdAddChar b : ℂ) * (v - ZMod.stdAddChar (-b) * u) := by
    linear_combination (-u) * h1
  have h2 : (-(ZMod.stdAddChar b : ℂ)) ^ (2 * (p : ℤ)) = 1 := by
    rw [show (2 * (p : ℤ)) = ((2 * p : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul, neg_sq,
      ← pow_mul, mul_comm, pow_mul, hp, one_pow]
  rw [hfac, mul_zpow, _root_.zpow_mul, h2, _root_.one_zpow, one_mul]

private theorem adjugate_weighted_cocycle_sum_equality (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (hψ : ψ.det = t) :
    weighted_cocycle_sum 0 c ψ.adjugate m₀ = weighted_cocycle_sum 1 c ψ m₀ := by
  simp only [weighted_cocycle_sum, adjugate_swap_ab H hψ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  exact Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun b => by simp

private theorem adjugate_weighted_cocycle_sum_identity (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (hψ : ψ.det = t) :
    weighted_cocycle_sum 1 c ψ.adjugate m₀ = weighted_cocycle_sum 0 c ψ m₀ := by
  simp only [weighted_cocycle_sum, adjugate_swap_ab H hψ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  exact Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun b => by simp

private theorem adjugate_period_swap (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) : triple_product_valuation_height_bounds_5 c ψ.adjugate m₀ τ₂ τ₁ = triple_product_valuation_height_bounds_5 c ψ m₀ τ₁ τ₂ := by
  simp only [triple_product_valuation_height_bounds_5, adjugate_swap_ab H hψ]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun d _ => ?_
  refine Fintype.prod_equiv (Equiv.neg (ZMod p)) _ _ fun b => ?_
  exact additive_character_power_symmetry ((H.2.2 ψ hψ).2.2.1 _ _) b _ _

private def triple_swap_equiv (p : ℕ) : ℕ × ZMod p × ℕ ≃ ℕ × ZMod p × ℕ where
  toFun x := (x.2.2, x.2.1, x.1)
  invFun x := (x.2.2, x.2.1, x.1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem theta_series_adjugate_swap (hF : fourier_analytic_identities) (H : poincare_series_coefficient_conditions t N₀ m₀ c F)
    (hψ : ψ.det = t) (τ₁ τ₂ : ℍ) : log_series_term c ψ.adjugate τ₂ τ₁ = log_series_term c ψ τ₁ τ₂ := by
  unfold log_series_term
  conv_rhs => rw [← (triple_swap_equiv p).tsum_eq]
  congr 1
  funext x
  rw [adjugate_swap_neg hF H hψ]
  simp only [triple_swap_equiv, Equiv.coe_fn_mk]
  rw [mul_right_comm (ZMod.stdAddChar x.2.1 : ℂ)]

private theorem theta_series_adjugate_swap_with_m0 (hF : fourier_analytic_identities) (H : poincare_series_coefficient_conditions t N₀ m₀ c F)
    (hψ : ψ.det = t) (τ₁ τ₂ : ℍ) : main_expression_two_var c ψ.adjugate m₀ τ₂ τ₁ = main_expression_two_var c ψ m₀ τ₁ τ₂ := by
  simp only [main_expression_two_var]
  rw [adjugate_weighted_cocycle_sum_equality H hψ, adjugate_weighted_cocycle_sum_identity H hψ,
    adjugate_period_swap H hψ, theta_series_adjugate_swap hF H hψ,
    mul_comm (qParam p τ₂ ^ (-weighted_cocycle_sum 1 c ψ m₀))]

private theorem adjugate_zero_eq_one (τ : ℍ) : discriminant_modular_form_valuation_height_bounds_5 0 ψ.adjugate τ = discriminant_modular_form_valuation_height_bounds_5 1 ψ τ := by
  simp [discriminant_modular_form_valuation_height_bounds_5, Matrix.adjugate_fin_two, div_neg, neg_div]

private theorem adjugate_one_eq_zero (τ : ℍ) : discriminant_modular_form_valuation_height_bounds_5 1 ψ.adjugate τ = discriminant_modular_form_valuation_height_bounds_5 0 ψ τ := by
  simp [discriminant_modular_form_valuation_height_bounds_5, Matrix.adjugate_fin_two, neg_div_neg_eq]

private theorem adjugate_eq_original (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (hψ : ψ.det = t) :
    correction_exponent_valuation_height_bounds_5 c ψ.adjugate m₀ = correction_exponent_valuation_height_bounds_5 c ψ m₀ := by
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1
  simp only [correction_exponent_valuation_height_bounds_5]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simpa using h (-((p * k : ℕ) : ℤ) ^ 2) 0

theorem poincare_series_coefficient_conditions.adjugate_swap (hF : fourier_analytic_identities) (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) : main_formula c ψ m₀ N₀ τ₁ τ₂ = main_formula c ψ.adjugate m₀ N₀ τ₂ τ₁ := by
  have eval_sum_result : ψ.adjugate 1 0 = -ψ 1 0 := by simp [Matrix.adjugate_fin_two]
  have he : Even (correction_exponent_valuation_height_bounds_5 c ψ m₀) := ⟨12 * ∑ k ∈ Finset.Icc 1 m₀,
    c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0, by simp only [correction_exponent_valuation_height_bounds_5]; ring⟩
  simp only [main_formula]
  rw [theta_series_adjugate_swap_with_m0 hF H hψ, adjugate_zero_eq_one, adjugate_one_eq_zero,
    adjugate_eq_original H hψ, ← neg_sub (modular_j_invariant_ratio τ₁) (modular_j_invariant_ratio τ₂), he.neg_zpow]
  simp only [eval_sum_result, neg_eq_zero]
  ring

end valuation_height_bounds_4
