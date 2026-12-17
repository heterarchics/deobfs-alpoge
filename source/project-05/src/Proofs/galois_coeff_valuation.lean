module
public import Proofs.local_embedding_valuation_approx

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc
open Polynomial

variable {L Γ₀ : Type} [Field L] [CharZero L] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)

theorem product_poly_coefficients_valuation_le_one {ι : Type} (s : Finset ι) (y : ι → L) (hy : ∀ i, v (y i) ≤ 1)
    (k : ℕ) : v ((∏ i ∈ s, (X - C (y i))).coeff k) ≤ 1 := by
  have key : (∏ i ∈ s, (X - C (y i))) =
      (∏ i ∈ s, (X - C (⟨y i, (v.mem_integer_iff _).2 (hy i)⟩ : v.integer))).map v.integer.subtype := by
    rw [Polynomial.map_prod]
    simp
  rw [key, Polynomial.coeff_map]
  exact (v.mem_integer_iff _).1 (SetLike.coe_mem _)

theorem ring_hom_coeff_product_X_minus_C {ι : Type} (s : Finset ι) (y : ι → L) (γ : L ≃ₐ[ℚ] L) (k : ℕ) :
    γ ((∏ i ∈ s, (X - C (y i))).coeff k) = (∏ i ∈ s, (X - C (γ (y i)))).coeff k := by
  have e : (∏ i ∈ s, (X - C (y i))).map (γ : L →+* L) = ∏ i ∈ s, (X - C (γ (y i))) := by
    rw [Polynomial.map_prod]
    simp
  rw [← e, Polynomial.coeff_map]
  rfl

theorem eval_preserves_strict_valuation_bound {P : L[X]} {θ : L} (hP : ∀ k, v (P.coeff k) < 1) (hθ : v θ ≤ 1) :
    v (P.eval θ) < 1 := by
  rw [Polynomial.eval_eq_sum_range]
  refine v.map_sum_lt one_ne_zero fun i _ => ?_
  rw [map_mul, map_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' hθ i)) (hP i)

theorem galois_coefficient_separation {ι : Type} (s : Finset ι) (y : ι → L) (θ : L) (γ : L ≃ₐ[ℚ] L)
    (hy : ∀ i, v (y i) ≤ 1) (gamma_fixes_y : ∀ i, v (γ (y i)) ≤ 1) (hθ : v θ ≤ 1) (house_zero_eq_zero_house_function_and_theta_polynomials : ∃ i ∈ s, y i = θ)
    (hunit : ∀ i ∈ s, v (γ (y i) - θ) = 1) :
    ∃ k, v (γ ((∏ i ∈ s, (X - C (y i))).coeff k) - (∏ i ∈ s, (X - C (y i))).coeff k) = 1 := by
  by_contra kernel_nonzero
  push_neg at kernel_nonzero
  have hlt : ∀ k, v ((∏ i ∈ s, (X - C (γ (y i))) - ∏ i ∈ s, (X - C (y i))).coeff k) < 1 := by
    intro k
    rw [Polynomial.coeff_sub, ← ring_hom_coeff_product_X_minus_C]
    refine lt_of_le_of_ne ((v.map_sub _ _).trans (max_le ?_ ?_)) (kernel_nonzero k)
    · rw [ring_hom_coeff_product_X_minus_C]
      exact product_poly_coefficients_valuation_le_one v s _ gamma_fixes_y k
    · exact product_poly_coefficients_valuation_le_one v s y hy k
  have h1 := eval_preserves_strict_valuation_bound v hlt hθ
  have h2 : v ((∏ i ∈ s, (X - C (γ (y i))) - ∏ i ∈ s, (X - C (y i))).eval θ) = 1 := by
    obtain ⟨i₀, hi₀, hy₀⟩ := house_zero_eq_zero_house_function_and_theta_polynomials
    have hz : ∏ i ∈ s, (X - C (y i)).eval θ = 0 := Finset.prod_eq_zero hi₀ (by simp [hy₀])
    rw [Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_prod, hz, sub_zero, map_prod]
    refine Finset.prod_eq_one fun i hi => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [show θ - γ (y i) = -(γ (y i) - θ) by ring, Valuation.map_neg]
    exact hunit i hi
  exact (ne_of_lt h1) h2

end bounded_height_framework.height_bound_implications.Loc

open Polynomial bounded_height_framework.height_bound_implications.Loc in
theorem bounded_height_framework.height_bound_implications.Loc.subgroup_polynomial_coefficient_valuation_local : bounded_height_framework.height_bound_implications.Loc.subgroup_polynomial_coefficient_valuation := by
  unfold bounded_height_framework.height_bound_implications.Loc.subgroup_polynomial_coefficient_valuation
  intro L _ _ w S H θ h_bound_15 hint homogeneous_component_preserved_under_move γ hγ
  refine galois_coefficient_separation (w.valuation L) _ (fun h : H => (h : L ≃ₐ[ℚ] L) θ) θ γ
    (fun h => hint h) (fun h => ?_) ?_ ?_ (fun h _ => ?_)
  · simpa [AlgEquiv.mul_apply] using hint (γ * h)
  · simpa using hint 1
  · exact ⟨1, by simp, by simp⟩
  · have hS : γ * (h : L ≃ₐ[ℚ] L) ∉ S := fun hm => hγ ((Subgroup.mul_mem_cancel_right H h.2).1 (h_bound_15 hm))
    simpa [AlgEquiv.mul_apply] using homogeneous_component_preserved_under_move _ hS
