import Proofs.ideal_sheaf_implication_chain
import Proofs.algebraic_valuation_bound
import Proofs.polynomial_evaluation_homomorphism

noncomputable section

open MvPolynomial Finset

namespace bounded_height_framework_2.main_multivariable_approximation

namespace polynomial_coefficient_bounds_3

theorem polynomial_root_bound {d : ℕ} (hd : 0 < d) {x ρ : ℝ} (c : ℕ → ℝ) (hρ : 0 ≤ ρ)
    (hc : ∀ r, 0 ≤ c r) (h : x ^ d ≤ ∑ r ∈ range d, c r * ρ ^ (d - r) * x ^ r) :
    x ≤ (1 + ∑ r ∈ range d, c r) * ρ := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hsum : 0 ≤ ∑ r ∈ range d, c r := sum_nonneg fun r _ => hc r
  have h_aeval_zero_17 : ρ ≤ x := by nlinarith
  have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hlt
  have key : ∀ r ∈ range d, c r * ρ ^ (d - r) * x ^ r ≤ c r * ρ * x ^ (d - 1) := by
    intro r hr
    have hr' : r < d := mem_range.mp hr
    obtain ⟨s, hs⟩ : ∃ s, d - r = s + 1 := ⟨d - r - 1, by omega⟩
    have moller_column_decomposition : d - 1 = s + r := by omega
    rw [hs, moller_column_decomposition, pow_succ, pow_add, mul_assoc, mul_assoc, mul_assoc]
    gcongr (c r) * ?_
    · exact hc r
    rw [← mul_assoc, mul_comm (ρ ^ s) ρ, mul_assoc]
    gcongr
  have h2 : ∑ r ∈ range d, c r * ρ ^ (d - r) * x ^ r ≤ (∑ r ∈ range d, c r) * ρ * x ^ (d - 1) := by
    rw [sum_mul, sum_mul]
    exact sum_le_sum key
  have h3 : (∑ r ∈ range d, c r) * ρ < x := by nlinarith
  have h4 : (∑ r ∈ range d, c r) * ρ * x ^ (d - 1) < x * x ^ (d - 1) :=
    mul_lt_mul_of_pos_right h3 (pow_pos hx0 _)
  have h5 : x * x ^ (d - 1) = x ^ d := by
    rw [← pow_succ']
    congr 1
    omega
  linarith

variable {k κ : Type} [Field k] [Algebra k ℂ]

def sum_nat_abs_coeffs_height_bounds_transfer (H : MvPolynomial κ k) : ℝ := ∑ m ∈ H.support, ‖algebraMap k ℂ (H.coeff m)‖

theorem mv_poly_coefficient_norm_sum_nonneg (H : MvPolynomial κ k) : 0 ≤ sum_nat_abs_coeffs_height_bounds_transfer H :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem aeval_norm_bound_by_weighted_norm [Finite κ] {H : MvPolynomial κ k} {e : ℕ} (hH : H.IsHomogeneous e)
    (y : κ → ℂ) {ρ : ℝ} (hy : ∀ j, ‖y j‖ ≤ ρ) : ‖aeval y H‖ ≤ sum_nat_abs_coeffs_height_bounds_transfer H * ρ ^ e := by
  have := Fintype.ofFinite κ
  rw [aeval_def, eval₂_eq', sum_nat_abs_coeffs_height_bounds_transfer, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  rw [norm_mul, norm_prod]
  gcongr
  have total_coeff_degree : ∑ i, m i = e := by
    have := hH (mem_support_iff.mp hm)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype]
    · simp
    · simp
  calc ∏ i, ‖y i ^ m i‖ ≤ ∏ i, ρ ^ m i := by
        gcongr with i
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hy i) _
    _ = ρ ^ e := by rw [prod_pow_eq_pow_sum, total_coeff_degree]

end polynomial_coefficient_bounds_3

open polynomial_coefficient_bounds_3 in
theorem symbolic_dynamics_implication : symbolic_dynamics_to_bounded_ratio_implication := by
  intro _ k K κ _ _ _ _ _ n ξ t Δ Z F G morphism_evaluation_at_points hdom
  obtain ⟨d, H, hd, hH, heq⟩ := hdom.main_height_bound_with_nonvanishing
  set c : ℕ → ℝ := fun r => sum_nat_abs_coeffs_height_bounds_transfer (H r)
  refine ⟨((1 + ∑ r ∈ range d, c r)) ^ 2, fun p hp => ?_⟩
  set y : κ → ℂ := fun j => ring_hom_from_pq (map_polynomial_to_complex (G j)) p
  set x : ℂ := ring_hom_from_pq (map_polynomial_to_complex F) p
  set S : Polynomial (MvPolynomial (Fin n) k) := F ^ d + ∑ r ∈ range d, aeval G (H r) * F ^ r
  have complex_sign_to_zmod2 : spec_ring_hom ξ t S = 0 := by
    have hcomp : ∀ r, spec_ring_hom ξ t (aeval G (H r)) = aeval (fun j => eval_mv_poly_at_transcendence_basis ξ t (G j)) (H r) := by
      intro r
      rw [aeval_def, aeval_def, eval₂_comp_left]
      congr 1
      ext a
      simp [spec_ring_hom]
    simp only [S, map_add, map_sum, map_mul, map_pow, hcomp, eval_poly_over_mv_poly_eq_alt]
    exact heq
  have existence_special_eigenvector : eval_complex_poly_over_mv_poly p S = 0 := morphism_evaluation_at_points.vanishing_preserved_at_complex_points complex_sign_to_zmod2 hp
  have h_point_map_additive_2 : ∀ r, eval_complex_poly_over_mv_poly p (aeval G (H r)) = aeval y (H r) := by
    intro r
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    · ext a
      simp [eval_complex_poly_over_mv_poly]
    · funext j
      exact complex_eval_eq_map_then_eval p (G j)
  have h_poly_eq_zero : x ^ d + ∑ r ∈ range d, aeval y (H r) * x ^ r = 0 := by
    simpa only [S, map_add, map_sum, map_mul, map_pow, h_point_map_additive_2, complex_eval_eq_map_then_eval] using existence_special_eigenvector
  set ρ : ℝ := Real.sqrt (squared_norm_vector y)
  have h_delta_bound_7 : 0 ≤ ρ := Real.sqrt_nonneg _
  have analytic_at_squared_norm : 0 ≤ squared_norm_vector y := sum_nonneg fun _ _ => by positivity
  have hy : ∀ j, ‖y j‖ ≤ ρ := by
    intro j
    apply Real.le_sqrt_of_sq_le
    exact single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun _ _ => by positivity) (mem_univ j)
  have hbound : ‖x‖ ^ d ≤ ∑ r ∈ range d, c r * ρ ^ (d - r) * ‖x‖ ^ r := by
    have : x ^ d = -∑ r ∈ range d, aeval y (H r) * x ^ r := eq_neg_of_add_eq_zero_left h_poly_eq_zero
    rw [← norm_pow, this, norm_neg]
    refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
    rw [norm_mul, norm_pow]
    gcongr
    exact aeval_norm_bound_by_weighted_norm (hH r) y hy
  have bounded_integral_power_and_root := polynomial_root_bound hd c h_delta_bound_7 (fun r => mv_poly_coefficient_norm_sum_nonneg _) hbound
  calc ‖x‖ ^ 2 ≤ ((1 + ∑ r ∈ range d, c r) * ρ) ^ 2 := by gcongr
    _ = (1 + ∑ r ∈ range d, c r) ^ 2 * squared_norm_vector y := by rw [mul_pow, Real.sq_sqrt analytic_at_squared_norm]

end bounded_height_framework_2.main_multivariable_approximation
