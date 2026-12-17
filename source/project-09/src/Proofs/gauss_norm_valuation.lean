module
public import Proofs.homogeneous_system_bounds

public section

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development

open MvPolynomial

variable {K σ : Type} [Field K] (v : AbsoluteValue K ℝ)

private theorem mv_poly_nat_abs_sum_over_finset (p : MvPolynomial σ K) {S : Finset (σ →₀ ℕ)} (h : p.support ⊆ S) :
    sum_natAbs_coeffs v p = ∑ μ ∈ S, v (p.coeff μ) := by
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ, map_zero]

private theorem valuation_nonneg_main_development (p : MvPolynomial σ K) : 0 ≤ sum_natAbs_coeffs v p :=
  Finset.sum_nonneg fun _ _ => v.nonneg _

private theorem max_coeff_valuation_nonneg (p : MvPolynomial σ K) : 0 ≤ linf_norm_polynomial v p :=
  Real.iSup_nonneg fun _ => v.nonneg _

private theorem coeff_valuation_le_max (p : MvPolynomial σ K) (μ : σ →₀ ℕ) : v (p.coeff μ) ≤ linf_norm_polynomial v p := by
  by_cases hμ : μ ∈ p.support
  · exact le_ciSup (f := fun ν : p.support => v (p.coeff ν)) (Set.finite_range _).bddAbove ⟨μ, hμ⟩
  · rw [notMem_support_iff.mp hμ, map_zero]
    exact max_coeff_valuation_nonneg v p

private theorem max_coeff_valuation_le_uniform_bound (p : MvPolynomial σ K) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ μ, v (p.coeff μ) ≤ c) : linf_norm_polynomial v p ≤ c :=
  Real.iSup_le (fun μ => h μ) hc

private theorem norm_monomial (μ : σ →₀ ℕ) (c : K) : sum_natAbs_coeffs v (monomial μ c) = v c := by
  classical
  rw [mv_poly_nat_abs_sum_over_finset v _ (support_monomial_subset (s := μ) (a := c)), Finset.sum_singleton,
    coeff_monomial, ite_eq_left_iff.mpr fun h => (h rfl).elim]

private theorem mvpoly_coeff_sum_triangle (p p' : MvPolynomial σ K) :
    sum_natAbs_coeffs v (p + p') ≤ sum_natAbs_coeffs v p + sum_natAbs_coeffs v p' := by
  classical
  rw [mv_poly_nat_abs_sum_over_finset v _ support_add, mv_poly_nat_abs_sum_over_finset v p Finset.subset_union_left,
    mv_poly_nat_abs_sum_over_finset v p' Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ => by simpa using v.add_le (p.coeff μ) (p'.coeff μ)

private theorem norm_mul_le_bounded_complexity_framework (p p' : MvPolynomial σ K) :
    sum_natAbs_coeffs v (p * p') ≤ sum_natAbs_coeffs v p * sum_natAbs_coeffs v p' := by
  classical
  have H_product_rule : p * p' = ∑ α ∈ p.support, ∑ β ∈ p'.support, monomial (α + β) (p.coeff α * p'.coeff β) := by
    conv_lhs => rw [p.as_sum, p'.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have house_zero_eq_zero_house_function_and_theta_polynomials : sum_natAbs_coeffs v (0 : MvPolynomial σ K) = 0 := by simp [sum_natAbs_coeffs]
  calc sum_natAbs_coeffs v (p * p')
      ≤ ∑ α ∈ p.support, sum_natAbs_coeffs v (∑ β ∈ p'.support, monomial (α + β) (p.coeff α * p'.coeff β)) := by
        rw [H_product_rule]; exact Finset.le_sum_of_subadditive _ house_zero_eq_zero_house_function_and_theta_polynomials.le (mvpoly_coeff_sum_triangle v) _ _
    _ ≤ ∑ α ∈ p.support, ∑ β ∈ p'.support, v (p.coeff α) * v (p'.coeff β) := by
        refine Finset.sum_le_sum fun α _ => ?_
        refine (Finset.le_sum_of_subadditive _ house_zero_eq_zero_house_function_and_theta_polynomials.le (mvpoly_coeff_sum_triangle v) _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun β _ => by rw [norm_monomial, map_mul]
    _ = sum_natAbs_coeffs v p * sum_natAbs_coeffs v p' := by rw [sum_natAbs_coeffs, sum_natAbs_coeffs, Finset.sum_mul_sum]

private theorem nonarchimedean_gauss_norm_mul_le (boolean_component_weight : IsNonarchimedean v) (p p' : MvPolynomial σ K) :
    linf_norm_polynomial v (p * p') ≤ linf_norm_polynomial v p * linf_norm_polynomial v p' := by
  classical
  have hc := mul_nonneg (max_coeff_valuation_nonneg v p) (max_coeff_valuation_nonneg v p')
  refine max_coeff_valuation_le_uniform_bound v _ hc fun μ => ?_
  rw [coeff_mul]
  refine Finset.sum_induction _ (fun x => v x ≤ linf_norm_polynomial v p * linf_norm_polynomial v p') ?_ ?_ ?_
  · exact fun a b ha hb => (boolean_component_weight a b).trans (max_le ha hb)
  · rw [map_zero]; exact hc
  · intro x _
    rw [map_mul]
    exact mul_le_mul (coeff_valuation_le_max v p _) (coeff_valuation_le_max v p' _) (v.nonneg _) (max_coeff_valuation_nonneg v p)

private theorem mv_poly_weighted_sum_one : sum_natAbs_coeffs v (1 : MvPolynomial σ K) = 1 := by
  rw [← C_1, C_apply, norm_monomial, map_one]

private theorem spectral_norm_one_le : linf_norm_polynomial v (1 : MvPolynomial σ K) ≤ 1 := by
  classical
  refine max_coeff_valuation_le_uniform_bound v _ zero_le_one fun μ => ?_
  rw [coeff_one]
  split_ifs <;> simp

theorem gauss_norm_product_bound_main : product_gauss_norm_bound := by
  intro K _ v σ α s f
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp [mv_poly_weighted_sum_one], fun _ => by simpa using spectral_norm_one_le v⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    refine ⟨(norm_mul_le_bounded_complexity_framework v _ _).trans (mul_le_mul_of_nonneg_left ih.1 (valuation_nonneg_main_development v _)), fun boolean_component_weight => ?_⟩
    exact (nonarchimedean_gauss_norm_mul_le v boolean_component_weight _ _).trans (mul_le_mul_of_nonneg_left (ih.2 boolean_component_weight) (max_coeff_valuation_nonneg v _))

end bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development
