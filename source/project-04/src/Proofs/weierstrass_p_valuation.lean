import Mathlib
import Proofs.weierstrass_curve_points
import Proofs.isogeny_rational_function_weierstrass
import Proofs.rational_function_eval
import Proofs.elliptic_curve_torsion_frame

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.C.polynomial_erase_product

open Polynomial WeierstrassCurve.Affine elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

noncomputable section

variable {product_finite_type : Type} [Field product_finite_type] [DecidableEq product_finite_type]

theorem valuation_of_conductor_formula (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] :
    V.norm_tuple l C = l * ∏ T ∈ (nonzero_points_finite l C).toFinset, (l / X_sub_C_ne_zero_2 T ^ 2) := by
  rw [V.norm_tuple, finprod_mem_eq_finite_toFinset_prod _ (nonzero_points_finite l C)]

theorem polynomial_product_formula (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] :
    product_linear_factors_elliptic_torsion_conjecture l C = ∏ T ∈ (nonzero_points_finite l C).toFinset, (X - Polynomial.C (X_sub_C_ne_zero_2 T)) := by
  rw [product_linear_factors_elliptic_torsion_conjecture, finprod_mem_eq_finite_toFinset_prod _ (nonzero_points_finite l C)]

theorem polynomial_constant_coefficient_formula (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] :
    (product_linear_factors_elliptic_torsion_conjecture l C).coeff 0 = ∏ T ∈ (nonzero_points_finite l C).toFinset, (-X_sub_C_ne_zero_2 T) := by
  rw [coeff_zero_eq_eval_zero, polynomial_product_formula, eval_prod]
  simp

theorem valuation_alternative_formula (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] :
    V.norm_tuple l C = l * (l ^ (nonzero_points_finite l C).toFinset.card / ((product_linear_factors_elliptic_torsion_conjecture l C).coeff 0) ^ 2) := by
  rw [valuation_of_conductor_formula, polynomial_constant_coefficient_formula, ← Finset.prod_pow, ← Finset.prod_const, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun T _ => ?_
  rw [neg_sq]

omit [DecidableEq product_finite_type] in
theorem additive_valuation_product_to_sum {ι : Type} (w : AddValuation product_finite_type (WithTop ℤ)) (s : Finset ι) (g : ι → product_finite_type) :
    w (∏ i ∈ s, g i) = ∑ i ∈ s, w (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, AddValuation.map_mul, ih]

end

end elliptic_torsion_conjecture.C.polynomial_erase_product

namespace elliptic_torsion_conjecture.C

open Polynomial elliptic_torsion_conjecture.V.ratfunc_eval_subgroup elliptic_torsion_conjecture.C.polynomial_erase_product

theorem weierstrass_p_rationality_over_subfield_holds : weierstrass_p_rationality_over_subfield := by
  intro product_finite_type _ _ _ l _ _ C _ _ K0 hl co_intertwining
  rw [valuation_alternative_formula]
  exact K0.mul_mem hl (K0.div_mem (K0.pow_mem hl _) (K0.pow_mem (co_intertwining 0) _))

theorem valuation_of_weierstrass_p_holds : valuation_of_weierstrass_p := by
  intro product_finite_type _ _ _ w l _ _ C _ hx
  rw [valuation_of_conductor_formula, nonzero_points_card_eq, AddValuation.map_mul, additive_valuation_product_to_sum]
  have key : ∀ T ∈ (nonzero_points_finite l C).toFinset, w (l / X_sub_C_ne_zero_2 T ^ 2) = w l := by
    intro T hT
    have h0 : w (X_sub_C_ne_zero_2 T) = 0 := hx T (by simpa using hT)
    rw [AddValuation.map_div, AddValuation.map_pow, h0, smul_zero, sub_zero]
  rw [Finset.sum_congr rfl key, Finset.sum_const, add_smul, one_smul, add_comm]

end elliptic_torsion_conjecture.C
