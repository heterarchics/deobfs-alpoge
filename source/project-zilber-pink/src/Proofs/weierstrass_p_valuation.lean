import Mathlib
import Proofs.weierstrass_curve_points
import Proofs.isogeny_rational_function_weierstrass
import Proofs.rational_function_eval_2
import Proofs.elliptic_curve_torsion_frame

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.C.polynomial_erase_product

open Polynomial WeierstrassCurve.Affine elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

noncomputable section

variable {saturation_set : Type} [Field saturation_set] [DecidableEq saturation_set]

theorem valuation_of_conductor_formula (l : saturation_set) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] :
    V.indicator_nnreal_module_map_teichmuller l C = l * ∏ T ∈ (nonzero_points_finite l C).toFinset, (l / witt_index_inr_inr_inr_inl T ^ 2) := by
  rw [V.indicator_nnreal_module_map_teichmuller, finprod_mem_eq_finite_toFinset_prod _ (nonzero_points_finite l C)]

theorem submatrix_as_conjugation (l : saturation_set) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] :
    is_clearable_by_scaling l C = ∏ T ∈ (nonzero_points_finite l C).toFinset, (X - Polynomial.C (witt_index_inr_inr_inr_inl T)) := by
  rw [is_clearable_by_scaling, finprod_mem_eq_finite_toFinset_prod _ (nonzero_points_finite l C)]

theorem polynomial_constant_coefficient_formula (l : saturation_set) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] :
    (is_clearable_by_scaling l C).coeff 0 = ∏ T ∈ (nonzero_points_finite l C).toFinset, (-witt_index_inr_inr_inr_inl T) := by
  rw [coeff_zero_eq_eval_zero, submatrix_as_conjugation, eval_prod]
  simp

theorem valuation_alternative_formula (l : saturation_set) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] :
    V.indicator_nnreal_module_map_teichmuller l C = l * (l ^ (nonzero_points_finite l C).toFinset.card / ((is_clearable_by_scaling l C).coeff 0) ^ 2) := by
  rw [valuation_of_conductor_formula, polynomial_constant_coefficient_formula, ← Finset.prod_pow, ← Finset.prod_const, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun T _ => ?_
  rw [neg_sq]

omit [DecidableEq saturation_set] in
theorem additive_valuation_product_to_sum {ι : Type} (w : AddValuation saturation_set (WithTop ℤ)) (s : Finset ι) (g : ι → saturation_set) :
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
  intro saturation_set _ _ _ l _ _ C _ _ K0 hl co_intertwining
  rw [valuation_alternative_formula]
  exact K0.mul_mem hl (K0.div_mem (K0.pow_mem hl _) (K0.pow_mem (co_intertwining 0) _))

theorem valuation_of_weierstrass_p_holds : valuation_of_weierstrass_p := by
  intro saturation_set _ _ _ w l _ _ C _ hx
  rw [valuation_of_conductor_formula, nonzero_points_card_eq, AddValuation.map_mul, additive_valuation_product_to_sum]
  have key : ∀ T ∈ (nonzero_points_finite l C).toFinset, w (l / witt_index_inr_inr_inr_inl T ^ 2) = w l := by
    intro T hT
    have h0 : w (witt_index_inr_inr_inr_inl T) = 0 := hx T (by simpa using hT)
    rw [AddValuation.map_div, AddValuation.map_pow, h0, smul_zero, sub_zero]
  rw [Finset.sum_congr rfl key, Finset.sum_const, add_smul, one_smul, add_comm]

end elliptic_torsion_conjecture.C
