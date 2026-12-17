module
public import Proofs.ideal_norm_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.approximation_teichmuller.ideal_norm_height_bounds
open NumberField

namespace place_product_formula

theorem finite_place_nonzero_on_nonzero_place_product_formula_2_2 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) (w : FinitePlace F) :
    w x ≠ 0 := by
  simpa using hx

theorem infinite_place_nonzero_on_nonzero_place_product_formula_2_2 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) (v : InfinitePlace F) :
    v x ≠ 0 := by
  simpa using hx

theorem log_finite_product_formula {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    Real.log (∏ᶠ w : FinitePlace F, w x) = ∑ᶠ w : FinitePlace F, Real.log (w x) := by
  have hfin : (Function.mulSupport fun w : FinitePlace F => w x).Finite := FinitePlace.hasFiniteMulSupport hx
  have hsub : Function.support (fun w : FinitePlace F => Real.log (w x)) ⊆ hfin.toFinset := by
    intro w hw
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport]
    intro h1
    exact hw (by simp [h1])
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by simp),
    finsum_eq_sum_of_support_subset _ hsub,
    Real.log_prod]
  intro w _
  exact finite_place_nonzero_on_nonzero_place_product_formula_2_2 hx w

theorem log_infinite_product_formula {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    Real.log (∏ v : InfinitePlace F, v x ^ v.mult) = ∑ v : InfinitePlace F, v.mult * Real.log (v x) := by
  rw [Real.log_prod]
  · simp [Real.log_pow]
  · intro v _
    exact pow_ne_zero _ (infinite_place_nonzero_on_nonzero_place_product_formula_2_2 hx v)

end place_product_formula

open place_product_formula in
theorem product_formula_logarithms_zero_ideal_norm_height_bounds_2 : place_product_formula := by
  intro F _ _ x hx
  have h := congrArg Real.log (prod_abs_eq_one hx)
  rw [Real.log_mul, log_infinite_product_formula hx, log_finite_product_formula hx, Real.log_one] at h
  · exact h
  · exact Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (infinite_place_nonzero_on_nonzero_place_product_formula_2_2 hx v)
  · rw [FinitePlace.prod_eq_inv_abs_norm hx]
    simpa using hx

end bounded_height_framework_2.diophantine_approximation_bounds.approximation_teichmuller.ideal_norm_height_bounds
