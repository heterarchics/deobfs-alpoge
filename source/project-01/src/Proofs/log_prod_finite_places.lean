import Proofs.field_jacobian_criterion_3

noncomputable section
namespace bounded_height_framework_2.field_jacobian_criterion_main
open NumberField

namespace finite_place_log_product

theorem log_finite_product_formula {L : Type} [Field L] [NumberField L] {M : L} (hM : M ≠ 0) :
    Real.log (∏ᶠ W : FinitePlace L, W M) = ∑ᶠ W : FinitePlace L, Real.log (W M) := by
  have hfin : (Function.mulSupport fun W : FinitePlace L => W M).Finite :=
    FinitePlace.hasFiniteMulSupport hM
  have hsub : (Function.support fun W : FinitePlace L => Real.log (W M)) ⊆ hfin.toFinset := by
    intro W hW
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport]
    intro h1
    exact hW (by simp [h1])
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by simp),
    finsum_eq_sum_of_support_subset _ hsub,
    Real.log_prod]
  intro W _
  exact (map_ne_zero W).mpr hM

end finite_place_log_product

theorem alias_of_log_prod_finite_places : finite_place_log_product := by
  intro L _ _ M hM
  have h := NumberField.prod_abs_eq_one hM
  have hinf : ∀ W : InfinitePlace L, W M ^ W.mult ≠ 0 := fun W =>
    pow_ne_zero _ (by simpa using hM)
  have hfin : (∏ᶠ W : FinitePlace L, W M) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  have nonvanishing_log_representation := congrArg Real.log h
  rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun W _ => hinf W) hfin,
    Real.log_prod (fun W _ => hinf W), finite_place_log_product.log_finite_product_formula hM] at nonvanishing_log_representation
  simpa [Real.log_pow] using nonvanishing_log_representation

end bounded_height_framework_2.field_jacobian_criterion_main
