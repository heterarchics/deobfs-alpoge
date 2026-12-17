module
public import Proofs.krull_dim_height_formula

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous

theorem krull_dim_preserved_under_integral_extension_integral_closure_weighted_homogeneous_2 : krull_dim_preserved_under_integral_extension_integral_closure_weighted_homogeneous_3 := by
  intro S R _ _ _ hinj _
  have : FaithfulSMul S R := (faithfulSMul_iff_algebraMap_injective S R).mpr hinj
  refine le_antisymm (Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap S R))
    fun p q hpq ↦ Ideal.IsIntegral.under_lt_under (R := S) hpq) (iSup_le fun l ↦ ?_)
  obtain ⟨P, hP⟩ := Algebra.IsIntegral.comap_surjective S R l.head
  have : P.asIdeal.LiesOver l.head.asIdeal := ⟨congrArg PrimeSpectrum.asIdeal hP.symm⟩
  obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P.asIdeal
  exact hL ▸ Order.LTSeries.length_le_krullDim L

end bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous
