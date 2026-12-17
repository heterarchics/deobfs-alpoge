import Proofs.adelic_height_approximation

namespace bounded_height_framework.reduced_basis_valuation.Height

open scoped Classical

theorem perturbation_of_weight_function_positivity : prop_positivity := by
  intro ad mu up sg approx_construction L Ω F _ _ _ _ _ _ t ht hg C
  obtain ⟨h0, hh⟩ := sg L Ω F t ht hg C
  refine ⟨h0, (ad.mean L Ω t ht).integral_axioms_2.nonneg _ (mu L Ω F t ht hg C).1 fun b => ?_, approx_construction L Ω F t ht hg C,
    fun n hn q hq h => by simpa using up L Ω F t ht hg C 0 hh n hn q hq h⟩
  refine Real.sInf_nonneg ?_
  rintro s ⟨S, M, hM, -, rfl⟩
  refine div_nonneg (Finset.sum_nonneg fun β _ => ?_) zero_le_two
  exact neg_nonneg.2 (Real.log_nonpos (NNReal.coe_nonneg _) (by exact_mod_cast (hM.par β).1.2.2))

end bounded_height_framework.reduced_basis_valuation.Height
