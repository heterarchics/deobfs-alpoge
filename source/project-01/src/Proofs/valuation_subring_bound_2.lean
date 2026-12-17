import Proofs.valuation_wronskian_implications

namespace bounded_height_framework_2.schneider_transcendence_height.derivation_transcendence_basis_extension

open bounded_height_framework_2.V.extended_scheme_height_properties

theorem valuation_subring_bound_derivation_transcendence_basis_extension {k K : Type} [Field k] [Field K] [Algebra k K] {Y : cone_data_transcendence_cone_existence k K}
    (Δ : delta_structure Y) (O : ValuationSubring K) (hk : ∀ a : k, algebraMap k K a ∈ O) {j : Fin Δ.count} {z : K}
    (hz : Δ.good_polynomial_structure_valuation_extension_main_theorems O j z) : O.valuation z ≤ 1 := by
  obtain ⟨b, l, hO, ratio_le_sum_cross, -⟩ := hz
  rw [ratio_le_sum_cross, ValuationSubring.valuation_le_one_iff, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    Finset.sum_div]
  refine sum_mem fun m hm => ?_
  have total_coeff_degree : ∑ i, m i = Δ.deg j := by
    have h := Δ.homogeneous j l (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  rw [← total_coeff_degree, ← Finset.prod_pow_eq_pow_sum, mul_div_assoc, ← Finset.prod_div_distrib]
  simp_rw [← div_pow]
  exact mul_mem (hk _) (prod_mem fun i _ => pow_mem (hO i) _)

end bounded_height_framework_2.schneider_transcendence_height.derivation_transcendence_basis_extension
