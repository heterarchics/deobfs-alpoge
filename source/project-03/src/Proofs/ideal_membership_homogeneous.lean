module
public import Proofs.vanishing_ideal_degree_bound

public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

open MvPolynomial hahn_series_homogeneous

private lemma single_element_prod_eq_eval {B C M : Type*} [CommRing B] [LinearOrder C] [AddCommGroup M]
    [Module B M] (y : C → Module.End B M) (a : C) : ordered_product_endomorphism y {a} = y a := by
  simp [ordered_product_endomorphism]

theorem main_ideal_membership_result : ideal_membership_from_vanishing_descent_data_frobenius_lifting := by
  intro R K C _ _ _ _ _ 𝔞 x m hx boolean_component_weight G hG h_min_spec
  obtain ⟨N', b, -, hb⟩ := boolean_component_weight 0 (fun _ => Ideal.Quotient.mk 𝔞 G)
    (fun _ _ => ⟨⟨G, (mem_homogeneousSubmodule m G).2 hG⟩, rfl⟩) (by
      intro J left_kernel_of_one_minus_eps
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 left_kernel_of_one_minus_eps
      obtain ⟨n, hn⟩ := hx.power_transfer_between_sets m G hG h_min_spec a
      refine ⟨n, ?_⟩
      simp only [alternating_sum_operator, single_element_prod_eq_eval, Finset.sum_singleton, Finset.filter_singleton,
        lt_self_iff_false, ite_false, Finset.card_empty, pow_zero, one_smul,
        LinearMap.pow_mulLeft, LinearMap.mulLeft_apply]
      simpa [← map_pow, ← map_mul] using (Ideal.Quotient.eq_zero_iff_mem.2 hn))
  have h := hb ∅ rfl
  simp only [ordered_product_endomorphism, alternating_sum_operator, Finset.sum_empty] at h
  simpa [Ideal.Quotient.eq_zero_iff_mem] using h

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
