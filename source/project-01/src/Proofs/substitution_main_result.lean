import Proofs.bounded_integral_coefficients
import Proofs.homogeneous_valuation_bound
set_option autoImplicit false

open MvPolynomial

namespace derivation_frame_existence

theorem implies_main_result_via_substitution : subst_operational_identities → valuation_substitution_properties := by
  intro pointwise_subset_of_family_eq n d L _ O F hF
  refine ⟨?_, fun a b m h x u v => (h x u v).imp fun j l => ((map_mul _ _ _).trans_le (mul_le_of_le_one_right' ((O.valuation_le_one_iff b).2 m))).trans l,
    fun g a d3 m c lo lo' => diophantine_approximation_and_covering.both O d3 hF ((pointwise_subset_of_family_eq n L F).2.2.1 _ d hF) c g.inv_mul g.mul_inv m (fun x u v => (lo x u v).imp fun j l => ?_) fun x u v => (lo' x u v).imp fun j l => ?_⟩
  · rintro ⟨F₀, rfl, sum_is_type_fn⟩ x u ⟨i, v⟩
    refine by_contra fun c => ?_
    have e := diophantine_approximation_and_covering.euler_relation_homogeneous O hF (fun i => ⟨x i, u i⟩) (fun j => not_le.1 fun l => c ⟨j, l⟩) i
    exact ((O.valuation_lt_one_iff ⟨x i, u i⟩).1 ((IsLocalRing.residue_eq_zero_iff _).1 (congrFun (sum_is_type_fn _ _ _ e.1 e.2) i))).ne v
  · rwa [← (pointwise_subset_of_family_eq n L _).2.2.2.2.2.2.2.1, (pointwise_subset_of_family_eq n L F).2.1, g.mul_inv, (pointwise_subset_of_family_eq n L F).1]
  · rwa [← (pointwise_subset_of_family_eq n L F).2.2.2.2.2.2.2.1]

end derivation_frame_existence
