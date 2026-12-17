module
public import Proofs.minor_divisibility_lifting

public section

namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_ring_division_transfer

theorem main_result_valuation_ring_division_transfer_2 : hypotheses_implies_denominator_ideal := by
  intro hloc R K _ _ _ g F i
  have := (hloc R K F.injective (F.den i) (F.den_ne_zero i)).1
  have htop : (1 : adjoin_inverse_eval K (F.den i)) ∈
      Ideal.map (algebraMap R (adjoin_inverse_eval K (F.den i))) (Ideal.span (Set.range F.minor)) := by
    have h_det_formula : algebraMap R (adjoin_inverse_eval K (F.den i)) ∘ F.minor = (F.graded_localization i).minor :=
      funext fun E ↦ (F.minor_eq i E).symm
    rw [Ideal.map_span, ← Set.range_comp, h_det_formula, (F.graded_localization i).h_span_eq_top]
    exact Submodule.mem_top
  obtain ⟨⟨⟨a, ha⟩, ⟨_, m, rfl⟩⟩, hm⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (F.den i)) _).mp htop
  rw [one_mul] at hm
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (F.den i)) hm
  refine ⟨n + m, ?_⟩
  rw [pow_add, hn]
  exact Ideal.mul_mem_left _ _ ha

end bounded_height_framework_2.gaussian_theta_transformations.valuation_ring_division_transfer
