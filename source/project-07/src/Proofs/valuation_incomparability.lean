module
public import Proofs.valuation_approximation_bounds

@[expose] public section

namespace bounded_height_framework.valuation_transcendence_main

theorem incomparability_of_valuation_rings_result : incomparability_of_valuation_rings := by
  intro F K _ _ _ _ O O' hO h_comap_bound hle
  refine le_antisymm hle fun x hx => ?_
  obtain ⟨c, hc⟩ := h_comap_bound.2 x hx
  have hnon : x - algebraMap F K c ∈ O.nonunits :=
    (ValuationSubring.nonunits_le_nonunits.mpr hle) (O'.mem_nonunits_iff.mpr hc)
  have hmem : x - algebraMap F K c ∈ O :=
    (O.valuation_le_one_iff _).mp (le_of_lt (O.mem_nonunits_iff.mp hnon))
  simpa using O.add_mem _ _ hmem (hO.1 c)

end bounded_height_framework.valuation_transcendence_main
