module
public import Proofs.integral_closure_valuation_transcendence
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main

namespace integral_closure_iff_adjoin

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem range_union_singleton_subset_valuation_subring_iff (t : K) (O : ValuationSubring K) :
    Set.range (algebraMap k K) ∪ {t} ⊆ (O.toSubring : Set K) ↔ valuation_subring_contains_base k K O ∧ t ∈ O := by
  simp only [Set.union_subset_iff, Set.singleton_subset_iff, Set.range_subset_iff]
  rfl

theorem integral_closure_characterization_transcendental_adjoin_structure (t x : K) :
    x ∈ elements_in_all_valuation_rings_containing_t k K t ↔ x ∈ integralClosure (Subring.closure (Set.range (algebraMap k K) ∪ {t})) K := by
  rw [← Subalgebra.mem_toSubring, ← iInf_valuationSubring_superset, Subring.mem_iInf]
  refine ⟨fun h V ↦ ?_, fun h O hO ht ↦ ?_⟩
  · obtain ⟨hc, ht⟩ := (range_union_singleton_subset_valuation_subring_iff t V.1).1 V.2
    exact h V.1 hc ht
  · exact h ⟨O, (range_union_singleton_subset_valuation_subring_iff t O).2 ⟨hO, ht⟩⟩

end integral_closure_iff_adjoin

open integral_closure_iff_adjoin in
theorem holds_valuation_transcendence_main : integral_closure_iff_adjoin := by
  intro k K _ _ _ t x
  rw [integral_closure_characterization_transcendental_adjoin_structure, ← Algebra.adjoin_eq_ring_closure, mem_integralClosure_iff]
  exact Iff.rfl

end bounded_height_framework.valuation_transcendence_main
