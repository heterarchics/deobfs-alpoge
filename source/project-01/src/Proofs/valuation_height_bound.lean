import Proofs.valuation_transcendence
import Proofs.valuation_span_dependence
set_option autoImplicit false
namespace transcendence_main_conjectures.valuation_integral_closure_2
open Set

theorem ht_monotone_in_diameter {K ι : Type} [Field K] [Fintype ι] {b : ι → K} {O : ValuationSubring K} {γ : O.ValueGroup} : derivation_approximation_framework.ht b O ≤ γ ↔ 1 ≤ γ ∧ ∀ i, O.valuation (b i) ≤ γ :=
  max_le_iff.trans (and_congr_right' (Finset.sup_le_iff.trans ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩))

theorem partial_in_weierstrass : transcendence_main_conjectures.eventual_universal_property := by
  intro k K _ _ _ _ ι _ ξ
  obtain ⟨n, l, y, a1, a2, a3⟩ := valuation_independence_extraction (k := k) ξ
  refine ⟨n, l, y, a1, a2, fun O hO => ?_, fun i => int _ _ fun O h => (O.valuation_le_one_iff _).1 (a3 O (fun a => h _ (Subalgebra.algebraMap_mem _ a)) 1 le_rfl
    (fun j => (O.valuation_le_one_iff _).2 (h _ (Algebra.subset_adjoin ⟨j, rfl⟩))) i)⟩
  have box_power := (ht_monotone_in_diameter (b := ξ) (O := O)).1 le_rfl
  have box_scalar_multiple := (ht_monotone_in_diameter (b := y) (O := O)).1 le_rfl
  exact le_antisymm (ht_monotone_in_diameter.2 ⟨box_scalar_multiple.1, a3 O hO _ box_scalar_multiple.1 box_scalar_multiple.2⟩) (ht_monotone_in_diameter.2 ⟨box_power.1, fun j => valuation_span_bound_valuation_integral_closure_2 O hO box_power.2 (a2 j)⟩)

end transcendence_main_conjectures.valuation_integral_closure_2
