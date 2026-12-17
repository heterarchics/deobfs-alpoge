import Proofs.valuation_subalgebra_property
import Proofs.valuation_subalgebra_construction

noncomputable section

open MvPolynomial derivation_frame_existence ideal_saturation_main_theorems.valuation_ring_ideal_equivalence

namespace ideal_saturation_main_theorems.G

open eval_subst_valuation in
theorem extended_hypothesis_implies_minimal_valuation_subalgebra : extended_hypothesis_structure → adapted_step_submodule_bounds := by
  intro _ N K R _ _ _ x O x0 o
  obtain ⟨l₀, n0, max_valuation⟩ := top O x0
  obtain ⟨B, h, d, k⟩ := ring (K := K) o n0 max_valuation
  refine ⟨B, Set.ext fun a => (h a).trans ⟨?_, ?_⟩, d, ⟨l₀, n0, fun j => (adjugate_times_eval n0).2 (max_valuation j)⟩, fun l n =>
    ⟨fun q => (k l (good_filter max_valuation n q)).1, fun B' d' q => (k l (good_filter max_valuation n fun j => (d' _ (q j)).1)).2 B' (fun a m => (d' a m).2) q⟩⟩
  · rintro ⟨f, g, m, a, b, e, r⟩
    exact ⟨f, g, m, l₀, a, b, n0, fun j => (adjugate_times_eval n0).2 (max_valuation j), (div_valuation_eq_one (pow_ne_zero _ n0)).2 e, r⟩
  · rintro ⟨f, g, m, l, a, b, n, q, e, r⟩
    exact ⟨f, g, m, a, b, ((div_valuation_eq_one (pow_ne_zero _ n)).1 e).trans (by rw [map_pow, map_pow, good_filter max_valuation n q]), r⟩

end ideal_saturation_main_theorems.G
