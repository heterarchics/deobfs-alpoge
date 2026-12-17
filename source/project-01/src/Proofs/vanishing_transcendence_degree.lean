import Proofs.valuation_extension_foundations
import Proofs.integral_closure_trace
set_option autoImplicit false
namespace transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent
open Submodule
theorem rational_theta_series : existence_filter_structure := fun _ _ _ _ _ _ _ _ _ x X s _ h k => axiomatization_bundle.rational_theta_series fun j => axiomatization_bundle.one_2 _ (span_le.2 (Set.range_subset_iff.2 k)) fun O o z => by
  obtain ⟨i, -, q⟩ := (Finset.le_sup_iff (pow_pos (O.valuation.pos_iff.2 z) s)).1
    ((pow_le_pow_left' (Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ j)) s).trans (h O o))
  exact ⟨X i, subset_span ⟨i, rfl⟩, q⟩
theorem trace_in_span_power : trace_span_power_bound := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j i t h => axiomatization_bundle.trace_in_span_power i t fun O o _ a b =>
  (h O o).trans (pow_le_pow_left' (max_le a (Finset.sup_le fun i _ => b i)) j)
end transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent
