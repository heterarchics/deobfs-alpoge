import Proofs.bounded_integral_coefficients
import Proofs.integral_module_trace_bounds
set_option autoImplicit false

namespace derivation_frame_existence
theorem reduced_tau_implies_trace_integrality : hermite_reduction_conditions → derivations_existence_statement := by
  intro red n r
  choose c hc using red
  refine ⟨(∑ m ∈ Finset.range (n * r + 1), ⌈c m⌉₊) * (r * n), fun K L _ _ _ _ _ g l => ?_⟩
  have := (integral_module_trace_bounds.lattice_span K g).1
  obtain ⟨b, hb⟩ := hc _ (integral_module_trace_bounds.M K g) _ ((integral_module_trace_bounds.Q K g).comp (integral_module_trace_bounds.M K g).subtype.toAddMonoidHom) rfl (integral_module_trace_bounds.lattice_span K g).2.2
  exact integral_module_trace_bounds.fin K g c l b hb
end derivation_frame_existence
