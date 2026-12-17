import Proofs.degenerate_cone_sets
import Proofs.linear_form_transcendence
set_option autoImplicit false
namespace arithmetical_definability.linear_forms_and_transcendence_lifts
theorem step_indicator_diff_orthogonal_pair_lattice_steps : arithmetical_definability.fg_intersection_closed := fun _ _ _ _ h _ n =>
  haveI := h.1
  index_type_constructor h.2 fun a => n fun G m => a G m
end arithmetical_definability.linear_forms_and_transcendence_lifts
