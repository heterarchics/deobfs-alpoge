import Proofs.analytic_diophantine_approx
import Proofs.analytic_root_selection

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.analytic_root_selection

theorem exists_root_at_places : one_implies_rho := fun a _ _ _ P p hA hD => (cons_zero_extend a P p hA hD).imp fun _ h =>
  ⟨fun w m => (h w m).1, fun w m => ⟨(h w m).2.1, Set.ext_iff.1 (h w m).2.2⟩⟩

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.analytic_root_selection
