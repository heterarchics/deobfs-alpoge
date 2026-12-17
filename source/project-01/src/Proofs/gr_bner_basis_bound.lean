import Proofs.bounded_vanishing_degree
import Proofs.degree_preservation_noetherian

set_option autoImplicit false
namespace bounded_degree_ideal_bounds.noetherian_degree_bound

theorem bounded_gr_bner_basis_alias : bounded_degree_ideal_bounds.bounded_vanishing_limit.bounded_gr_bner_basis := fun _ k _ _ _ _ _ m J => by
  obtain ⟨G, f, h⟩ := finite_degree_bound_for_noetherian_ideal (k := k) m J ⊥
  exact ⟨f.toFinset, fun φ p q z => (h φ bot_le p q z).imp fun _ a => ⟨f.mem_toFinset.2 a.1, a.2⟩⟩

end bounded_degree_ideal_bounds.noetherian_degree_bound
