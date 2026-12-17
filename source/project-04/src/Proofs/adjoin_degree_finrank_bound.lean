import Proofs.degree_finrank_bounds
import Proofs.finset_card_rank_bound
set_option autoImplicit false
namespace transcendence_main_conjectures.valuation_height_quasi_finite.S

theorem adjoin_degree_finrank_bound_main : transcendence_main_conjectures.S.adjoin_degree_finrank_bound := fun _ _ _ _ _ _ _ _ => adjoin_rank_bound_by_degree
end transcendence_main_conjectures.valuation_height_quasi_finite.S
