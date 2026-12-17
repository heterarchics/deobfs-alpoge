import Proofs.frame_support_degree_bound
import Proofs.frame_rank_valuation

namespace bounded_height_framework.algebraic_independence_bounding
open reduced_basis_valuation valuation_bounds_and_frames

theorem lattice_height_frame_properties : theorem_with_aux_conclusion := fun L _ _ _ _ _ _ _ =>
  { restricted_degree := ncard_nonzero_points_bound L
    form := degree_bound_on_radius L
    shift_deriv := degree_of_D_applied_bound L
    single := frame_separating_element L
    param := frame_unit_existence L
    mem := frame_membership_characterization L
    rank := frame_R_finrank_eq_bound L
    ext := frame_unique_by_x L }

end bounded_height_framework.algebraic_independence_bounding
