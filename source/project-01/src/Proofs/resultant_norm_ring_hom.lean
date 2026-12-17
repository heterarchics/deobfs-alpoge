import Proofs.root_height_complexity_bound
import Proofs.adjoin_root_matrix_norm

namespace bounded_height_framework_2.D
open Polynomial

theorem resultant_map_commutes_root_height_bounds_3 : resultant_map_commutes_statement := by
  intro R S _ _ φ G H hG
  exact norm_commutes_with_ring_hom_root_height_bounds_3 (MvPolynomial.map φ) hG H

end bounded_height_framework_2.D
