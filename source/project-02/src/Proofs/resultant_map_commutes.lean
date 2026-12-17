import Proofs.multivar_poly_aeval_lift
import Proofs.adjoin_root_matrix_norm

noncomputable section
namespace bounded_height_framework.diophantine_height_bounds.coordinate_ring_property
open D Polynomial

variable {F : Type} [Field F]

theorem resultant_map_commutes_root_height_and_homogeneous_degree (L : Type) [Field L] [Algebra F L] {G : (analytic_growth_bounds F)[X]} (hG : G.Monic) (H : (analytic_growth_bounds F)[X]) :
    MvPolynomial.map (algebraMap F L) (residue_map_abbrev G H) = residue_map_abbrev (lift L G) (lift L H) :=
  norm_commutes_with_ring_hom_root_height_bounds_3 (MvPolynomial.map (algebraMap F L)) hG H

end bounded_height_framework.diophantine_height_bounds.coordinate_ring_property
