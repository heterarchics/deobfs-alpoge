import Proofs.homogeneous_height_lift
import Proofs.adjoin_root_norm_hom

noncomputable section
namespace multivariate_polynomial_homogeneous.counting_degree_bounds.homogeneous_height_bounds
open bounded_height_framework
open D Polynomial

variable {F : Type} [Field F]

theorem resultant_map_commutes_root_height_and_homogeneous_degree (L : Type) [Field L] [Algebra F L] {G : (analytic_growth_bounds F)[X]} (hG : G.Monic) (H : (analytic_growth_bounds F)[X]) :
    MvPolynomial.map (algebraMap F L) (project_x G H) = project_x (lift L G) (lift L H) :=
  norm_commutes_with_ring_hom_multivariate_polynomial_homogeneous (MvPolynomial.map (algebraMap F L)) hG H

end multivariate_polynomial_homogeneous.counting_degree_bounds.homogeneous_height_bounds
