import Proofs.weierstrass_elliptic_curve
import Proofs.galois_weierstrass_curve
import Proofs.projective_curve_scalar_multiple
import Proofs.elliptic_curve_torsion

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual galois_stabilizer_arithmetic

theorem elliptic_curve_rational_point_existence_valuation_independence_main_theorems_3 : elliptic_curve_rational_point_existence_valuation_independence_main_theorems_2 := by
  intro K _ W _
  haveI : (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic).IsElliptic :=
    inferInstanceAs (WeierstrassCurve.map W (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)).IsElliptic
  obtain ⟨hprime, h_homogeneous_in_set, hsmooth, h_house_bound⟩ := dual_namespace_instance (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic)
  obtain ⟨A, c, θ, -, hθ, hA⟩ := (galois_weierstrass_points.points_form_nonempty_subtype hprime h_homogeneous_in_set hsmooth).equivariant_bijejection_and_evaluation
    (dual_construction_isomorphism (W.baseChange algebraic_closure_Q_galois_stabilizer_arithmetic) (fun P => P.point.out) fun P => (Quotient.out_eq P.point).symm)
  exact ⟨A, c, θ, galois_weierstrass_points.dim_one_from_four_two_torsion_points A θ h_house_bound,
    fun R _ e y hy => (hA R e y hy).trans (galois_weierstrass_points.homogeneous_vanishing_iff_polynomial_vanishing hprime h_homogeneous_in_set hsmooth e y),
    fun P => ⟨(θ P).point.out, hθ P, (Quotient.out_eq _).symm⟩⟩

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
