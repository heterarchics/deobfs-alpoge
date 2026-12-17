module
public import Proofs.bivariate_poly_degree_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations
open Polynomial

namespace aeval_eval_composition

theorem aeval_comp_eval2_identity {S : Type} [CommRing S] [Algebra ℚ S] (s t : S) :
    (MvPolynomial.aeval ![s, t]).toRingHom.comp (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) =
      eval₂RingHom (algebraMap ℚ S) s := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp
  · simp

end aeval_eval_composition

theorem aeval_eval2_corollary : aeval_eval_composition := by
  intro S _ _ G s t
  have h := Polynomial.hom_eval₂ G (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.aeval ![s, t]).toRingHom (MvPolynomial.X 1)
  rw [aeval_eval_composition.aeval_comp_eval2_identity] at h
  simpa [half_module_hom] using h

end bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations
