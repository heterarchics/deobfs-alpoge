module
public import Proofs.algebraic_height_squares

@[expose] public section

namespace valuation_height_bounds_4.diophantine_square_bounded_propositions

open Polynomial

theorem separable_implies_nonzero_discriminant : separable_nonzero_discriminant := by
  intro g hpos hsep hdisc
  set G := g.map (Int.castRingHom ℚ) with hG
  have total_coeff_degree : G.natDegree = g.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) g
  have hres : resultant G (derivative G) = 0 := by
    have h_k_g_snd : resultant G (derivative G) =
        resultant G (derivative G) g.natDegree (g.natDegree - 1) := by
      rw [natDegree_derivative, total_coeff_degree]
    rw [h_k_g_snd, hG, derivative_map, resultant_map_map,
      resultant_deriv (natDegree_pos_iff_degree_pos.mp hpos), hdisc, mul_zero, map_zero]
  exact (resultant_eq_zero_iff.mp hres).2 hsep

end valuation_height_bounds_4.diophantine_square_bounded_propositions
