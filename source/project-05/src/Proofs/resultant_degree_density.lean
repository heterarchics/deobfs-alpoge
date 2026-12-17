module
public import Proofs.resultant_height_bounds_2

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3
open NumberField

theorem homogeneous_resultant_degree_squarefree_value_density_3_3 : homogeneous_resultant_degree_squarefree_value_density_3_2 := by
  intro F _ _ g
  unfold homogenize_polynomial_squarefree_value_density_3
  rw [add_comm]
  refine (MvPolynomial.isHomogeneous_X _ _).mul ?_
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hi' : i < 1 + g.natDegree := Finset.mem_range.mp hi
  have h := ((MvPolynomial.isHomogeneous_C (Fin 2) (g.coeff i)).mul
    ((MvPolynomial.isHomogeneous_X (𝓞 F) (0 : Fin 2)).pow i)).mul
    ((MvPolynomial.isHomogeneous_X (𝓞 F) (1 : Fin 2)).pow (g.natDegree - i))
  convert h using 1
  omega

end bounded_height_framework.squarefree_value_density_3
