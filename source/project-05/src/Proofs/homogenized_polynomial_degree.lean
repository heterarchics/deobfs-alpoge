module
public import Proofs.homogenized_polynomial_height

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3
open NumberField

theorem homogenized_is_homogeneous_instance : homogenized_is_homogeneous_squarefree_value_density_3 := by
  intro g
  unfold row_add_scaled
  rw [add_comm]
  refine (MvPolynomial.isHomogeneous_X _ _).mul ?_
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hi' : i < 1 + g.natDegree := Finset.mem_range.mp hi
  have h := ((MvPolynomial.isHomogeneous_C (Fin 2) ((g.coeff i : ℤ) : 𝓞 ℚ)).mul
    ((MvPolynomial.isHomogeneous_X (𝓞 ℚ) (0 : Fin 2)).pow i)).mul
    ((MvPolynomial.isHomogeneous_X (𝓞 ℚ) (1 : Fin 2)).pow (g.natDegree - i))
  convert h using 1
  omega

end bounded_height_framework.squarefree_value_density_3
