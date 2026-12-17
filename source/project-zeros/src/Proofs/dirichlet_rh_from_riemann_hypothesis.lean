module

public import Proofs.dirichlet_critical_line
public import Proofs.l_function_vanishing
public import Proofs.zeta_nonzero_rh

@[expose] public section

namespace additive_combinatorics_sieve.dirichlet_l_function_rh

theorem riemann_hypothesis_implies_generalized_dirichlet_rh (hH : generalized_riemann_hypothesis) (h_poly_identity : RiemannHypothesis) :
    dirichlet_generalized_rh := by
  intro N _ χ s h0 h1 hz
  have hs1 : s ≠ 1 := by
    rintro rfl
    simp at h1
  have hz' : χ.primitiveCharacter.LFunction s = 0 :=
    l_function_vanishes_for_primitive χ h0 hs1 hz
  by_cases hc : χ.conductor = 1
  · have house_one_le_one_house_function_and_theta_polynomials : χ.primitiveCharacter = 1 := DirichletCharacter.level_one' _ hc
    rw [house_one_le_one_house_function_and_theta_polynomials] at hz'
    exact dirichlet_l_zero_implies_critical_line h_poly_identity χ.conductor h0 h1 hz'
  · exact dirichlet_l_function_zero_on_critical_line hH (DirichletCharacter.primitiveCharacter_isPrimitive χ) hc
      h0 h1 hz'

end additive_combinatorics_sieve.dirichlet_l_function_rh
