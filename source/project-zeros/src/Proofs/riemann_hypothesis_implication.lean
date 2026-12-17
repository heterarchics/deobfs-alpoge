module

public import Proofs.dirichlet_rh_statement
public import Proofs.dirichlet_lfunction_nonvanishing
public import Proofs.zeta_nonzero_rh

@[expose] public section

namespace additive_combinatorics_sieve.dirichlet_l_function_rh

theorem riemann_hypothesis_implies_result (hB : galois_chebotarev_hypothesis) (h_poly_identity : RiemannHypothesis) :
    generalized_riemann_hypothesis := by
  intro N _ χ s hs h
  by_cases hχ : χ = 1
  · subst hχ
    exact dirichlet_l_nonzero_rh h_poly_identity N hs (h.resolve_left fun h' => h' rfl)
  · exact dirichlet_lfunction_nonvanishing hB hχ hs

end additive_combinatorics_sieve.dirichlet_l_function_rh
