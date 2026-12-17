module

public import Proofs.riemann_hypothesis_implication
public import Proofs.dirichlet_rh_from_riemann_hypothesis

@[expose] public section

namespace additive_combinatorics_sieve.dirichlet_l_function_rh

theorem riemann_hypothesis_implies_bound (hB : galois_chebotarev_hypothesis) (h_poly_identity : RiemannHypothesis) :
    dirichlet_generalized_rh :=
  riemann_hypothesis_implies_generalized_dirichlet_rh (riemann_hypothesis_implies_result hB h_poly_identity) h_poly_identity

end additive_combinatorics_sieve.dirichlet_l_function_rh
