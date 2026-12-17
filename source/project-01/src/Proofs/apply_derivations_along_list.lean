import Proofs.valuation_degree_transcendence
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth

def shift_deriv {R K ι : Type} [CommRing R] [CommRing K] [Algebra R K] (D : ι → Derivation R K K) (l : List ι) (g : K) : K :=
  l.foldr (fun i x => D i x) g

end reduction_valuation_roth
