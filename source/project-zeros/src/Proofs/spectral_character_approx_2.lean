module

public import Proofs.artin_l_function_series

@[expose] public section

namespace spectral_character_approximation

open NumberField IsDedekindDomain

noncomputable section

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L] [IsGalois K M]
  {V : Type} [AddCommGroup V] [Module ℂ V]

variable (M) in
def def_spectral_character_approximation (ρ : Representation ℂ Gal(L/K) V) : Gal(M/ℚ) → ℂ :=
  induced_function (decomposition_subgroup K M) (phi_eval_on_decomposition fun g : Gal(M/K) => rep_character_value ρ (AlgEquiv.restrictNormalHom L g))

end

end spectral_character_approximation
