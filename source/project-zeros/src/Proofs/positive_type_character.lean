module

public import Proofs.artin_l_function_series
public import Proofs.induced_character_orthogonality_2
public import Proofs.hecke_character_lseries_2
public import Proofs.artin_from_hecke
public import Proofs.dirichlet_series_analytic_data
public import Proofs.generalized_rh_nonvanishing

@[expose] public section

namespace spectral_character_approximation

open NumberField IsDedekindDomain

noncomputable section

open scoped Classical in
def character_triviality_indicator {H : Type*} [Group H] (ψ : H →* ℂˣ) : ℕ :=
  if ψ = 1 then 1 else 0

def positive_type_character {G : Type*} [Group G] [Fintype G] (χ : G → ℂ) : Prop :=
  ∀ θ : G → ℂ, positive_definite θ → 0 ≤ (∑ g, θ g * χ g).re

end

end spectral_character_approximation
