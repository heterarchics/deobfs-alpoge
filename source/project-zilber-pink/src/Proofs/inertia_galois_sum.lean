import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.dedekind_zeta_functional_eq
import Proofs.artin_l_function_characters

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

def inertia_galois_sum (hr : Artin_from_Hecke) (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) : ℂ :=
  ∑ ψ ∈ all_characters_finset K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) * (choose_artin_l_function hr ψ).toFun v.asIdeal ^ k

variable (K L) in
def ramified_primes_set : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | ∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.under (𝓞 K) = v.asIdeal → Q.inertia Gal(L/K) ≠ ⊥}

end

end artin_l_function_frobenius
end invariant_function_structure
