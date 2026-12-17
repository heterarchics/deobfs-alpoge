import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.dedekind_zeta_functional_eq

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

def choose_artin_l_function (hr : Artin_from_Hecke) (ψ : Gal(L/K) →* ℂˣ) : HeckeCharacter K :=
  (hr K L ψ).choose

variable (K L) in
def all_characters_finset : Finset (Gal(L/K) →* ℂˣ) :=
  (Set.finite_univ : (Set.univ : Set (Gal(L/K) →* ℂˣ)).Finite).toFinset

def fourier_coefficient_sum (hr : Artin_from_Hecke) (σ : Gal(L/K)) (n : ℕ) : ℂ :=
  ∑ ψ ∈ all_characters_finset K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) * (choose_artin_l_function hr ψ).ideal_power_sum_complex n

open scoped Classical in
def weighted_prime_power_log_sum (σ : Gal(L/K)) (n : ℕ) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ arith_frob_set τ then
      Real.log (Ideal.absNorm v.asIdeal) else 0

def count_ideals_with_norm_n (σ : Gal(L/K)) (n : ℕ) : ℕ :=
  {v ∈ arith_frob_set σ | Ideal.absNorm v.asIdeal = n}.ncard

end

end artin_l_function_frobenius
end invariant_function_structure
