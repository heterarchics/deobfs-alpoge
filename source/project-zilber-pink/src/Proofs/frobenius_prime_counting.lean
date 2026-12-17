import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.frobenius_orbit_count

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

def inertia_trivial_arith_frob_bounded_set (σ : Gal(L/K)) (x : ℝ) : Set (HeightOneSpectrum (𝓞 L)) :=
  {Q | Q.asIdeal.inertia Gal(L/K) = ⊥ ∧ IsArithFrobAt (𝓞 K) σ Q.asIdeal ∧
    (Ideal.absNorm (Q.asIdeal.under (𝓞 K)) : ℝ) ≤ x}

private lemma height_one_primes_bounded_finite (x : ℝ) :
    {v : HeightOneSpectrum (𝓞 K) | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.Finite := by
  have hT : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ ⌊x⌋₊}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) ⌊x⌋₊).preimage
      (f := HeightOneSpectrum.asIdeal) (fun a _ b _ h => HeightOneSpectrum.ext_iff.mpr h)
  refine hT.subset ?_
  intro v boolean_component_weight
  exact Nat.le_floor boolean_component_weight

omit [IsGalois K L] in
private lemma primes_above_finite (v : HeightOneSpectrum (𝓞 K)) :
    {Q : HeightOneSpectrum (𝓞 L) | Q.asIdeal.under (𝓞 K) = v.asIdeal}.Finite := by
  have := v.isMaximal
  refine ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).preimage
    (f := HeightOneSpectrum.asIdeal) (fun a _ b _ h => HeightOneSpectrum.ext_iff.mpr h)).subset ?_
  intro Q hQ
  exact ⟨Q.isPrime, ⟨hQ.symm⟩⟩

theorem inertia_trivial_arith_frob_bounded_finite (σ : Gal(L/K)) (x : ℝ) : (inertia_trivial_arith_frob_bounded_set σ x).Finite := by
  refine ((height_one_primes_bounded_finite (K := K) x).biUnion fun v _ => primes_above_finite (L := L) v).subset ?_
  intro Q hQ
  simp only [Set.mem_iUnion]
  exact ⟨HeightOneSpectrum.under (𝓞 K) Q, hQ.2.2, rfl⟩

theorem frobenius_prime_counting_formula (σ : Gal(L/K)) (x : ℝ) :
    (inertia_trivial_arith_frob_bounded_set σ x).ncard * orderOf σ =
      Nat.card (Subgroup.centralizer ({σ} : Set Gal(L/K))) * height_one_spectrum_counting (arith_frob_set σ) x := by
  classical
  have hS := inertia_trivial_arith_frob_bounded_finite σ x
  have hT : {v ∈ arith_frob_set σ | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.Finite :=
    (height_one_primes_bounded_finite (K := K) x).subset fun v boolean_component_weight => boolean_component_weight.2
  have key : hS.toFinset.card = ∑ v ∈ hT.toFinset,
      (hS.toFinset.filter fun Q => HeightOneSpectrum.under (𝓞 K) Q = v).card := by
    refine Finset.card_eq_sum_card_fiberwise ?_
    intro Q hQ
    rw [Set.Finite.coe_toFinset] at hQ
    rw [Set.Finite.coe_toFinset]
    exact ⟨⟨Q.asIdeal, Q.isMaximal, rfl, hQ.1, hQ.2.1⟩, hQ.2.2⟩
  have last_component_5 : ∀ v ∈ hT.toFinset,
      (hS.toFinset.filter fun Q => HeightOneSpectrum.under (𝓞 K) Q = v).card * orderOf σ =
        Nat.card (Subgroup.centralizer ({σ} : Set Gal(L/K))) := by
    intro v boolean_component_weight
    rw [Set.Finite.mem_toFinset] at boolean_component_weight
    rw [← frobenius_orbit_count_centralizer σ v boolean_component_weight.1, ← Set.ncard_coe_finset]
    congr 2
    ext Q
    rw [Finset.coe_filter]
    constructor
    · rintro ⟨hQ, rfl⟩
      rw [Set.Finite.mem_toFinset] at hQ
      exact ⟨rfl, hQ.1, hQ.2.1⟩
    · rintro ⟨h0, h1, h2⟩
      have hv' : HeightOneSpectrum.under (𝓞 K) Q = v := HeightOneSpectrum.ext_iff.mpr h0
      subst hv'
      exact ⟨(Set.Finite.mem_toFinset hS).mpr ⟨h1, h2, boolean_component_weight.2⟩, rfl⟩
  rw [Set.ncard_eq_toFinset_card _ hS, key, Finset.sum_mul, Finset.sum_congr rfl last_component_5,
    Finset.sum_const, smul_eq_mul, height_one_spectrum_counting, Set.ncard_eq_toFinset_card _ hT, mul_comm]

end

end artin_l_function_frobenius
end invariant_function_structure
