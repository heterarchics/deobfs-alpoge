import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.artin_l_function_characters
import Proofs.inertia_galois_sum

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

attribute [local instance] FractionRing.liftAlgebra

private lemma ramification_index_at_least_two (v : HeightOneSpectrum (𝓞 K)) (boolean_component_weight : v ∈ ramified_primes_set K L)
    (Q : Ideal (𝓞 L)) (h_witness_exists_2 : Q.IsMaximal) (hQ : Q.under (𝓞 K) = v.asIdeal) :
    2 ≤ Q.ramificationIdx (𝓞 K) := by
  have hI : Q.inertia Gal(L/K) ≠ ⊥ := boolean_component_weight Q h_witness_exists_2 hQ
  have : Q.LiesOver v.asIdeal := ⟨hQ.symm⟩
  have hv' : v.asIdeal.IsMaximal := v.isMaximal
  have h1 : 1 < Nat.card (Q.inertia Gal(L/K)) := (Subgroup.one_lt_card_iff_ne_bot _).mpr hI
  rw [Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal Q,
    Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q Gal(L/K)] at h1
  omega

omit [IsGalois K L] in
private lemma ramification_power_divides_different (v : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 L))
    (hQ : Q ∈ v.asIdeal.primesOver (𝓞 L)) :
    Q ^ (Q.ramificationIdx (𝓞 K) - 1) ∣ differentIdeal (𝓞 K) (𝓞 L) := by
  have hv' : v.asIdeal.IsMaximal := v.isMaximal
  have hdvd : Q ^ Q.ramificationIdx (𝓞 K) ∣ v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 L) v.ne_bot]
    exact Finset.dvd_prod_of_mem _ (by simpa using hQ)
  exact pow_sub_one_dvd_differentIdeal (𝓞 K) Q _ v.ne_bot hdvd

theorem ramified_primes_finite_artin_l_function_frobenius : (ramified_primes_set K L).Finite := by
  have hD : differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  have hD' : (differentIdeal (𝓞 K) (𝓞 L)).under (𝓞 K) ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
    exact Ideal.under_ne_bot_of_integral_mem hx0 hx (Algebra.IsIntegral.isIntegral x)
  refine (Ideal.finite_factors hD').subset ?_
  intro v boolean_component_weight
  have existence_of_differentiable_determinant_function : RingHom.ker (algebraMap (𝓞 K) (𝓞 L)) ≤ v.asIdeal := by
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 K) (𝓞 L))).mp
      (FaithfulSMul.algebraMap_injective _ _)]
    exact bot_le
  have hv' : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨Q, h_witness_exists_2, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) v.asIdeal existence_of_differentiable_determinant_function
  have h2 := ramification_index_at_least_two v boolean_component_weight Q h_witness_exists_2 hQ
  have hmem : Q ∈ v.asIdeal.primesOver (𝓞 L) := ⟨h_witness_exists_2.isPrime, ⟨hQ.symm⟩⟩
  have h := ramification_power_divides_different v Q hmem
  have transc_rank_props : Q ∣ differentIdeal (𝓞 K) (𝓞 L) := (dvd_pow_self Q (by omega)).trans h
  change v.asIdeal ∣ _
  rw [Ideal.dvd_iff_le] at transc_rank_props ⊢
  rw [← hQ]
  exact Ideal.comap_mono transc_rank_props

theorem product_ramified_primes_divides_different_squared :
    (∏ v ∈ (ramified_primes_finite_artin_l_function_frobenius (K := K) (L := L)).toFinset, v.asIdeal).map
        (algebraMap (𝓞 K) (𝓞 L)) ∣ differentIdeal (𝓞 K) (𝓞 L) ^ 2 := by
  classical
  rw [show ∀ I : Ideal (𝓞 K), I.map (algebraMap (𝓞 K) (𝓞 L)) =
      Ideal.mapHom (algebraMap (𝓞 K) (𝓞 L)) I from fun _ => rfl, map_prod]
  simp only [Ideal.mapHom_apply]
  apply Finset.prod_dvd_of_coprime
  · intro v _ w _ hvw
    simp only [Function.onFun]
    rw [Ideal.isCoprime_iff_sup_eq, ← Ideal.map_sup,
      v.isMaximal.coprime_of_ne w.isMaximal (fun h => hvw (HeightOneSpectrum.ext h)), Ideal.map_top]
  · intro v boolean_component_weight
    rw [Set.Finite.mem_toFinset] at boolean_component_weight
    have hv' : v.asIdeal.IsMaximal := v.isMaximal
    rw [Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 L) v.ne_bot]
    apply Finset.prod_dvd_of_coprime
    · intro P hP Q hQ hPQ
      simp only [Function.onFun]
      have hP' : P ∈ v.asIdeal.primesOver (𝓞 L) := by simpa using hP
      have hQ' : Q ∈ v.asIdeal.primesOver (𝓞 L) := by simpa using hQ
      apply IsCoprime.pow
      rw [Ideal.isCoprime_iff_sup_eq]
      exact (Ideal.isMaximal_of_mem_primesOver hP').coprime_of_ne
        (Ideal.isMaximal_of_mem_primesOver hQ') hPQ
    · intro P hP
      have hP' : P ∈ v.asIdeal.primesOver (𝓞 L) := by simpa using hP
      have p_eq_maximal_ideal : P.IsMaximal := Ideal.isMaximal_of_mem_primesOver hP'
      have h2 := ramification_index_at_least_two v boolean_component_weight P p_eq_maximal_ideal hP'.2.over.symm
      have h := ramification_power_divides_different v P hP'
      calc P ^ P.ramificationIdx (𝓞 K) ∣ P ^ ((P.ramificationIdx (𝓞 K) - 1) * 2) :=
            pow_dvd_pow _ (by omega)
        _ = (P ^ (P.ramificationIdx (𝓞 K) - 1)) ^ 2 := pow_mul _ _ _
        _ ∣ _ := pow_dvd_pow_of_dvd h 2

end

end artin_l_function_frobenius
end invariant_function_structure
