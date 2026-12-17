import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.galois_fixed_field_degree
import Proofs.frobenius_uniqueness
import Proofs.frobenius_prime_counting

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem height_one_prime_lifts_to_frobenius_set {σ : Gal(L/K)} (w : HeightOneSpectrum (𝓞 (fixed_field_of_zpowers σ)))
    (hw : w ∈ arith_frob_set (gal_of_fixed_field σ)) (hp : (Ideal.absNorm w.asIdeal).Prime)
    (hd : ¬ w.asIdeal ∣ differentIdeal ℤ (𝓞 (fixed_field_of_zpowers σ))) :
    ∃ Q ∈ inertia_trivial_arith_frob_bounded_set σ (Ideal.absNorm w.asIdeal), restrict_height_one_spectrum (fixed_field_of_zpowers σ) Q = w := by
  obtain ⟨Q, h_witness_exists_2, h_lies_over_3, hIE, hFE⟩ := hw
  have hw1 : w.asIdeal.ramificationIdx ℤ = 1 := by
    rw [dvd_differentIdeal_iff, not_not] at hd
    exact w.asIdeal.ramificationIdx_eq_one ℤ
  have sym_alg_map_eq : Q.ramificationIdx (𝓞 (fixed_field_of_zpowers σ)) = 1 :=
    (trivial_inertia_iff_unramified (K := fixed_field_of_zpowers σ) (L := L)).mp hIE
  have : Q.LiesOver w.asIdeal := ⟨h_lies_over_3.symm⟩
  have h_weighted_eq : Q.ramificationIdx ℤ = 1 := by
    rw [Ideal.ramificationIdx_tower (R := ℤ) w.asIdeal Q, hw1, sym_alg_map_eq]
  have h_q_exists_6 : Q.ramificationIdx (𝓞 K) = 1 := by
    have h := Ideal.ramificationIdx_tower (R := ℤ) (Q.under (𝓞 K)) Q
    rw [h_weighted_eq] at h
    exact (mul_eq_one.mp h.symm).2
  have hIK : Q.inertia Gal(L/K) = ⊥ := trivial_inertia_iff_unramified.mpr h_q_exists_6
  have hvw : w.asIdeal.under (𝓞 K) = Q.under (𝓞 K) := by rw [← h_lies_over_3, Ideal.under_under]
  have : w.asIdeal.LiesOver (Q.under (𝓞 K)) := ⟨hvw.symm⟩
  have hN : Ideal.absNorm (Q.under (𝓞 K)) = Ideal.absNorm w.asIdeal := by
    have h := Ideal.absNorm_pow_inertiaDeg (Q.under (𝓞 K)) w.asIdeal
    exact ((hp.pow_eq_iff).mp h).1
  have hcard : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) =
      Nat.card (𝓞 (fixed_field_of_zpowers σ) ⧸ Q.under (𝓞 (fixed_field_of_zpowers σ))) := by
    rw [h_lies_over_3, ← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      ← Ideal.absNorm_apply, hN]
  have transcendence_rank_bundle : IsArithFrobAt (𝓞 K) σ Q := by
    intro x
    have h := hFE x
    rw [hcard]
    convert h using 2
    exact RingOfIntegers.ext (gal_of_fixed_field_acts_as_sigma σ (x : L)).symm
  refine ⟨⟨Q, h_witness_exists_2.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩, ⟨hIK, transcendence_rank_bundle, ?_⟩, ?_⟩
  · show (Ideal.absNorm (Q.under (𝓞 K)) : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ)
    rw [hN]
  · exact HeightOneSpectrum.ext h_lies_over_3

end

end artin_l_function_frobenius
end invariant_function_structure
