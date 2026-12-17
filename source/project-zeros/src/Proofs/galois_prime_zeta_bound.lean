import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.coprime_split_primes
import Proofs.dedekind_zeta_convergence
import Proofs.prime_ideal_zeta_sum
import Proofs.dedekind_zeta_asymptotics
import Proofs.zeta_prime_identity
import Proofs.prime_ideal_norm_bound
import Proofs.prime_ideal_zeta_bound_3
import Proofs.ramification_ideal_bounds
import Proofs.frobenius_uniqueness
import Proofs.prime_ideal_zeta_bound_2

namespace invariant_function_structure

namespace artin_l_frobenius

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma unramified_galois_prime_count {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (homogeneous_submodule_as_span : ∃ Q : Ideal (𝓞 F), Q.IsMaximal ∧ Ideal.relNorm (𝓞 K) Q = p.asIdeal)
    (nonvanishing_on_closed_ball : ¬ has_ramification_above K F p.asIdeal) :
    (IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F)).card = Module.finrank K F ∧
      ∀ P ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F), Ideal.absNorm P = Ideal.absNorm p.asIdeal := by
  obtain ⟨Q, hQ, hN⟩ := homogeneous_submodule_as_span
  have pm_intertwining : p.asIdeal.IsMaximal := p.isMaximal
  have hp0 : p.asIdeal ≠ ⊥ := p.ne_bot
  have hqm : (Q.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) Q
  have h1 := Ideal.relNorm_eq_pow_of_isMaximal Q (Q.under (𝓞 K))
  rw [hN] at h1
  have hqp : Q.under (𝓞 K) = p.asIdeal := by
    have hle : Q.under (𝓞 K) ≤ p.asIdeal := by
      have : (Q.under (𝓞 K)) ^ Q.inertiaDeg (𝓞 K) ≤ p.asIdeal := h1.ge
      have hpp : p.asIdeal.IsPrime := pm_intertwining.isPrime
      exact Ideal.IsPrime.le_of_pow_le this
    exact hqm.eq_of_le pm_intertwining.ne_top hle
  have hlo : Q.LiesOver p.asIdeal := ⟨hqp.symm⟩
  have hf1 : Q.inertiaDeg (𝓞 K) = 1 := by
    rw [hqp] at h1
    have h2 : Ideal.absNorm p.asIdeal ^ Q.inertiaDeg (𝓞 K) = Ideal.absNorm p.asIdeal ^ 1 := by
      rw [pow_one, ← map_pow, ← h1]
    have h3 : 2 ≤ Ideal.absNorm p.asIdeal := by
      have a1 : Ideal.absNorm p.asIdeal ≠ 0 := by
        rwa [Ne, Ideal.absNorm_eq_zero_iff]
      have a2 : Ideal.absNorm p.asIdeal ≠ 1 := by
        rw [Ne, Ideal.absNorm_eq_one_iff]; exact pm_intertwining.ne_top
      omega
    exact Nat.pow_right_injective h3 h2
  have h_lies_over_height_one : Q.inertia Gal(F/K) = ⊥ := by
    by_contra h
    exact nonvanishing_on_closed_ball ⟨Q, hQ, hqp, h⟩
  have he1 : Q.ramificationIdx (𝓞 K) = 1 := (smooth_sum_bound_property.trivial_inertia_iff_unramified).mp h_lies_over_height_one
  have h_ncard_finrank := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p.asIdeal (𝓞 F) Gal(F/K)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal Q Gal(F/K),
    Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal Q Gal(F/K), he1, hf1, mul_one, mul_one,
    IsGalois.card_aut_eq_finrank] at h_ncard_finrank
  refine ⟨?_, ?_⟩
  · rw [← h_ncard_finrank, ← Set.ncard_coe_finset, IsDedekindDomain.coe_primesOverFinset hp0]
  · intro P hP
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp0] at hP
    obtain ⟨hPp, hPl⟩ := hP
    have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
    have p_eq_maximal_ideal : P.IsMaximal := hPp.isMaximal hP0
    have e1 := Ideal.relNorm_eq_pow_of_isMaximal P p.asIdeal
    rw [Ideal.inertiaDeg_eq_of_isGaloisGroup p.asIdeal P Q Gal(F/K), hf1, pow_one] at e1
    rw [← Ideal.absNorm_relNorm (R := 𝓞 K) (S := 𝓞 F) (I := P), e1]

private lemma height_one_spectrum_injective (R : Type) [CommRing R] [IsDedekindDomain R] :
    Function.Injective (fun v : IsDedekindDomain.HeightOneSpectrum R => v.asIdeal) :=
  fun _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h

private lemma prime_norm_sum_over_fibers {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (s : ℝ)
    (hnorm : ∀ P ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F),
      Ideal.absNorm P = Ideal.absNorm p.asIdeal) :
    ∑ P ∈ (IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F)).preimage
        (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.asIdeal)
        ((height_one_spectrum_injective (𝓞 F)).injOn),
      (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) =
      ((IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F)).card : ℝ) *
        (Ideal.absNorm p.asIdeal : ℝ) ^ (-s) := by
  have hp0 : p.asIdeal ≠ ⊥ := p.ne_bot
  rw [Finset.sum_preimage (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.asIdeal) _ _
    (fun I : Ideal (𝓞 F) => (Ideal.absNorm I : ℝ) ^ (-s))]
  · rw [Finset.sum_congr rfl (fun P hP => by rw [hnorm P hP]), Finset.sum_const, nsmul_eq_mul]
  · intro I hI hr
    exfalso
    apply hr
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp0] at hI
    obtain ⟨hIp, lead_index_eq⟩ := hI
    exact ⟨⟨I, hIp, Ideal.ne_bot_of_liesOver_of_ne_bot hp0 I⟩, rfl⟩

private lemma zeta_sum_inequality_galois {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] (A : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (hA : ∀ p ∈ A, (∃ Q : Ideal (𝓞 F), Q.IsMaximal ∧ Ideal.relNorm (𝓞 K) Q = p.asIdeal) ∧
      ¬ has_ramification_above K F p.asIdeal) (s : ℝ) (hs : 1 < s) :
    (Module.finrank K F : ℝ) * A.primeIdealZetaSum s ≤
      (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))).primeIdealZetaSum s := by
  classical
  rw [NumberField.Set.primeIdealZetaSum_def, NumberField.Set.primeIdealZetaSum_def,
    ← tsum_mul_left,
    tsum_univ fun P : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)]
  refine Real.tsum_le_of_sum_le (fun _ => by positivity) (fun u => ?_)
  let fib : A → Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) := fun p =>
    (IsDedekindDomain.primesOverFinset p.1.asIdeal (𝓞 F)).preimage
      (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.asIdeal)
      ((height_one_spectrum_injective (𝓞 F)).injOn)
  have log_height_bound : ∀ p : A, (Module.finrank K F : ℝ) * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s) =
      ∑ P ∈ fib p, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) := by
    intro p
    obtain ⟨hc, hn⟩ := unramified_galois_prime_count p.1 (hA p.1 p.2).1 (hA p.1 p.2).2
    rw [prime_norm_sum_over_fibers p.1 s hn, hc]
  have hdisj : (u : Set A).PairwiseDisjoint fib := by
    intro p _ q _ hpq
    refine Finset.disjoint_left.mpr fun P hP hQ => hpq ?_
    simp only [fib, Finset.mem_preimage] at hP hQ
    rw [IsDedekindDomain.mem_primesOverFinset_iff p.1.ne_bot] at hP
    rw [IsDedekindDomain.mem_primesOverFinset_iff q.1.ne_bot] at hQ
    obtain ⟨_, hPl⟩ := hP
    obtain ⟨_, hQl⟩ := hQ
    have e1 := Ideal.over_def P.asIdeal p.1.asIdeal
    have e2 := Ideal.over_def P.asIdeal q.1.asIdeal
    exact Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext (e1.trans e2.symm))
  calc ∑ p ∈ u, (Module.finrank K F : ℝ) * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-s)
        = ∑ p ∈ u, ∑ P ∈ fib p, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) :=
          Finset.sum_congr rfl fun p _ => log_height_bound p
    _ = ∑ P ∈ u.biUnion fib, (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) :=
          (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑' P : IsDedekindDomain.HeightOneSpectrum (𝓞 F), (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) :=
          (sign_maps_zeta_bounds.zeta_function_summable F hs).sum_le_tsum _ (fun _ _ => by positivity)


theorem prime_ideal_zeta_sum_log_bound_artin_l_frobenius {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in nhdsWithin 1 (Set.Ioi 1),
      |(Module.finrank K F : ℝ) * (sign_maps_zeta_bounds.coprime_norm_image_primes K F m).primeIdealZetaSum s -
        Real.log (1 / (s - 1))| ≤ C := by
  classical
  obtain ⟨C1, h1⟩ := sign_maps_zeta_bounds.dedekind_zeta_log_asymptotic_near_one F
  obtain ⟨galois_ring_of_integers, h2⟩ := sign_maps_zeta_bounds.dedekind_zeta_log_bound F
  obtain ⟨ring_hom_commutes, h3⟩ := sign_maps_zeta_bounds.prime_ideal_zeta_sum_bounded F
  obtain ⟨nonarchimedean_absval_properties, h4⟩ := sign_maps_zeta_bounds.primeIdealZetaSum_bounded_by_degree_plus_const (K := K) (M := F) hm
  obtain ⟨denominator_clearing, h5⟩ := prime_ideal_zeta_sum.prime_ideal_zeta_sum_bound F
  obtain ⟨R, hR⟩ := congruence_subgroups_units.ramified_primes_finset (K := K) (M := F)
  set B : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) := {v | has_ramification_above K F v.asIdeal}
    with hB
  have hBf : B.Finite := by
    refine (R.finite_toSet.preimage (height_one_spectrum_injective (𝓞 K)).injOn).subset ?_
    intro v boolean_component_weight
    exact (hR v.asIdeal).mpr ⟨v.isMaximal, boolean_component_weight⟩
  set n : ℝ := (Module.finrank K F : ℝ) with hn
  have quadratic_form_real_part_nonnegativity : 0 ≤ n := by positivity
  refine ⟨|C1| + |galois_ring_of_integers| + |ring_hom_commutes| + |nonarchimedean_absval_properties| + |denominator_clearing| + n * B.ncard, ?_⟩
  filter_upwards [h1, self_mem_nhdsWithin] with s hsC hs
  obtain ⟨_, _, habs⟩ := hsC
  have hs : 1 < s := hs
  set S := sign_maps_zeta_bounds.coprime_norm_image_primes K F m
  set L := Real.log (1 / (s - 1))
  set U := (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
  set well_typed_assignment := {P : IsDedekindDomain.HeightOneSpectrum (𝓞 F) | (Ideal.absNorm P.asIdeal).Prime}
  set integral_valuation_subring_2 := {P : IsDedekindDomain.HeightOneSpectrum (𝓞 F) | ¬ (Ideal.absNorm P.asIdeal).Prime}
  have hU : U.primeIdealZetaSum s ≤ well_typed_assignment.primeIdealZetaSum s + integral_valuation_subring_2.primeIdealZetaSum s := by
    calc U.primeIdealZetaSum s ≤ (well_typed_assignment ∪ integral_valuation_subring_2).primeIdealZetaSum s :=
          sign_maps_zeta_bounds.prime_ideal_zeta_sum_monotone (fun P _ => by
            by_cases h : (Ideal.absNorm P.asIdeal).Prime
            · exact Or.inl h
            · exact Or.inr h) hs
      _ ≤ _ := sign_maps_zeta_bounds.prime_ideal_zeta_sum_subadditive _ _ hs
  have ideal_restriction_norm_bound : L - n * S.primeIdealZetaSum s ≤ |C1| + |galois_ring_of_integers| + |ring_hom_commutes| + |nonarchimedean_absval_properties| := by
    have a := (h2 s hs).2.2
    have b := h3 s hs
    have c := h4 s hs
    have d := (abs_sub_le_iff.mp habs).2
    linarith [le_abs_self C1, le_abs_self galois_ring_of_integers, le_abs_self ring_hom_commutes, le_abs_self nonarchimedean_absval_properties]
  have bound_monotone_exponent : n * S.primeIdealZetaSum s - L ≤ |C1| + |denominator_clearing| + n * B.ncard := by
    have hsub : S ⊆ (S \ B) ∪ B := fun v boolean_component_weight => by
      by_cases h : v ∈ B
      · exact Or.inr h
      · exact Or.inl ⟨boolean_component_weight, h⟩
    have e1 : S.primeIdealZetaSum s ≤ (S \ B).primeIdealZetaSum s + B.primeIdealZetaSum s :=
      (sign_maps_zeta_bounds.prime_ideal_zeta_sum_monotone hsub hs).trans (sign_maps_zeta_bounds.prime_ideal_zeta_sum_subadditive _ _ hs)
    have e2 : B.primeIdealZetaSum s ≤ B.ncard :=
      NumberField.Set.primeIdealZetaSum_le_card_of_finite hBf (by linarith)
    have eval_rename_sum_inr_eq_aeval_map : n * (S \ B).primeIdealZetaSum s ≤ U.primeIdealZetaSum s :=
      zeta_sum_inequality_galois (S \ B) (fun p hp => ⟨hp.1.2, hp.2⟩) s hs
    have bounded_rational_projection_from_linear_map := h5 s hs
    have d := (abs_sub_le_iff.mp habs).1
    have bounded_height_and_index_main_implication : n * S.primeIdealZetaSum s ≤ n * (S \ B).primeIdealZetaSum s + n * B.ncard := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) quadratic_form_real_part_nonnegativity
    linarith [le_abs_self C1, le_abs_self denominator_clearing]
  have hB0 : 0 ≤ n * (B.ncard : ℝ) := mul_nonneg quadratic_form_real_part_nonnegativity (Nat.cast_nonneg _)
  rw [abs_sub_le_iff]
  constructor
  · linarith [abs_nonneg galois_ring_of_integers, abs_nonneg ring_hom_commutes, abs_nonneg nonarchimedean_absval_properties]
  · linarith [abs_nonneg denominator_clearing, hB0]

end

end artin_l_frobenius

end invariant_function_structure
