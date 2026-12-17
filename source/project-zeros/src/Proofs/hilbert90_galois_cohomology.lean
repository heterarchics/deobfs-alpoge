import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.cyclotomic_quotient_cardinality
import Proofs.galois_unit_homomorphism
import Proofs.galois_unit_group_bounds
import Proofs.fractional_ideal_count
import Proofs.galois_ideal_multiplicity
import Proofs.dedekind_count_multiplicity
import Proofs.fractional_ideal_approximation

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace galois_divisor_group

open NumberField NumberField.InfinitePlace shift_operator_exact_sequences

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

open IsDedekindDomain

private def maximal_ideal_to_height_one_spectrum {F : Type} [Field F] [NumberField F] (Q : Ideal (𝓞 F)) (hQ : Q.IsMaximal) :
    HeightOneSpectrum (𝓞 F) :=
  ⟨Q, hQ.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField F)⟩

private lemma count_additive_on_product {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (a b : F)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a * b)) =
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) a) +
        FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) b) := by
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton, FractionalIdeal.count_mul]
  · simpa [FractionalIdeal.spanSingleton_eq_zero_iff] using ha
  · simpa [FractionalIdeal.spanSingleton_eq_zero_iff] using hb

private lemma galois_action_iterate (σ : Gal(M/K)) (S : Finset (Ideal (𝓞 K))) (i : ℕ)
    (z : Additive (unit_group_avoiding_ideals K M S)) :
    (((((endomorphism_on_additive_subgroup (galois_unit_homomorphism K M σ) (unit_group_avoiding_ideals K M S) (galAction_preserves_S_unit_group S σ)) ^ i) z).toMul :
      unit_group_avoiding_ideals K M S) : Mˣ) = galois_unit_homomorphism K M (σ ^ i) ((z.toMul : unit_group_avoiding_ideals K M S) : Mˣ) := by
  induction i with
  | zero => ext; simp [galois_unit_homomorphism]
  | succ i ih =>
    rw [pow_succ']
    change galois_unit_homomorphism K M σ ((((endomorphism_on_additive_subgroup (galois_unit_homomorphism K M σ) (unit_group_avoiding_ideals K M S)
      (galAction_preserves_S_unit_group S σ)) ^ i) z).toMul : Mˣ) = _
    rw [ih]
    ext
    simp [galois_unit_homomorphism, pow_succ', AlgEquiv.mul_apply]

private lemma galois_action_norm_product (σ : Gal(M/K)) (S : Finset (Ideal (𝓞 K))) (n : ℕ)
    (z : Additive (unit_group_avoiding_ideals K M S)) :
    ((((sum_of_iterated_endomorphism (endomorphism_on_additive_subgroup (galois_unit_homomorphism K M σ) (unit_group_avoiding_ideals K M S) (galAction_preserves_S_unit_group S σ)) n)
      z).toMul : unit_group_avoiding_ideals K M S) : Mˣ) =
      ∏ i ∈ Finset.range n, galois_unit_homomorphism K M (σ ^ i) ((z.toMul : unit_group_avoiding_ideals K M S) : Mˣ) := by
  have hsum : ∀ s : Finset ℕ, (∑ i ∈ s, (endomorphism_on_additive_subgroup (galois_unit_homomorphism K M σ) (unit_group_avoiding_ideals K M S)
      (galAction_preserves_S_unit_group S σ)) ^ i) z = ∑ i ∈ s, ((endomorphism_on_additive_subgroup (galois_unit_homomorphism K M σ) (unit_group_avoiding_ideals K M S)
      (galAction_preserves_S_unit_group S σ)) ^ i) z := fun s => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  rw [sum_of_iterated_endomorphism, hsum, toMul_sum, Subgroup.val_finsetProd]
  simp only [galois_action_iterate]

private lemma galois_norm_formula (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (m : M) :
    ∏ i ∈ Finset.range (Module.finrank K M), (σ ^ i) m = algebraMap K M (Algebra.norm K m) := by
  rw [Algebra.norm_eq_prod_automorphisms]
  have add_order_eq_n : orderOf σ = Module.finrank K M := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ]
    simpa [Nat.card_eq_fintype_card] using IsGalois.card_aut_eq_finrank K M
  rw [← add_order_eq_n, ← Fin.prod_univ_eq_prod_range (fun i => (σ ^ i) m)]
  refine Fintype.prod_bijective (fun i : Fin (orderOf σ) => σ ^ (i : ℕ)) ?_ _ _ (fun _ => rfl)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b hab => Fin.ext (pow_injOn_Iio_orderOf (Set.mem_Iio.2 a.2) (Set.mem_Iio.2 b.2) hab), ?_⟩
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hσ]

private lemma count_unit_is_zero (S : Finset (Ideal (𝓞 K))) (Q : HeightOneSpectrum (𝓞 M))
    (hQ : Q.asIdeal.under (𝓞 K) ∉ S) (u : Mˣ) (hu : u ∈ unit_group_avoiding_ideals K M S) :
    FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (u : M)) = 0 := by
  have h : u ∈ congruence_unit_subgroup M Q.asIdeal 0 := by
    simp only [unit_group_avoiding_ideals, Subgroup.mem_iInf] at hu
    exact hu Q.asIdeal ⟨Q.isMaximal, hQ⟩
  exact (unit_count_zero_iff Q u).1 h

private lemma galois_hilbert90_lemma (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hK : ideal_divisibility_property K (· ∈ S))
    (h_diff_det_hyp : ∀ p : Ideal (𝓞 K), p.IsMaximal → has_ramification_above K M p → p ∈ S)
    (x : Mˣ) (hx : x ∈ unit_group_avoiding_ideals K M S)
    (hN : ∏ i ∈ Finset.range (Module.finrank K M), galois_unit_homomorphism K M (σ ^ i) x = 1) :
    ∃ y ∈ unit_group_avoiding_ideals K M S, y / galois_unit_homomorphism K M σ y = x := by
  classical
  have hnorm : Algebra.norm K (x : M) = 1 := by
    have h1 := congrArg (fun u : Mˣ => (u : M)) hN
    simp only [Units.coe_prod, galois_unit_homomorphism, Units.coe_map, MonoidHom.coe_coe, Units.val_one] at h1
    rw [galois_norm_formula σ hσ] at h1
    exact (algebraMap K M).injective (by rw [h1, map_one])
  have : IsCyclic Gal(M/K) := ⟨⟨σ, fun g => Subgroup.mem_zpowers_iff.1 (hσ g)⟩⟩
  obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hσ hnorm
  have hyx : (y : M) = (x : M) * σ (y : M) := by
    rw [← hy]; field_simp
  have hinv : ∀ (k : ℕ) (Q : HeightOneSpectrum (𝓞 M)), Q.asIdeal.under (𝓞 K) ∉ S →
      FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M))
        ((σ ^ k) (y : M))) =
      FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) := by
    intro k Q hQ
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih]
      have e : (σ ^ k) (y : M) = (σ ^ k) (x : M) * (σ ^ (k + 1)) (y : M) := by
        rw [pow_succ, AlgEquiv.mul_apply, ← map_mul, ← hyx]
      have hxk : galois_unit_homomorphism K M (σ ^ k) x ∈ unit_group_avoiding_ideals K M S := galAction_preserves_S_unit_group S (σ ^ k) x hx
      have h0 := count_unit_is_zero S Q hQ _ hxk
      simp only [galois_unit_homomorphism, Units.coe_map, MonoidHom.coe_coe] at h0
      rw [e, count_additive_on_product Q _ _ ((map_ne_zero (σ ^ k)).2 x.ne_zero) ((map_ne_zero (σ ^ (k + 1))).2 y.ne_zero), h0, zero_add]
  have h_valuation_filtration : ∀ Q Q' : HeightOneSpectrum (𝓞 M), Q.asIdeal.under (𝓞 K) = Q'.asIdeal.under (𝓞 K) →
      Q.asIdeal.under (𝓞 K) ∉ S →
      FractionalIdeal.count M Q' (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) =
      FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) := by
    intro Q Q' h hQ
    obtain ⟨τ, hτ⟩ := maximal_ideal_under_galois Q.asIdeal Q'.asIdeal Q.isMaximal Q'.isMaximal h
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, σ ^ k = τ := mem_powers_iff_mem_zpowers.2 (hσ τ)
    rw [fractional_ideal_count_galois (σ ^ k) Q Q' hτ, hinv k Q hQ]
  let c : HeightOneSpectrum (𝓞 K) → ℤ := fun p =>
    if h : ∃ Q : HeightOneSpectrum (𝓞 M), Q.asIdeal.under (𝓞 K) = p.asIdeal then
      (if p.asIdeal ∈ S then 0 else
        FractionalIdeal.count M h.choose
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)))
    else 0
  have h_product_bound_2 : ∀ᶠ p : HeightOneSpectrum (𝓞 K) in Filter.cofinite, c p = 0 := by
    have hfin := FractionalIdeal.finite_factors (K := M)
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M))
    rw [Filter.eventually_cofinite] at hfin ⊢
    refine (hfin.biUnion fun Q _ =>
      (show ({p : HeightOneSpectrum (𝓞 K) | p.asIdeal = Q.asIdeal.under (𝓞 K)}).Subsingleton from
        fun p1 h1 p2 h2 => HeightOneSpectrum.ext (h1.trans h2.symm)).finite).subset ?_
    intro p hp
    have hp : ¬ c p = 0 := hp
    by_cases h : ∃ Q : HeightOneSpectrum (𝓞 M), Q.asIdeal.under (𝓞 K) = p.asIdeal
    · by_cases hS' : p.asIdeal ∈ S
      · exact absurd (by simp only [c, dif_pos h, if_pos hS']) hp
      · have hp' : ¬ FractionalIdeal.count M h.choose
            (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) = 0 := by
          simpa only [c, dif_pos h, if_neg hS'] using hp
        exact Set.mem_iUnion₂.2 ⟨h.choose, hp', h.choose_spec.symm⟩
    · exact absurd (by simp only [c, dif_neg h]) hp
  let b : FractionalIdeal (nonZeroDivisors (𝓞 K)) K :=
    ∏ᶠ p : HeightOneSpectrum (𝓞 K), (p.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ c p
  have hcb : ∀ p, FractionalIdeal.count K p b = c p := fun p =>
    FractionalIdeal.count_finprod K p c h_product_bound_2
  obtain ⟨t, ht⟩ : ∃ t : Kˣ, ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∉ S →
      FractionalIdeal.count K p (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (t : K)) =
        c p := by
    by_cases corollary_Q : b = 0
    · refine ⟨1, fun p _ => ?_⟩
      rw [← hcb p, corollary_Q, FractionalIdeal.count_zero, Units.val_one,
        FractionalIdeal.spanSingleton_one, FractionalIdeal.count_one]
    · obtain ⟨t, ht⟩ := fractional_ideal_approximation_galois_divisor_group S hK b corollary_Q
      exact ⟨t, fun p hp => (ht p hp).trans (hcb p)⟩
  have htne : algebraMap K M (t : K) ≠ 0 := (map_ne_zero _).2 t.ne_zero
  let M_component : Mˣ := Units.mk0 (algebraMap K M (t : K)) htne
  have sigma_tendsto_2 : σ (algebraMap K M (t : K)) = algebraMap K M (t : K) := σ.commutes _
  refine ⟨y / M_component, ?_, ?_⟩
  · simp only [unit_group_avoiding_ideals, Subgroup.mem_iInf]
    rintro Q ⟨h_witness_exists_2, h_q_lt_two_pow⟩
    have pm_intertwining : (Q.under (𝓞 K)).IsMaximal := by
      haveI := h_witness_exists_2
      first | infer_instance | exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal | exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q
    let v := maximal_ideal_to_height_one_spectrum Q h_witness_exists_2
    let p := maximal_ideal_to_height_one_spectrum (Q.under (𝓞 K)) pm_intertwining
    refine (unit_count_zero_iff v (y / M_component)).2 ?_
    have e1 : (y : M) = ((y / M_component : Mˣ) : M) * algebraMap K M (t : K) := by
      simp [M_component, Units.val_div_eq_div_val, htne]
    have h1 := count_additive_on_product v ((y / M_component : Mˣ) : M) (algebraMap K M (t : K)) (Units.ne_zero _) htne
    rw [← e1] at h1
    have h2 := count_unramified_extension_invariance p v rfl (fun h => h_q_lt_two_pow (h_diff_det_hyp _ pm_intertwining h)) (t : K)
    have h3 := ht p h_q_lt_two_pow
    have hex : ∃ Q' : HeightOneSpectrum (𝓞 M), Q'.asIdeal.under (𝓞 K) = p.asIdeal := ⟨v, rfl⟩
    have h4 : c p = FractionalIdeal.count M v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) := by
      simp only [c, dif_pos hex]
      rw [if_neg (show p.asIdeal ∉ S from h_q_lt_two_pow)]
      exact h_valuation_filtration v hex.choose hex.choose_spec.symm h_q_lt_two_pow
    linarith
  · apply Units.ext
    simp only [Units.val_div_eq_div_val, galois_unit_homomorphism, Units.coe_map, MonoidHom.coe_coe, map_div₀,
      M_component, Units.val_mk0, sigma_tendsto_2]
    rw [← hy]
    have : σ (y : M) ≠ 0 := (map_ne_zero σ).2 y.ne_zero
    field_simp

theorem hilbert90_cohomology_trivial (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) (hK : ideal_divisibility_property K (· ∈ S))
    (h_diff_det_hyp : ∀ p : Ideal (𝓞 K), p.IsMaximal → has_ramification_above K M p → p ∈ S) :
    Nat.card (quotient_ker_sum_mod_range_one_minus_sigma (endomorphism_on_additive_subgroup (galois_unit_homomorphism K M σ) (unit_group_avoiding_ideals K M S) (galAction_preserves_S_unit_group S σ)) (Module.finrank K M)) = 1 := by
  classical
  have key : (sum_of_iterated_endomorphism (endomorphism_on_additive_subgroup (galois_unit_homomorphism K M σ) (unit_group_avoiding_ideals K M S) (galAction_preserves_S_unit_group S σ))
      (Module.finrank K M)).ker ≤
      (1 - endomorphism_on_additive_subgroup (galois_unit_homomorphism K M σ) (unit_group_avoiding_ideals K M S) (galAction_preserves_S_unit_group S σ)).range := by
    intro z hz
    have hN : ∏ i ∈ Finset.range (Module.finrank K M),
        galois_unit_homomorphism K M (σ ^ i) ((z.toMul : unit_group_avoiding_ideals K M S) : Mˣ) = 1 := by
      have h0 : (sum_of_iterated_endomorphism (endomorphism_on_additive_subgroup (galois_unit_homomorphism K M σ) (unit_group_avoiding_ideals K M S) (galAction_preserves_S_unit_group S σ))
          (Module.finrank K M)) z = 0 := hz
      rw [← galois_action_norm_product, h0]
      rfl
    obtain ⟨y, hy, hyx⟩ := galois_hilbert90_lemma σ hσ S hK h_diff_det_hyp _ (z.toMul).2 hN
    refine ⟨Additive.ofMul ⟨y, hy⟩, ?_⟩
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [← hyx]
    rfl
  have hsub : Subsingleton (quotient_ker_sum_mod_range_one_minus_sigma (endomorphism_on_additive_subgroup (galois_unit_homomorphism K M σ) (unit_group_avoiding_ideals K M S)
      (galAction_preserves_S_unit_group S σ)) (Module.finrank K M)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
    exact QuotientAddGroup.eq.2 (by rw [AddSubgroup.mem_addSubgroupOf]; exact key (-a + b).2)
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨hsub, ⟨0⟩⟩

end galois_divisor_group

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
