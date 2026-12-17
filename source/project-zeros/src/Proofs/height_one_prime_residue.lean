module

public import Proofs.artin_l_function_series
public import Proofs.galois_level_set_finiteness
public import Proofs.frobenius_inertia_counting

@[expose] public section

namespace spectral_character_approximation.l_function_analytic.height_one_prime_residue_frobenius

open NumberField IsDedekindDomain

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem quotient_by_height_one_prime_is_finite (v : HeightOneSpectrum (𝓞 F)) : Finite (𝓞 F ⧸ v.asIdeal) := by
  refine (Ideal.absNorm_ne_zero_iff v.asIdeal).1 ?_
  rw [Ne, Ideal.absNorm_eq_zero_iff]
  exact v.ne_bot

theorem residue_field_card_at_least_two (v : HeightOneSpectrum (𝓞 F)) : 2 ≤ Nat.card (𝓞 F ⧸ v.asIdeal) := by
  haveI := quotient_by_height_one_prime_is_finite v
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  letI := Ideal.Quotient.field v.asIdeal
  exact Finite.one_lt_card

theorem abs_norm_eq_card_quotient (I : Ideal (𝓞 F)) : Ideal.absNorm I = Nat.card (𝓞 F ⧸ I) := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

section Galois

variable [IsGalois F E]

theorem residue_card_power_inertia_degree (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 E)) [Q.IsPrime]
    [Q.LiesOver v.asIdeal] :
    Nat.card (𝓞 E ⧸ Q) = Nat.card (𝓞 F ⧸ v.asIdeal) ^ v.asIdeal.inertiaDegIn (𝓞 E) := by
  have hnorm := Ideal.absNorm_pow_inertiaDeg (p := v.asIdeal) (q := Q)
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply] at hnorm
  rw [Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q Gal(E/F), hnorm]

theorem frobenius_power_divisibility (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 E)) [Q.IsPrime]
    [hQ : Q.LiesOver v.asIdeal] (j : ℕ) :
    (∀ y : 𝓞 E, y - y ^ (Nat.card (𝓞 F ⧸ v.asIdeal) ^ j) ∈ Q) ↔
      v.asIdeal.inertiaDegIn (𝓞 E) ∣ j := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  haveI : Q.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q (by rw [← hQ.over]; exact v.isMaximal)
  letI := Ideal.Quotient.field v.asIdeal
  letI := Ideal.Quotient.field Q
  haveI := quotient_by_height_one_prime_is_finite v
  have norm_inv_two_rat_le_one := residue_field_card_at_least_two v
  have hcard := residue_card_power_inertia_degree v Q
  haveI : Finite (𝓞 E ⧸ Q) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (by omega))
  letI : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  letI : Fintype (𝓞 E ⧸ Q) := Fintype.ofFinite _
  letI : Algebra (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) :=
    Ideal.Quotient.algebraQuotientOfLEComap (le_of_eq hQ.over)
  haveI : Module.Finite (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) := Module.Finite.of_finite
  haveI : Algebra.IsAlgebraic (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) := Algebra.IsAlgebraic.of_finite _ _
  have lie_basis_def : Fintype.card (𝓞 F ⧸ v.asIdeal) = Nat.card (𝓞 F ⧸ v.asIdeal) :=
    Nat.card_eq_fintype_card.symm
  have hrank : Module.finrank (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) = v.asIdeal.inertiaDegIn (𝓞 E) := by
    have h := Module.card_eq_pow_finrank (K := 𝓞 F ⧸ v.asIdeal) (V := 𝓞 E ⧸ Q)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard] at h
    exact (Nat.pow_right_injective norm_inv_two_rat_le_one h).symm
  have hiff : (∀ y : 𝓞 E, y - y ^ (Nat.card (𝓞 F ⧸ v.asIdeal) ^ j) ∈ Q) ↔
      FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) ^ j = 1 := by
    rw [DFunLike.ext_iff]
    simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, lie_basis_def,
      AlgEquiv.one_apply]
    constructor
    · intro h z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hy := h y
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero] at hy
      exact hy.symm
    · intro h y
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
      exact (h _).symm
  rw [hiff, ← orderOf_dvd_iff_pow_eq_one, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hrank]

theorem unramified_primes_over_count (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    {x ∈ prime_ideal_frobenius_condition_set (L := E) v j | x.2 = 1}.ncard =
      if v.asIdeal.inertiaDegIn (𝓞 E) ∣ j then (v.asIdeal.primesOver (𝓞 E)).ncard else 0 := by
  have h_set_eq_singleton : {x ∈ prime_ideal_frobenius_condition_set (L := E) v j | x.2 = 1} =
      if v.asIdeal.inertiaDegIn (𝓞 E) ∣ j then
        (fun Q => (Q, (1 : Gal(E/F)))) '' v.asIdeal.primesOver (𝓞 E) else ∅ := by
    ext ⟨Q, x⟩
    split_ifs with hf
    · constructor
      · rintro ⟨⟨hQ, h_q_exists_5, -⟩, hx⟩
        exact ⟨Q, ⟨hQ, ⟨h_q_exists_5.symm⟩⟩, by rw [show x = 1 from hx]⟩
      · rintro ⟨Q', ⟨hQ', h_intro_18⟩, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        refine ⟨⟨hQ', h_intro_18.over.symm, fun y => ?_⟩, rfl⟩
        rw [one_smul]
        exact (frobenius_power_divisibility v Q' j).2 hf y
    · refine iff_of_false ?_ (Set.notMem_empty _)
      rintro ⟨⟨hQ, h_q_exists_5, h⟩, hx⟩
      haveI := hQ
      haveI : Q.LiesOver v.asIdeal := ⟨h_q_exists_5.symm⟩
      refine hf ((frobenius_power_divisibility v Q j).1 fun y => ?_)
      have hy := h y
      rwa [show x = 1 from hx, one_smul] at hy
  rw [h_set_eq_singleton]
  split_ifs
  · exact Set.ncard_image_of_injective _ fun a b h => (Prod.mk.inj h).1
  · exact Set.ncard_empty _

theorem total_primes_over_count (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    (prime_ideal_frobenius_condition_set (L := E) v j).ncard =
      (v.asIdeal.primesOver (𝓞 E)).ncard * v.asIdeal.ramificationIdxIn (𝓞 E) := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨⟨Q, hQ, h_q_exists_5⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 E)))
  haveI := hQ
  haveI := h_q_exists_5
  have h1 := spectral_character_approximation.galois_l_function.galois_level_set_finiteness.residue_field_power_identity v j Q hQ h_q_exists_5.over.symm
  have h_ncard_finrank :=
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 E) Gal(E/F)
  rw [IsGalois.card_aut_eq_finrank] at h_ncard_finrank
  rw [residue_card_power_inertia_degree v Q, ← pow_mul, ← h_ncard_finrank] at h1
  have h2 := Nat.pow_right_injective (residue_field_card_at_least_two v) h1
  have hf : 0 < v.asIdeal.inertiaDegIn (𝓞 E) := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hd : Module.finrank F E ≠ 0 := Module.finrank_pos.ne'
    rw [← h_ncard_finrank, h0, mul_zero, mul_zero] at hd
    exact hd rfl
  exact Nat.eq_of_mul_eq_mul_left hf (by rw [← h2]; ring)

theorem height_one_primes_lifting_count (v : HeightOneSpectrum (𝓞 F)) :
    {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal}.ncard =
      (v.asIdeal.primesOver (𝓞 E)).ncard := by
  have h_zero_locus_prop : HeightOneSpectrum.asIdeal ''
      {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal} =
      v.asIdeal.primesOver (𝓞 E) := by
    ext Q
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.isPrime, ⟨hw.symm⟩⟩
    · rintro ⟨hQ, h_q_exists_5⟩
      have kernel_nonzero_2 : Q ≠ ⊥ := by
        intro h
        have boolean_component_weight := h_q_exists_5.over
        rw [h] at boolean_component_weight
        exact v.ne_bot (boolean_component_weight.trans
          (Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 E))))
      exact ⟨⟨Q, hQ, kernel_nonzero_2⟩, h_q_exists_5.over.symm, rfl⟩
  rw [← h_zero_locus_prop, Set.ncard_image_of_injective _ fun a b h => HeightOneSpectrum.ext h]

theorem zeta_sum_over_primes_formula (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (hj : 1 ≤ j) :
    ∑ᶠ (torsion_implies_linear_action : HeightOneSpectrum (𝓞 E) × ℕ)
        (_ : torsion_implies_linear_action.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ torsion_implies_linear_action.2 ∧
          Ideal.absNorm torsion_implies_linear_action.1.asIdeal ^ torsion_implies_linear_action.2 = Ideal.absNorm v.asIdeal ^ j),
        (1 : ℂ) / torsion_implies_linear_action.2 =
      if v.asIdeal.inertiaDegIn (𝓞 E) ∣ j then
        ((v.asIdeal.primesOver (𝓞 E)).ncard : ℂ) / ((j / v.asIdeal.inertiaDegIn (𝓞 E) : ℕ) : ℂ)
      else 0 := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  set f := v.asIdeal.inertiaDegIn (𝓞 E) with h_def_f
  set A := {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal}
    with set_a_def
  have hf : 0 < f := by
    obtain ⟨⟨Q, hQ, h_q_exists_5⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 E)))
    haveI := hQ
    haveI := h_q_exists_5
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have h := residue_card_power_inertia_degree v Q
    rw [← h_def_f, h0, pow_zero] at h
    haveI : Q.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q (by rw [← h_q_exists_5.over]; exact v.isMaximal)
    letI := Ideal.Quotient.field Q
    haveI : Finite (𝓞 E ⧸ Q) := Nat.finite_of_card_ne_zero (by rw [h]; exact one_ne_zero)
    exact absurd h (Finite.one_lt_card (α := 𝓞 E ⧸ Q)).ne'
  have h2 : 2 ≤ Ideal.absNorm v.asIdeal := by rw [abs_norm_eq_card_quotient]; exact residue_field_card_at_least_two v
  have h_nilpotent_3 : ∀ w ∈ A, ∀ k : ℕ,
      Ideal.absNorm w.asIdeal ^ k = Ideal.absNorm v.asIdeal ^ j ↔ f * k = j := by
    intro w hw k
    haveI : w.asIdeal.LiesOver v.asIdeal := ⟨hw.symm⟩
    have hw' : Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ f := by
      rw [abs_norm_eq_card_quotient, abs_norm_eq_card_quotient, residue_card_power_inertia_degree v w.asIdeal]
    rw [hw', ← pow_mul]
    exact (Nat.pow_right_injective h2).eq_iff
  have support_finite : A.Finite := spectral_character_approximation.galois_l_function.galois_level_set_finiteness.finite_fibers_under_comap (K := F) E v
  have hS : {torsion_implies_linear_action : HeightOneSpectrum (𝓞 E) × ℕ |
      torsion_implies_linear_action.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ torsion_implies_linear_action.2 ∧
        Ideal.absNorm torsion_implies_linear_action.1.asIdeal ^ torsion_implies_linear_action.2 = Ideal.absNorm v.asIdeal ^ j} =
      if f ∣ j then (fun w => (w, j / f)) '' A else ∅ := by
    ext ⟨w, k⟩
    split_ifs with h_filter_cond
    · constructor
      · rintro ⟨hw, -, hN⟩
        have hk := (h_nilpotent_3 w hw k).1 hN
        refine ⟨w, hw, ?_⟩
        rw [← hk, Nat.mul_div_cancel_left k hf]
      · rintro ⟨w', hw', he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨hw', Nat.div_pos (Nat.le_of_dvd (by omega) h_filter_cond) hf,
          (h_nilpotent_3 w' hw' _).2 (Nat.mul_div_cancel' h_filter_cond)⟩
    · refine iff_of_false ?_ (Set.notMem_empty _)
      rintro ⟨hw, -, hN⟩
      exact h_filter_cond ⟨k, ((h_nilpotent_3 w hw k).1 hN).symm⟩
  change ∑ᶠ torsion_implies_linear_action ∈ {torsion_implies_linear_action : HeightOneSpectrum (𝓞 E) × ℕ |
      torsion_implies_linear_action.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ torsion_implies_linear_action.2 ∧
        Ideal.absNorm torsion_implies_linear_action.1.asIdeal ^ torsion_implies_linear_action.2 = Ideal.absNorm v.asIdeal ^ j}, (1 : ℂ) / torsion_implies_linear_action.2 = _
  rw [hS]
  split_ifs with h_filter_cond
  · rw [finsum_mem_image fun a _ b _ h => (Prod.mk.inj h).1,
      finsum_mem_eq_finite_toFinset_sum _ support_finite]
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card A support_finite, set_a_def, height_one_primes_lifting_count,
      mul_one_div]
  · exact finsum_mem_empty

end Galois

open scoped Classical in
theorem galois_zeta_sum_identity [IsGalois F E] (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (hj : 1 ≤ j) :
    averaged_galois_character_sum (L := E) (fun x : Gal(E/F) => if x = 1 then (Module.finrank F E : ℂ) else 0) v j / j =
      ∑ᶠ (torsion_implies_linear_action : HeightOneSpectrum (𝓞 E) × ℕ)
        (_ : torsion_implies_linear_action.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ torsion_implies_linear_action.2 ∧
          Ideal.absNorm torsion_implies_linear_action.1.asIdeal ^ torsion_implies_linear_action.2 = Ideal.absNorm v.asIdeal ^ j),
        (1 : ℂ) / torsion_implies_linear_action.2 := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  have h_ncard_finrank := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 E) Gal(E/F)
  rw [IsGalois.card_aut_eq_finrank] at h_ncard_finrank
  have moller_character_formula : Module.finrank F E ≠ 0 := Module.finrank_pos.ne'
  have h_triple_component_2 := spectral_character_approximation.galois_l_function.galois_level_set_finiteness.galois_finite_level_set (L := E) v j
  have hnum : ∑ᶠ x ∈ prime_ideal_frobenius_condition_set (L := E) v j,
      (if x.2 = 1 then (Module.finrank F E : ℂ) else 0) =
      (({x ∈ prime_ideal_frobenius_condition_set (L := E) v j | x.2 = 1}.ncard : ℕ) : ℂ) * Module.finrank F E := by
    rw [finsum_mem_eq_finite_toFinset_sum _ h_triple_component_2, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  unfold averaged_galois_character_sum
  rw [hnum, unramified_primes_over_count, total_primes_over_count, zeta_sum_over_primes_formula v j hj, ← h_ncard_finrank]
  split_ifs with h_filter_cond
  · obtain ⟨t, rfl⟩ := h_filter_cond
    have hg0 : (v.asIdeal.primesOver (𝓞 E)).ncard ≠ 0 := fun h => moller_character_formula (by rw [← h_ncard_finrank, h, zero_mul])
    have he0 : v.asIdeal.ramificationIdxIn (𝓞 E) ≠ 0 := fun h =>
      moller_character_formula (by rw [← h_ncard_finrank, h, zero_mul, mul_zero])
    have rational_in_zmultiples_implies_zero : v.asIdeal.inertiaDegIn (𝓞 E) ≠ 0 := fun h =>
      moller_character_formula (by rw [← h_ncard_finrank, h, mul_zero, mul_zero])
    have height_of_finite_family_nonneg : t ≠ 0 := by
      rintro rfl
      simp at hj
    rw [Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero rational_in_zmultiples_implies_zero)]
    push_cast
    field_simp
  · simp

end spectral_character_approximation.l_function_analytic.height_one_prime_residue_frobenius
