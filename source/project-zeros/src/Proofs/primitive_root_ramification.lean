import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals

namespace invariant_function_structure

namespace artin_l_frobenius

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma prime_product_of_one_minus_roots {R : Type} [CommRing R] [IsDomain R] {Q : ℕ} (hQ : Q.Prime)
    {ζ : R} (hζ : IsPrimitiveRoot ζ Q) : (Q : R) = ∏ a ∈ primitiveRoots Q R, (1 - a) := by
  have : Fact Q.Prime := ⟨hQ⟩
  rw [← Polynomial.eval_one_cyclotomic_prime (R := R) (p := Q),
    Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ, Polynomial.eval_prod]
  simp

private lemma primitive_root_mod_ideal_unique {R : Type} [CommRing R] [IsDomain R] {Q : ℕ}
    (hQ : Q.Prime) {ζ η : R} (hζ : IsPrimitiveRoot ζ Q) (hη : η ^ Q = 1) {P : Ideal R}
    (hQP : (Q : R) ∉ P) (h : η - ζ ∈ P) : η = ζ := by
  by_contra hne'
  have h_integral_3 : ζ ^ Q = 1 := hζ.pow_eq_one
  have house_one_le_one_house_function_and_theta_polynomials : ζ ^ (Q - 1) * ζ = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hQ.one_lt.le, h_integral_3]
  set ν : R := ζ ^ (Q - 1) * η with delta_ratio_def
  have eval_in_val_set : ν ^ Q = 1 := by
    rw [delta_ratio_def, mul_pow, hη, mul_one, ← pow_mul, mul_comm (Q - 1) Q, pow_mul, h_integral_3, one_pow]
  have h_one_le_nu : ν ≠ 1 := by
    intro h1
    apply hne'
    calc η = (ζ ^ (Q - 1) * ζ) * η := by rw [house_one_le_one_house_function_and_theta_polynomials, one_mul]
      _ = ζ * ν := by rw [delta_ratio_def]; ring
      _ = ζ := by rw [h1, mul_one]
  have hν : IsPrimitiveRoot ν Q := by
    rw [IsPrimitiveRoot.iff_orderOf]
    rcases hQ.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one eval_in_val_set) with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) h_one_le_nu
    · exact h
  have h_lower_bound_32 : 1 - ν ∈ P := by
    have : (1 : R) - ν = -(ζ ^ (Q - 1)) * (η - ζ) := by
      rw [delta_ratio_def]
      linear_combination (-1 : R) * house_one_le_one_house_function_and_theta_polynomials
    rw [this]
    exact P.mul_mem_left _ h
  apply hQP
  rw [prime_product_of_one_minus_roots hQ hζ]
  exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ ((mem_primitiveRoots hQ.pos).2 hν)) h_lower_bound_32

private lemma one_minus_primitive_root_divides_prime {R : Type} [CommRing R] [IsDomain R] {Q : ℕ} (hQ : Q.Prime)
    {ζ : R} (hζ : IsPrimitiveRoot ζ Q) : (1 - ζ) ^ (Q - 1) ∣ (Q : R) := by
  have : NeZero Q := ⟨hQ.ne_zero⟩
  rw [prime_product_of_one_minus_roots hQ hζ]
  have hcard : (primitiveRoots Q R).card = Q - 1 := by
    rw [hζ.card_primitiveRoots, Nat.totient_prime hQ]
  rw [← hcard, ← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro a ha
  rw [mem_primitiveRoots hQ.pos] at ha
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one ha.pow_eq_one
  simpa [one_pow] using sub_dvd_pow_sub_pow (1 : R) ζ i

private lemma ramification_index_lower_bound {M : Type} [Field M] [NumberField M] {Q : ℕ}
    (hQ : Q.Prime) {ζ : 𝓞 M} (hζ : IsPrimitiveRoot ζ Q) (P : Ideal (𝓞 M)) [p_eq_maximal_ideal : P.IsMaximal]
    [P.LiesOver (Ideal.span {(Q : ℤ)})] : Q - 1 ≤ P.ramificationIdx ℤ := by
  have : NeZero Q := ⟨hQ.ne_zero⟩
  have : P.IsPrime := p_eq_maximal_ideal.isPrime
  have hQP : (Q : 𝓞 M) ∈ P := by
    have h := Ideal.over_def P (Ideal.span {(Q : ℤ)})
    have : (Q : ℤ) ∈ P.under ℤ := h ▸ Ideal.mem_span_singleton_self _
    simpa using this
  have h1 : 1 - ζ ∈ P := by
    rw [prime_product_of_one_minus_roots hQ hζ] at hQP
    obtain ⟨a, ha, h_in_annihilator⟩ := Ideal.IsPrime.prod_mem_iff.mp hQP
    rw [mem_primitiveRoots hQ.pos] at ha
    obtain ⟨j, -, hj⟩ := ha.eq_pow_of_pow_eq_one hζ.pow_eq_one
    rw [← hj]
    exact Ideal.mem_of_dvd _ (by simpa [one_pow] using sub_dvd_pow_sub_pow (1 : 𝓞 M) a j) h_in_annihilator
  have is_unit_preserved_under_ring_map : (Ideal.span {(Q : ℤ)}).map (algebraMap ℤ (𝓞 M)) = Ideal.span {(Q : 𝓞 M)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have kernel_nonzero_2 : (Ideal.span {(Q : ℤ)}).map (algebraMap ℤ (𝓞 M)) ≠ ⊥ := by
    rw [is_unit_preserved_under_ring_map, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hQ.ne_zero
  have hle : (Ideal.span {(Q : ℤ)}).map (algebraMap ℤ (𝓞 M)) ≤ P ^ (Q - 1) := by
    rw [is_unit_preserved_under_ring_map, Ideal.span_le, Set.singleton_subset_iff]
    have hs : Ideal.span {1 - ζ} ≤ P := by rwa [Ideal.span_le, Set.singleton_subset_iff]
    refine Ideal.pow_right_mono hs (Q - 1) ?_
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact one_minus_primitive_root_divides_prime hQ hζ
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(Q : ℤ)}) P kernel_nonzero_2]
  exact (FiniteMultiplicity.of_not_isUnit (by rw [Ideal.isUnit_iff]; exact p_eq_maximal_ideal.ne_top) kernel_nonzero_2
    ).le_multiplicity_of_pow_dvd (Ideal.dvd_iff_le.mpr hle)

private lemma galois_extends_primitive_root_action {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field M] [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] {Q₁ Q₂ : ℕ} {ζ₁ ζ₂ : 𝓞 M} (hζ₁ : IsPrimitiveRoot ζ₁ Q₁)
    (hζ₂ : IsPrimitiveRoot ζ₂ Q₂)
    (h_faithful_smul : ∀ g : Gal(M/K), (∀ x : L, g (algebraMap L M x) = algebraMap L M x) → g • ζ₁ = ζ₁ →
      g • ζ₂ = ζ₂ → g = 1) (hQ₁ : Q₁.Prime) (hQ₂ : Q₂.Prime) (kernel_nonzero_2 : Q₁ ≠ Q₂)
    (hd₁ : ¬ (Q₁ : ℤ) ∣ NumberField.discr L) (η : 𝓞 M) (hη : IsPrimitiveRoot η Q₁) :
    ∃ g : Gal(M/K), (∀ x : L, g (algebraMap L M x) = algebraMap L M x) ∧ g • ζ₂ = ζ₂ ∧
      g • ζ₁ = η := by
  classical
  have prime_int_p : Prime (Q₁ : ℤ) := Nat.prime_iff_prime_int.mp hQ₁
  have : (Ideal.span {(Q₁ : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible prime_int_p.irreducible
  obtain ⟨P, prime_annihilator_max, h_lies_over_6⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) (Ideal.span {(Q₁ : ℤ)})
  have h_q_in_p : (Q₁ : 𝓞 M) ∈ P := by
    have h := Ideal.over_def P (Ideal.span {(Q₁ : ℤ)})
    have : (Q₁ : ℤ) ∈ P.under ℤ := h ▸ Ideal.mem_span_singleton_self _
    simpa using this
  have h_q2_not_in_p : (Q₂ : 𝓞 M) ∉ P := by
    intro h2
    have hcop : IsCoprime (Q₁ : ℤ) (Q₂ : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hQ₁ hQ₂).mpr kernel_nonzero_2)
    obtain ⟨u, v, huv⟩ := hcop
    apply prime_annihilator_max.ne_top
    rw [Ideal.eq_top_iff_one]
    have h1 : (u : 𝓞 M) * (Q₁ : 𝓞 M) + (v : 𝓞 M) * (Q₂ : 𝓞 M) = 1 := by
      have := congrArg (Int.cast : ℤ → 𝓞 M) huv
      push_cast at this
      exact this
    rw [← h1]
    exact P.add_mem (P.mul_mem_left _ h_q_in_p) (P.mul_mem_left _ h2)
  set p : Ideal (𝓞 K) := P.under (𝓞 K) with hp
  set bounded_complexity_polynomial_closure : Ideal (𝓞 L) := P.under (𝓞 L) with hPL
  have : p.IsMaximal := Ideal.IsMaximal.under (𝓞 K) P
  have : bounded_complexity_polynomial_closure.IsMaximal := Ideal.IsMaximal.under (𝓞 L) P
  have : P.LiesOver p := ⟨rfl⟩
  have : P.LiesOver bounded_complexity_polynomial_closure := ⟨rfl⟩
  have : bounded_complexity_polynomial_closure.LiesOver p := ⟨by rw [hp, hPL, Ideal.under_under]⟩
  have : bounded_complexity_polynomial_closure.LiesOver (Ideal.span {(Q₁ : ℤ)}) :=
    ⟨by rw [hPL, Ideal.under_under]; exact Ideal.over_def P _⟩
  have : p.LiesOver (Ideal.span {(Q₁ : ℤ)}) :=
    ⟨by rw [hp, Ideal.under_under]; exact Ideal.over_def P _⟩
  have hunr : Algebra.IsUnramifiedAt ℤ bounded_complexity_polynomial_closure :=
    (NumberField.not_dvd_discr_iff_forall_liesOver L (𝓞 L) prime_int_p).mp hd₁ bounded_complexity_polynomial_closure inferInstance
      inferInstance
  have h_ramification_one : bounded_complexity_polynomial_closure.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one bounded_complexity_polynomial_closure ℤ
  have h_ramification_idx := Ideal.ramificationIdx_tower (R := ℤ) p bounded_complexity_polynomial_closure
  have ramification_index_tower := Ideal.ramificationIdx_tower (R := ℤ) p P
  rw [h_ramification_one] at h_ramification_idx
  have hp1 : p.ramificationIdx ℤ = 1 := Nat.eq_one_of_mul_eq_one_right h_ramification_idx.symm
  have ram_idx_eq_one : bounded_complexity_polynomial_closure.ramificationIdx (𝓞 K) = 1 := Nat.eq_one_of_mul_eq_one_left h_ramification_idx.symm
  have h_orth_nilp : Q₁ - 1 ≤ P.ramificationIdx (𝓞 K) := by
    have := ramification_index_lower_bound hQ₁ hζ₁ P
    rwa [ramification_index_tower, hp1, one_mul] at this
  have h_mem_filter_4 : bounded_complexity_polynomial_closure.inertia Gal(L/K) = ⊥ := by
    have h := Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/K)) p bounded_complexity_polynomial_closure
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx p bounded_complexity_polynomial_closure Gal(L/K), ram_idx_eq_one] at h
    exact Subgroup.eq_bot_of_card_eq _ h
  have hIM : Q₁ - 1 ≤ Nat.card (P.inertia Gal(M/K)) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(M/K)) p P,
      Ideal.ramificationIdxIn_eq_ramificationIdx p P Gal(M/K)]
    exact h_orth_nilp
  have h_inertia_trivial : ∀ g ∈ P.inertia Gal(M/K), ∀ x : L, g (algebraMap L M x) = algebraMap L M x := by
    intro g hg x
    have hres : g.restrictNormal L ∈ bounded_complexity_polynomial_closure.inertia Gal(L/K) := by
      rw [Ideal.mem_inertia]
      intro y
      have hy : algebraMap (𝓞 L) (𝓞 M) (g.restrictNormal L • y) =
          g • algebraMap (𝓞 L) (𝓞 M) y := by
        apply Subtype.ext
        exact AlgEquiv.restrictNormal_commutes g L (y : L)
      change algebraMap (𝓞 L) (𝓞 M) _ ∈ P
      rw [map_sub, hy]
      exact (Ideal.mem_inertia.mp hg) _
    rw [h_mem_filter_4, Subgroup.mem_bot] at hres
    rw [← AlgEquiv.restrictNormal_commutes, hres]
    rfl
  have h_exp_inequality_2 : ∀ g ∈ P.inertia Gal(M/K), g • ζ₂ = ζ₂ := fun g hg =>
    primitive_root_mod_ideal_unique hQ₂ hζ₂ (by rw [← smul_pow', hζ₂.pow_eq_one, smul_one]) h_q2_not_in_p
      ((Ideal.mem_inertia.mp hg) ζ₂)
  set I : Set Gal(M/K) := (P.inertia Gal(M/K) : Set Gal(M/K)) with hI
  have hinj : Set.InjOn (fun g : Gal(M/K) => g • ζ₁) I := by
    intro g hg h hh hgh
    have hk : h⁻¹ * g ∈ P.inertia Gal(M/K) := mul_mem (inv_mem hh) hg
    have h1 : (h⁻¹ * g) • ζ₁ = ζ₁ := by
      simp only at hgh
      rw [mul_smul, hgh, inv_smul_smul]
    exact (inv_mul_eq_one.mp (h_faithful_smul (h⁻¹ * g) (h_inertia_trivial _ hk) h1 (h_exp_inequality_2 _ hk))).symm
  have hsub : (fun g : Gal(M/K) => g • ζ₁) '' I ⊆ (primitiveRoots Q₁ (𝓞 M) : Set (𝓞 M)) := by
    rintro _ ⟨g, -, rfl⟩
    rw [Finset.mem_coe, mem_primitiveRoots hQ₁.pos]
    exact hζ₁.map_of_injective (f := MulSemiringAction.toRingHom _ _ g) (MulAction.injective g)
  have hcard : (primitiveRoots Q₁ (𝓞 M) : Set (𝓞 M)).ncard ≤
      ((fun g : Gal(M/K) => g • ζ₁) '' I).ncard := by
    rw [Set.ncard_coe_finset, hζ₁.card_primitiveRoots, Nat.totient_prime hQ₁,
      hinj.ncard_image, ← Nat.card_coe_set_eq]
    exact hIM
  have heq := Set.eq_of_subset_of_ncard_le hsub hcard (Finset.finite_toSet _)
  have eta_exists : η ∈ (primitiveRoots Q₁ (𝓞 M) : Set (𝓞 M)) := by
    rw [Finset.mem_coe, mem_primitiveRoots hQ₁.pos]
    exact hη
  rw [← heq] at eta_exists
  obtain ⟨g, hg, h_remainder_9⟩ := eta_exists
  exact ⟨g, h_inertia_trivial g hg, h_exp_inequality_2 g hg, h_remainder_9⟩

theorem galois_simultaneous_power_extension {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field M] [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] {Q₁ Q₂ : ℕ} {ζ₁ ζ₂ : 𝓞 M} (hζ₁ : IsPrimitiveRoot ζ₁ Q₁)
    (hζ₂ : IsPrimitiveRoot ζ₂ Q₂)
    (h_faithful_smul : ∀ g : Gal(M/K), (∀ x : L, g (algebraMap L M x) = algebraMap L M x) → g • ζ₁ = ζ₁ →
      g • ζ₂ = ζ₂ → g = 1) (hQ₁ : Q₁.Prime) (hQ₂ : Q₂.Prime) (kernel_nonzero_2 : Q₁ ≠ Q₂)
    (hd₁ : ¬ (Q₁ : ℤ) ∣ NumberField.discr L) (hd₂ : ¬ (Q₂ : ℤ) ∣ NumberField.discr L)
    (h : Gal(L/K)) (a₁ a₂ : ℕ) (ha₁ : ¬ Q₁ ∣ a₁) (ha₂ : ¬ Q₂ ∣ a₂) :
    ∃ g : Gal(M/K), g.restrictNormal L = h ∧ g • ζ₁ = ζ₁ ^ a₁ ∧ g • ζ₂ = ζ₂ ^ a₂ := by
  classical
  have h_galaxy_fixed : ∀ g : Gal(M/K), (∀ x : L, g (algebraMap L M x) = algebraMap L M x) →
      g • ζ₂ = ζ₂ → g • ζ₁ = ζ₁ → g = 1 := fun g hL h2 h1 => h_faithful_smul g hL h1 h2
  obtain ⟨g₀, hg₀⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M h
  have hc₁ : a₁.Coprime Q₁ := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hQ₁).mpr ha₁)
  have hc₂ : a₂.Coprime Q₂ := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hQ₂).mpr ha₂)
  have hη₁ : IsPrimitiveRoot (g₀⁻¹ • ζ₁ ^ a₁) Q₁ :=
    (hζ₁.pow_of_coprime a₁ hc₁).map_of_injective (f := MulSemiringAction.toRingHom _ _ g₀⁻¹)
      (MulAction.injective _)
  have hη₂ : IsPrimitiveRoot (g₀⁻¹ • ζ₂ ^ a₂) Q₂ :=
    (hζ₂.pow_of_coprime a₂ hc₂).map_of_injective (f := MulSemiringAction.toRingHom _ _ g₀⁻¹)
      (MulAction.injective _)
  obtain ⟨g₁, h_g_property, h_g_exists_3, g1_property⟩ :=
    galois_extends_primitive_root_action hζ₁ hζ₂ h_faithful_smul hQ₁ hQ₂ kernel_nonzero_2 hd₁ _ hη₁
  obtain ⟨g₂, h_g2_exists, h_g2_property, g2_prop⟩ :=
    galois_extends_primitive_root_action hζ₂ hζ₁ h_galaxy_fixed hQ₂ hQ₁ kernel_nonzero_2.symm hd₂ _ hη₂
  have hfix : g₁ • (g₀⁻¹ • ζ₂ ^ a₂) = g₀⁻¹ • ζ₂ ^ a₂ := by
    have : NeZero Q₂ := ⟨hQ₂.ne_zero⟩
    obtain ⟨i, -, hi⟩ := hζ₂.eq_pow_of_pow_eq_one hη₂.pow_eq_one
    rw [← hi, smul_pow', h_g_exists_3]
  have hres : ∀ g : Gal(M/K), (∀ x : L, g (algebraMap L M x) = algebraMap L M x) →
      AlgEquiv.restrictNormalHom L g = 1 := by
    intro g hg
    ext x
    apply (algebraMap L M).injective
    change algebraMap L M ((g.restrictNormal L) x) = algebraMap L M x
    rw [AlgEquiv.restrictNormal_commutes]
    exact hg x
  refine ⟨g₀ * g₁ * g₂, ?_, ?_, ?_⟩
  · change AlgEquiv.restrictNormalHom L (g₀ * g₁ * g₂) = h
    rw [map_mul, map_mul, hres g₁ h_g_property, hres g₂ h_g2_exists, mul_one, mul_one]
    exact hg₀
  · rw [mul_smul, mul_smul, h_g2_property, g1_property, smul_inv_smul]
  · rw [mul_smul, mul_smul, g2_prop, hfix, smul_inv_smul]

end

end artin_l_frobenius

end invariant_function_structure
