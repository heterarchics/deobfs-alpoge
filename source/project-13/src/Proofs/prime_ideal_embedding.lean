import Proofs.lattice_galois_extension
import Proofs.charpoly_minpoly_p_adic

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private theorem prime_over_p_is_prime_lies_over_contains_p (P : Nat.Primes) {q : Ideal (𝓞 𝔽)}
    (hq : q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽)) :
    q.IsPrime ∧ q.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) ∧ ((P : ℕ) : 𝓞 𝔽) ∈ q := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hp0 : Ideal.span {((P : ℕ) : ℤ)} ≠ ⊥ := by simp [P.2.ne_zero]
  obtain ⟨hpr, hlo⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 𝔽)).mp hq
  refine ⟨hpr, hlo, ?_⟩
  have h : ((P : ℕ) : ℤ) ∈ q.under ℤ := by
    rw [← Ideal.over_def q (Ideal.span {((P : ℕ) : ℤ)})]
    exact Ideal.mem_span_singleton_self _
  simpa using h

private theorem unramified_prime_not_in_sq_ideal (P : Nat.Primes) {q : Ideal (𝓞 𝔽)}
    (hq : q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽))
    (he : q.ramificationIdx ℤ = 1) : ((P : ℕ) : 𝓞 𝔽) ∉ q ^ 2 := by
  obtain ⟨hpr, hlo, hP⟩ := prime_over_p_is_prime_lies_over_contains_p P hq
  have hS : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 𝔽)) =
      Ideal.span {((P : ℕ) : 𝓞 𝔽)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have hS0 : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 𝔽)) ≠ ⊥ := by
    rw [hS]
    simp [P.2.ne_zero]
  have zero_character_bounded_denominator : q ≠ ⊥ := by
    rintro rfl
    simp [P.2.ne_zero] at hP
  intro hsq
  have hdvd : q ^ 2 ∣ (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 𝔽)) := by
    rw [hS, Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
    exact hsq
  have h2 := le_emultiplicity_of_pow_dvd hdvd
  rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors
      (Ideal.prime_of_isPrime zero_character_bounded_denominator hpr).irreducible hS0,
    normalize_eq, ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count _ q hS0,
        he] at h2
  norm_num at h2

private theorem unramified_prime_ring_hom_existence (lift : prime_lift_factorization_through_square) (P : Nat.Primes) {q : Ideal (𝓞 𝔽)}
    (hq : q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽))
    (he : q.ramificationIdx ℤ = 1) :
    ∃ s : Finset (𝓞 𝔽 →+* witt_vector_over_Zp P), s.card = q.inertiaDeg ℤ ∧ ∀ τ ∈ s,
        RingHom.ker (Pair.project_x ⟨P, τ⟩) = q := by
  classical
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hsq := unramified_prime_not_in_sq_ideal P hq he
  obtain ⟨hpr, hlo, hP⟩ := prime_over_p_is_prime_lies_over_contains_p P hq
  have zero_character_bounded_denominator : q ≠ ⊥ := by
    rintro rfl
    simp [P.2.ne_zero] at hP
  have : q.IsMaximal := hpr.isMaximal zero_character_bounded_denominator
  let : Field (𝓞 𝔽 ⧸ q) := Ideal.Quotient.field q
  have : CharP (𝓞 𝔽 ⧸ q) P := by
    refine (CharP.charP_iff_prime_eq_zero P.2).mpr ?_
    simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hP
  let : Algebra (ZMod P) (𝓞 𝔽 ⧸ q) := ZMod.algebra _ _
  have : Module.Finite (ZMod P) (𝓞 𝔽 ⧸ q) := Module.Finite.of_finite
  have hf : Module.finrank (ZMod P) (𝓞 𝔽 ⧸ q) = q.inertiaDeg ℤ := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod P) (V := 𝓞 𝔽 ⧸ q)
    have h2 := Ideal.pow_inertiaDeg (P : ℕ) q
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, h1, Nat.card_zmod] at h2
    exact Nat.pow_right_injective P.2.two_le h2.symm
  let ψ : (𝓞 𝔽 ⧸ q →ₐ[ZMod P] algebraic_closure_zmod P) → (𝓞 𝔽 →+* algebraic_closure_zmod P) := fun φ =>
    (φ : 𝓞 𝔽 ⧸ q →+* algebraic_closure_zmod P).comp (Ideal.Quotient.mk q)
  have existence_of_differentiable_determinant_function : ∀ φ, RingHom.ker (ψ φ) = q := by
    intro φ
    rw [← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot (φ : 𝓞 𝔽 ⧸ q →+* algebraic_closure_zmod P)).mp
        (RingHom.injective _),
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have hψ : Function.Injective ψ := by
    intro φ₁ φ₂ h
    refine AlgHom.coe_ringHom_injective (RingHom.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun h y
  have hlift : ∀ φ, ∃ τ : 𝓞 𝔽 →+* witt_vector_over_Zp P, Pair.project_x ⟨P, τ⟩ = ψ φ := fun φ =>
    lift 𝔽 P (ψ φ) (by rw [existence_of_differentiable_determinant_function]; exact hsq)
  choose t ht using hlift
  have h_injective_4 : Function.Injective t := fun φ₁ φ₂ h => hψ (by rw [← ht, ← ht, h])
  refine ⟨Finset.univ.image t, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ h_injective_4, Finset.card_univ, AlgHom.card, hf]
  · intro τ hτ
    obtain ⟨φ, -, rfl⟩ := Finset.mem_image.mp hτ
    rw [ht, existence_of_differentiable_determinant_function]

theorem card_bound_by_inertia_deg_sum (lift : prime_lift_factorization_through_square) (P : Nat.Primes) :
    ∃ s : Finset (𝓞 𝔽 →+* witt_vector_over_Zp P),
      ∑ q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽),
        (if q.ramificationIdx ℤ = 1 then q.inertiaDeg ℤ else 0) ≤ s.card := by
  classical
  let S := (IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽)).filter
    (fun q => q.ramificationIdx ℤ = 1)
  have key : ∀ q ∈ S, ∃ s : Finset (𝓞 𝔽 →+* witt_vector_over_Zp P),
      s.card = q.inertiaDeg ℤ ∧ ∀ τ ∈ s, RingHom.ker (Pair.project_x ⟨P, τ⟩) = q := fun q hq =>
    unramified_prime_ring_hom_existence lift P (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
  choose F hF using key
  refine ⟨S.attach.biUnion fun q => F q.1 q.2, ?_⟩
  rw [Finset.card_biUnion, ← Finset.sum_filter, ← Finset.sum_attach S]
  · exact le_of_eq (Finset.sum_congr rfl fun q _ => (hF q.1 q.2).1.symm)
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun τ h1 h2 => hab (Subtype.ext ?_)
    rw [← (hF a.1 a.2).2 τ h1, (hF b.1 b.2).2 τ h2]

end bounded_height_framework.algebraic_number_theory_minkowski

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

theorem number_field_embedding_finite_set_bound (lift : prime_lift_factorization_through_square) (P : Nat.Primes) :
    ∃ s : Finset (𝓞 𝔽 →+* witt_vector_over_Zp P), finrank ℚ 𝔽 ≤ s.card + 2 * padicValInt P (discr 𝔽) := by
  classical
  obtain ⟨s, hs⟩ := card_bound_by_inertia_deg_sum (𝔽 := 𝔽) lift P
  refine ⟨s, ?_⟩
  have hr := ramification_inertia_sum_bound (𝔽 := 𝔽) P
  set p : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with hp
  have hprime : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp P.2
  have hp0 : p ≠ ⊥ := by
    rw [hp, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast P.2.ne_zero
  have : p.IsPrime := (Ideal.span_singleton_prime hprime.ne_zero).2 hprime
  have : p.IsMaximal := this.isMaximal hp0
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 𝔽)
  rw [RingOfIntegers.rank] at hsum
  rw [← hsum]
  have hsub : ∑ q : p.primesOver (𝓞 𝔽), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ =
      ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.ramificationIdx ℤ * q.inertiaDeg ℤ := by
    rw [Finset.sum_subtype (IsDedekindDomain.primesOverFinset p (𝓞 𝔽))
      (fun q => IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 𝔽))]
  rw [hsub]
  calc ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.ramificationIdx ℤ * q.inertiaDeg ℤ
      ≤ ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽),
          ((if q.ramificationIdx ℤ = 1 then q.inertiaDeg ℤ else 0) +
            (if q.ramificationIdx ℤ = 1 then 0 else q.ramificationIdx ℤ * q.inertiaDeg ℤ)) := by
        refine Finset.sum_le_sum fun q _ => ?_
        split_ifs with h
        · simp [h]
        · simp
    _ = _ := Finset.sum_add_distrib
    _ ≤ s.card + 2 * padicValInt P (discr 𝔽) := Nat.add_le_add hs hr

end bounded_height_framework.algebraic_number_theory_minkowski

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module Polynomial

theorem prime_lift_factorization_implies_embedding : main_implication_with_prime_lift := fun prime lift _ _ _ =>
  ⟨fun P s => embedding_count_bound_algebraic_number_theory_minkowski P s, fun P => number_field_embedding_finite_set_bound lift P,
    fun P a s ha hs => nonunit_embedding_count_bound prime P a s ha hs⟩

end bounded_height_framework.algebraic_number_theory_minkowski

end
