module

public import Proofs.sieve_weighted_bounds

@[expose] public section

noncomputable section

open scoped NumberField BigOperators

namespace spectral_character_approximation.frobenius_automorphism_2

open additive_combinatorics_sieve additive_combinatorics_sieve.Field

section Count

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (P : ℕ) [hP : Fact P.Prime]

omit [IsGalois ℚ L] in
theorem frobenius_coset_card_eq_inertia_deg (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] [𝔓.LiesOver (Ideal.span {(P : ℤ)})] :
    Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = 𝔓} = 𝔓.inertiaDeg ℤ := by
  have p_mem_prime : ((P : ℤ) : 𝓞 L) ∈ 𝔓 := by
    have h : (P : ℤ) ∈ 𝔓.under ℤ := by
      rw [← Ideal.over_def 𝔓 (Ideal.span {(P : ℤ)})]; exact Ideal.mem_span_singleton_self _
    simpa [Ideal.under, Ideal.mem_comap] using h
  have kernel_nonzero_2 : 𝔓 ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mem_bot] at p_mem_prime
    exact hP.out.ne_zero (by exact_mod_cast p_mem_prime)
  have : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal inferInstance kernel_nonzero_2
  obtain ⟨ι₀, rfl⟩ := prime_ideal_ker_ring_hom P 𝔓 (by exact_mod_cast p_mem_prime)
  change Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) | RingHom.ker ι = RingHom.ker ι₀} = _
  rw [same_kernel_characterized_by_frobenius, Nat.card_range_of_injective (frobenius_orbits_injective P ι₀),
    Nat.card_fin]

theorem kernel_preimage_card_formula (well_typed_assignment : Ideal (𝓞 L) → Prop) :
    Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // well_typed_assignment (RingHom.ker ι)} =
      Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ well_typed_assignment 𝔓} *
        (Ideal.span {(P : ℤ)}).inertiaDegIn (𝓞 L) := by
  classical
  let e : {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // well_typed_assignment (RingHom.ker ι)} ≃
      Σ 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ well_typed_assignment 𝔓},
        {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = 𝔓.1} :=
    { toFun := fun ι => ⟨⟨RingHom.ker ι.1, ⟨(kernel_is_maximal_lies_over_p P ι.1).1.isPrime,
          (kernel_is_maximal_lies_over_p P ι.1).2⟩, ι.2⟩, ι.1, rfl⟩
      invFun := fun x => ⟨x.2.1, by rw [x.2.2]; exact x.1.2.2⟩
      left_inv := fun ι => rfl
      right_inv := fun x => by
        obtain ⟨⟨𝔓, h_witness_3_3, h_t_2⟩, ⟨ι, hι⟩⟩ := x
        cases hι
        rfl }
  have : Finite ((Ideal.span {(P : ℤ)}).primesOver (𝓞 L)) := inferInstance
  have : Finite {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ well_typed_assignment 𝔓} :=
    Finite.of_injective (fun 𝔓 => (⟨𝔓.1, 𝔓.2.1⟩ : (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)))
      (fun a b h => Subtype.ext
        (congrArg (fun x : (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) => x.1) h))
  have : Fintype {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ well_typed_assignment 𝔓} :=
    Fintype.ofFinite _
  have hfin : ∀ 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ well_typed_assignment 𝔓},
      Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = 𝔓.1} =
        (Ideal.span {(P : ℤ)}).inertiaDegIn (𝓞 L) := by
    intro 𝔓
    have : 𝔓.1.IsPrime := 𝔓.2.1.1
    have : 𝔓.1.LiesOver (Ideal.span {(P : ℤ)}) := 𝔓.2.1.2
    rw [frobenius_coset_card_eq_inertia_deg L P 𝔓.1,
      Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(P : ℤ)}) 𝔓.1 Gal(L/ℚ)]
  have : ∀ 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ well_typed_assignment 𝔓},
      Finite {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = 𝔓.1} := by
    intro 𝔓
    have : 𝔓.1.IsPrime := 𝔓.2.1.1
    have : 𝔓.1.LiesOver (Ideal.span {(P : ℤ)}) := 𝔓.2.1.2
    refine Nat.finite_of_card_ne_zero ?_
    rw [frobenius_coset_card_eq_inertia_deg L P 𝔓.1]
    exact (Ideal.inertiaDeg_pos 𝔓.1 ℤ).ne'
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl (fun 𝔓 _ => hfin 𝔓), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

variable {L P}

def arith_frob_at_prime (hd : ¬ (P : ℤ) ∣ NumberField.discr L) (ι : 𝓞 L →+* AlgebraicClosure (ZMod P)) : L ≃ₐ[ℚ] L :=
  (exists_unique_artin_frobenius P hd ι).exists.choose

theorem arith_frob_frobenius_property (hd : ¬ (P : ℤ) ∣ NumberField.discr L) (ι : 𝓞 L →+* AlgebraicClosure (ZMod P)) :
    ∀ x : 𝓞 L, ι (arith_frob_at_prime hd ι • x) = ι x ^ P :=
  (exists_unique_artin_frobenius P hd ι).exists.choose_spec

theorem arith_frob_uniqueness_frobenius_automorphism (hd : ¬ (P : ℤ) ∣ NumberField.discr L) (ι : 𝓞 L →+* AlgebraicClosure (ZMod P))
    (σ : L ≃ₐ[ℚ] L) (h : ∀ x : 𝓞 L, ι (σ • x) = ι x ^ P) : σ = arith_frob_at_prime hd ι :=
  (exists_unique_artin_frobenius P hd ι).unique h (arith_frob_frobenius_property hd ι)

theorem arith_frob_iff_is_arith_frob (hd : ¬ (P : ℤ) ∣ NumberField.discr L) (ι : 𝓞 L →+* AlgebraicClosure (ZMod P))
    (c : L ≃ₐ[ℚ] L) : arith_frob_at_prime hd ι = c ↔ IsArithFrobAt ℤ c (RingHom.ker ι) := by
  constructor
  · rintro rfl
    exact (arith_frob_iff_frobenius_action P ι _).1 (arith_frob_frobenius_property hd ι)
  · intro h
    exact (arith_frob_uniqueness_frobenius_automorphism hd ι c ((arith_frob_iff_frobenius_action P ι c).2 h)).symm

theorem sum_over_frobenius_conjugacy (hd : ¬ (P : ℤ) ∣ NumberField.discr L) [Fintype (𝓞 L →+* AlgebraicClosure (ZMod P))]
    (F : (L ≃ₐ[ℚ] L) → ℝ) :
    ∑ ι : 𝓞 L →+* AlgebraicClosure (ZMod P), F (arith_frob_at_prime hd ι) =
      (Module.finrank ℚ L : ℝ) * ∑ c, arith_frob_density L c P * F c := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (arith_frob_at_prime hd) (fun ι => F (arith_frob_at_prime hd ι)), Finset.mul_sum]
  have h_sum_bound_15 : Module.finrank ℚ L =
      Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)} *
        (Ideal.span {(P : ℤ)}).inertiaDegIn (𝓞 L) := by
    rw [← card_all_embeddings_equals_degree (L := L) P hd,
      ← Nat.card_congr (Equiv.subtypeUnivEquiv (p := fun _ : 𝓞 L →+* AlgebraicClosure (ZMod P) => True)
        (fun _ => trivial)), kernel_preimage_card_formula L P (fun _ => True)]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => by simp))
  have moller_character_formula : (Module.finrank ℚ L : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  refine Finset.sum_congr rfl fun c _ => ?_
  have hsum : ∑ ι ∈ Finset.univ with arith_frob_at_prime hd ι = c, F (arith_frob_at_prime hd ι) =
      ((Finset.univ.filter fun ι => arith_frob_at_prime hd ι = c).card : ℝ) * F c := by
    rw [Finset.sum_congr rfl (fun ι hι => by rw [(Finset.mem_filter.1 hι).2]), Finset.sum_const,
      nsmul_eq_mul]
  rw [hsum]
  have hcard : (Finset.univ.filter fun ι => arith_frob_at_prime hd ι = c).card =
      Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ c 𝔓} * (Ideal.span {(P : ℤ)}).inertiaDegIn (𝓞 L) := by
    rw [← kernel_preimage_card_formula L P (fun 𝔓 => IsArithFrobAt ℤ c 𝔓), ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun ι => arith_frob_iff_is_arith_frob hd ι c))
  rw [hcard, arith_frob_density, ite_eq_left_of_eq_true _ _ (eq_true ⟨hP.out, hd⟩)]
  have hg : (Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)} : ℝ) ≠ 0 := by
    intro h0
    apply moller_character_formula
    rw [h_sum_bound_15, Nat.cast_mul, h0, zero_mul]
  rw [h_sum_bound_15]
  push_cast
  field_simp

end Count

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def frobenius_automorphism (q : place_type_measure_minkowski_constructions L) : L ≃ₐ[ℚ] L :=
  haveI : Fact (q.1.P : ℕ).Prime := ⟨q.1.P.2⟩
  arith_frob_at_prime q.2 q.1.ι

theorem frobenius_uniqueness (q : place_type_measure_minkowski_constructions L) (σ : L ≃ₐ[ℚ] L) (h : ∀ x : 𝓞 L, q.1.ι (σ • x) = q.1.ι x ^ (q.1.P : ℕ)) :
    σ = frobenius_automorphism q :=
  haveI : Fact (q.1.P : ℕ).Prime := ⟨q.1.P.2⟩
  arith_frob_uniqueness_frobenius_automorphism q.2 q.1.ι σ h

end spectral_character_approximation.frobenius_automorphism_2
