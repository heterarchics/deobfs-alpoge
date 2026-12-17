module
public import Proofs.algebraic_element_transfer_2

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer.height_one_spectrum_transfer_2
open NumberField IsDedekindDomain Module

theorem height_one_spectrum_contains_prime {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) :
    ∃ l : ℕ, l.Prime ∧ (l : 𝓞 L) ∈ w.asIdeal := by
  have key : ∀ n : ℕ, (n : 𝓞 L) ∈ w.asIdeal → n ≠ 0 → ∃ l : ℕ, l.Prime ∧ (l : 𝓞 L) ∈ w.asIdeal := by
    intro n
    refine Nat.recOnMul (fun _ h => absurd rfl h) (fun h _ => ?_) (fun p hp h _ => ⟨p, hp, h⟩)
      (fun a b ha hb h hab => ?_) n
    · exact absurd ((Ideal.eq_top_iff_one _).2 (by simpa using h)) w.isPrime.ne_top
    · rw [Nat.cast_mul] at h
      rcases w.isPrime.mem_or_mem h with h' | h'
      · exact ha h' (left_ne_zero_of_mul hab)
      · exact hb h' (right_ne_zero_of_mul hab)
  exact key _ (Ideal.absNorm_mem w.asIdeal) (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot)

private lemma valuation_lt_one_under_ideal {A B : Type} [Field A] [NumberField A] [Field B]
    [NumberField B] [Algebra A B] (v : HeightOneSpectrum (𝓞 A)) (Q : HeightOneSpectrum (𝓞 B))
    (h : Q.asIdeal.under (𝓞 A) = v.asIdeal) (c : A) :
    Q.valuation B (algebraMap A B c) < 1 ↔ v.valuation A c < 1 := by
  have : Q.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  rw [← HeightOneSpectrum.valuation_liesOver B v Q c]
  exact pow_lt_one_iff (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver Q.asIdeal v.ne_bot)

private lemma compatible_places_ideal_contraction {A B : Type} [Field A] [NumberField A] [Field B]
    [NumberField B] [Algebra A B] (v : HeightOneSpectrum (𝓞 A)) (Q : HeightOneSpectrum (𝓞 B))
    (h : compatible_valuations v Q) : Q.asIdeal.under (𝓞 A) = v.asIdeal := by
  ext x
  rw [Ideal.under, Ideal.mem_comap, ← HeightOneSpectrum.intValuation_lt_one_iff_mem,
    ← HeightOneSpectrum.intValuation_lt_one_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := B),
    ← HeightOneSpectrum.valuation_of_algebraMap (K := A)]
  exact h x

private lemma valuation_lt_one_via_ring_hom {A B : Type} [Field A] [NumberField A] [Field B]
    [NumberField B] (f : A →+* B) (v : HeightOneSpectrum (𝓞 A)) (Q : HeightOneSpectrum (𝓞 B))
    (h : ∀ x : 𝓞 A, RingOfIntegers.mapRingHom f x ∈ Q.asIdeal ↔ x ∈ v.asIdeal) (c : A) :
    Q.valuation B (f c) < 1 ↔ v.valuation A c < 1 := by
  let _ : Algebra A B := f.toAlgebra
  exact valuation_lt_one_under_ideal v Q (Ideal.ext h) c

private lemma existence_of_lifting_place {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B]
    (f : A →+* B) (v : HeightOneSpectrum (𝓞 A)) :
    ∃ Q : HeightOneSpectrum (𝓞 B),
      ∀ x : 𝓞 A, RingOfIntegers.mapRingHom f x ∈ Q.asIdeal ↔ x ∈ v.asIdeal := by
  let _ : Algebra A B := f.toAlgebra
  have := v.isMaximal
  obtain ⟨Q, hQ, ideal_le_lies_over⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 B) v.asIdeal
  refine ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, fun x => ?_⟩
  exact (Eq.to_iff (congrArg (x ∈ ·) ideal_le_lies_over.over)).symm

private lemma mem_ideal_iff_valuation_lt_one_compatible_valuations_height_one {A : Type} [Field A] [NumberField A]
    (v : HeightOneSpectrum (𝓞 A)) (x : 𝓞 A) : x ∈ v.asIdeal ↔ v.valuation A (x : A) < 1 := by
  rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := A)]

theorem height_one_spectrum_factorization_compatible_valuations_height_one_2 : height_one_spectrum_factorization_compatible_valuations_height_one_3 := by
  intro L L₂ _ _ _ _ _ w w₂ hw₂
  classical
  have : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
  let i₁ : L₂ →ₐ[L] AlgebraicClosure L := IsAlgClosed.lift
  have : FiniteDimensional L i₁.fieldRange :=
    (AlgEquiv.ofInjectiveField i₁).toLinearEquiv.finiteDimensional
  let N : IntermediateField L (AlgebraicClosure L) :=
    IntermediateField.normalClosure L i₁.fieldRange (AlgebraicClosure L)
  have : FiniteDimensional L N := inferInstance
  have : IsGalois L N := inferInstance
  have : NumberField N := NumberField.of_module_finite L N
  let j₁ : L₂ →ₐ[L] N := (IntermediateField.inclusion (IntermediateField.le_normalClosure _)).comp
    (AlgEquiv.ofInjectiveField i₁).toAlgHom
  obtain ⟨Q, hQ⟩ := existence_of_lifting_place j₁.toRingHom w₂
  have compatible_contraction := compatible_places_ideal_contraction w w₂ hw₂
  have h_lies_over : Q.asIdeal.LiesOver w.asIdeal := ⟨by
    ext x
    rw [← compatible_contraction, Ideal.under, Ideal.under, Ideal.mem_comap, Ideal.mem_comap, ← hQ]
    convert Iff.rfl using 2
    exact RingOfIntegers.ext (j₁.commutes (x : L)).symm⟩
  refine ⟨N, inferInstance, inferInstance, algebraMap L N, fun L' _ _ b w' hw' => ?_⟩
  obtain ⟨l, hl, h_log_height_9⟩ := height_one_spectrum_contains_prime w'
  have kernel_nonzero : w'.asIdeal.comap (RingOfIntegers.mapRingHom b) ≠ ⊥ := by
    intro h
    have hmem : (l : 𝓞 N) ∈ w'.asIdeal.comap (RingOfIntegers.mapRingHom b) := by
      rw [Ideal.mem_comap, map_natCast]
      exact h_log_height_9
    rw [h, Ideal.mem_bot] at hmem
    exact hl.ne_zero (by exact_mod_cast hmem)
  let Q₁ : HeightOneSpectrum (𝓞 N) := ⟨_, inferInstance, kernel_nonzero⟩
  have h_lies_over_2 : Q₁.asIdeal.LiesOver w.asIdeal := ⟨by
    ext x
    rw [Ideal.under, Ideal.mem_comap]
    change x ∈ w.asIdeal ↔ RingOfIntegers.mapRingHom b (algebraMap (𝓞 L) (𝓞 N) x) ∈ w'.asIdeal
    rw [mem_ideal_iff_valuation_lt_one_compatible_valuations_height_one, mem_ideal_iff_valuation_lt_one_compatible_valuations_height_one]
    exact (hw' x).symm⟩
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup w.asIdeal Q.asIdeal Q₁.asIdeal (N ≃ₐ[L] N)
  have hmem : ∀ x : 𝓞 L₂, RingOfIntegers.mapRingHom (b.comp ((σ : N →+* N).comp j₁.toRingHom)) x ∈
      w'.asIdeal ↔ x ∈ w₂.asIdeal := by
    intro x
    rw [← hQ x]
    have : RingOfIntegers.mapRingHom (b.comp ((σ : N →+* N).comp j₁.toRingHom)) x =
        RingOfIntegers.mapRingHom b (σ • RingOfIntegers.mapRingHom j₁.toRingHom x) :=
      RingOfIntegers.ext rfl
    rw [this]
    change σ • _ ∈ Q₁.asIdeal ↔ _
    rw [← hσ, Ideal.smul_mem_pointwise_smul_iff]
  refine ⟨b.comp ((σ : N →+* N).comp j₁.toRingHom), ?_,
    fun c => valuation_lt_one_via_ring_hom _ w₂ w' hmem c⟩
  ext c
  simp

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer.height_one_spectrum_transfer_2
