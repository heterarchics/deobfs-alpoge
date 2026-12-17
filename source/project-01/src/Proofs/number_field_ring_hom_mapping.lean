import Proofs.diophantine_axiom_framework

set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField

namespace ideal_saturation_main_theorems.E.ring_hom_mapping_and_number_field_embeddings

theorem block_map {N : ℕ} {A B J : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (G : J → exponential_map_posdef N A) :
    gen (span_2 ψ G) = (gen G).map (map ψ) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]
  rfl

theorem local_pairing_log {N : ℕ} {A B B' J : Type} [CommRing A] [CommRing B] [CommRing B'] (f : A →+* B) (g : B →+* B')
    (G : J → exponential_map_posdef N A) : span_2 g (span_2 f G) = span_2 (g.comp f) G := _root_.funext fun j => map_map f g (G j)

theorem prod_type_decidable (k : d_operator_axioms) {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : approximate_eigen_valuation s N A) :
    span_2 f (logHeight_sum_bound d F) = logHeight_sum_bound d (map f F) := by
  obtain ⟨e, -, he⟩ := (k s N d).1
  funext β
  refine MvPolynomial.ext _ _ fun α => ?_
  unfold span_2
  rw [coeff_map, he, he, coeff_map]

theorem ext {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (φ : K →+* ℂ) :
    ∃ ψ : L →+* ℂ, ∀ x, ψ (algebraMap K L x) = φ x := by
  let _ : Algebra K ℂ := φ.toAlgebra
  exact ⟨(IsAlgClosed.lift : L →ₐ[K] ℂ), (IsAlgClosed.lift : L →ₐ[K] ℂ).commutes⟩

theorem mem_2 {K L : Type} [Field K] [Field L] (f : K →+* L) (O : ValuationSubring L) {x : K} (h : IsIntegral ℤ x) :
    f x ∈ O := by
  have h1 : IsIntegral O (f x) := h.map_of_comp_eq (Int.castRingHom O) f (Subsingleton.elim _ _)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h1
  exact hy ▸ y.2

theorem exists_factor_nonzero_map {s N : ℕ} {K L : Type} [Field K] [Field L] (f : K →+* L) (O : ValuationSubring L) (F : approximate_eigen_valuation s N K) (D : ℕ)
    (h : ∀ α, IsIntegral ℤ (F.coeff α)) (h' : ∃ α, F.coeff α ≠ 0 ∧ IsIntegral ℤ (D / F.coeff α))
    (hD : O.valuation (D : L) = 1) : is_primitive_matrix O (map f F) := by
  obtain ⟨α, h0, h1⟩ := h'
  refine ⟨fun β => by rw [coeff_map]; exact mem_2 f O (h β), α, ?_⟩
  rw [coeff_map]
  refine le_antisymm ((O.valuation_le_one_iff _).2 (mem_2 f O (h α))) ?_
  rw [← hD, ValuationSubring.valuation_le_iff]
  refine ⟨⟨_, mem_2 f O h1⟩, ?_⟩
  show f _ * f _ = _
  rw [← map_mul, div_mul_cancel₀ _ h0, map_natCast]

theorem ring {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (φ : K →+* ℂ)
    (O : ValuationSubring L) (D : ℕ) (hD : O.valuation (D : L) = 1) : ∃ (j : 𝓞 K →+* O) (ι : O →+* ℂ),
      Function.Injective ι ∧ ι.comp j = φ.comp (algebraMap (𝓞 K) K) ∧
      O.subtype.comp j = (algebraMap K L).comp (algebraMap (𝓞 K) K) ∧
        ∀ t : ℂ, (∃ x : 𝓞 K, φ x = D * t) → t ∈ Set.range ι := by
  obtain ⟨ψ, hψ⟩ := ext (L := L) φ
  have h0 : (D : L) ≠ 0 := fun h => by simp [h] at hD
  have h1 : (D : L)⁻¹ ∈ O := by rw [← O.valuation_le_one_iff, map_inv₀, hD, inv_one]
  refine ⟨((algebraMap K L).comp (algebraMap (𝓞 K) K)).codRestrict O fun x => mem_2 _ O x.isIntegral_coe,
    ψ.comp O.subtype, ψ.injective.comp Subtype.val_injective, RingHom.ext fun x => hψ _, RingHom.ext fun _ => rfl, ?_⟩
  rintro t ⟨x, hx⟩
  refine ⟨⟨(D : L)⁻¹ * algebraMap K L x, mul_mem h1 (mem_2 _ O x.isIntegral_coe)⟩, ?_⟩
  show ψ (_ * _) = t
  rw [map_mul, hψ, hx, map_inv₀, map_natCast, inv_mul_cancel_left₀]
  exact_mod_cast h0

theorem kernel_ideal_uniqueness (k : d_operator_axioms) {s N d : ℕ} {A K L J : Type} [CommRing A] [Field K] [Field L] (O : ValuationSubring L)
    (i : A →+* K) (f : K →+* L) (j : A →+* O) (h : O.subtype.comp j = f.comp i) (G : J → exponential_map_posdef N A) (F : approximate_eigen_valuation s N K)
    (hG : gen (span_2 i G) = gen (logHeight_sum_bound d F)) : saturation_2 ((gen (span_2 j G)).map (map O.subtype)) = witt_ideal d (map f F) := by
  rw [← block_map, local_pairing_log, h, ← local_pairing_log, block_map, hG, ← block_map, prod_type_decidable k]
  rfl

end ideal_saturation_main_theorems.E.ring_hom_mapping_and_number_field_embeddings
