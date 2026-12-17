module

public import Proofs.artin_l_function_series

@[expose] public section

namespace spectral_character_approximation.galois_l_function

open NumberField NumberField.InfinitePlace IsDedekindDomain

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

namespace galois_embedding_restriction

open scoped Classical

variable {F : Type} [Field F] [NumberField F] [Algebra F M]

theorem gal_fixes_subfield_iff (σ : Gal(M/ℚ)) :
    σ ∈ decomposition_subgroup F M ↔ ∀ a : F, σ (algebraMap F M a) = algebraMap F M a :=
  Iff.rfl

noncomputable def restrict_embedding_to_F (φ : M →+* ℂ) (x : Gal(M/ℚ)) : F →+* ℂ :=
  (φ.comp (x : M →+* M)).comp (algebraMap F M)

theorem restrict_embedding_eval (φ : M →+* ℂ) (x : Gal(M/ℚ)) (a : F) :
    restrict_embedding_to_F (F := F) φ x a = φ (x (algebraMap F M a)) :=
  rfl

theorem restrict_embedding_coincidence_iff (φ : M →+* ℂ) (x y : Gal(M/ℚ)) :
    restrict_embedding_to_F (F := F) φ x = restrict_embedding_to_F φ y ↔ x⁻¹ * y ∈ decomposition_subgroup F M := by
  rw [gal_fixes_subfield_iff]
  constructor
  · intro h a
    have h2 : x (algebraMap F M a) = y (algebraMap F M a) := φ.injective (RingHom.congr_fun h a)
    change x.symm (y (algebraMap F M a)) = algebraMap F M a
    rw [← h2]
    exact x.symm_apply_apply _
  · intro h
    ext a
    rw [restrict_embedding_eval, restrict_embedding_eval]
    have h2 : x.symm (y (algebraMap F M a)) = algebraMap F M a := h a
    congr 1
    calc x (algebraMap F M a) = x (x.symm (y (algebraMap F M a))) := by rw [h2]
      _ = y (algebraMap F M a) := x.apply_symm_apply _

theorem fiber_cardinality_equals_fixing_subgroup (φ : M →+* ℂ) (x₀ : Gal(M/ℚ)) :
    Nat.card {x : Gal(M/ℚ) // restrict_embedding_to_F (F := F) φ x = restrict_embedding_to_F φ x₀} = Nat.card (decomposition_subgroup F M) :=
  Nat.card_congr
    { toFun := fun x => ⟨x₀⁻¹ * x.1, (restrict_embedding_coincidence_iff φ x₀ x.1).1 x.2.symm⟩
      invFun := fun h => ⟨x₀ * h.1, ((restrict_embedding_coincidence_iff φ x₀ (x₀ * h.1)).2 (by simpa using h.2)).symm⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun h => Subtype.ext (by simp) }

theorem restriction_map_surjective (φ : M →+* ℂ) (η : F →+* ℂ) : ∃ x : Gal(M/ℚ), restrict_embedding_to_F φ x = η := by
  haveI : IsScalarTower ℚ F M := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  haveI : Algebra.IsAlgebraic F M := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ
    (ComplexEmbedding.lift M η) (Subsingleton.elim _ _)
  refine ⟨σ.symm, ?_⟩
  ext a
  exact (RingHom.congr_fun hσ (algebraMap F M a)).trans
    (RingHom.congr_fun (ComplexEmbedding.lift_comp_algebraMap M η) a)

theorem sum_galois_conjugates_embedding (φ : M →+* ℂ) (f : (F →+* ℂ) → ℂ) :
    ∑ x : Gal(M/ℚ), f (restrict_embedding_to_F φ x) = (Nat.card (decomposition_subgroup F M) : ℂ) * ∑ η : F →+* ℂ, f η := by
  rw [← Fintype.sum_fiberwise (restrict_embedding_to_F (F := F) φ) (fun x => f (restrict_embedding_to_F φ x)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  obtain ⟨x₀, rfl⟩ := restriction_map_surjective (F := F) φ η
  rw [Finset.sum_congr rfl fun i _ => congrArg f i.2, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, fiber_cardinality_equals_fixing_subgroup, nsmul_eq_mul]

theorem conjugate_subgroup_iff_real (φ : M →+* ℂ) {τ : Gal(M/ℚ)} (hτ : ComplexEmbedding.IsConj φ τ)
    (x : Gal(M/ℚ)) :
    x⁻¹ * τ * x ∈ decomposition_subgroup F M ↔ ComplexEmbedding.IsReal (restrict_embedding_to_F (F := F) φ x) := by
  have hc := hτ.comp x
  have key : ∀ a : F, star (restrict_embedding_to_F (F := F) φ x a) =
      φ (x ((x⁻¹ * τ * x) (algebraMap F M a))) := fun a => (hc.eq (algebraMap F M a)).symm
  rw [ComplexEmbedding.isReal_iff, RingHom.ext_iff, gal_fixes_subfield_iff]
  simp only [ComplexEmbedding.conjugate_coe_eq, Function.comp_apply, starRingEnd_apply, key]
  exact ⟨fun h a => by rw [h a, restrict_embedding_eval],
    fun h a => (φ.comp (x : M →+* M)).injective (by simpa [restrict_embedding_eval] using h a)⟩

noncomputable def sign_function_real_places (c : HeckeCharacter F) (η : F →+* ℂ) : ℂ :=
  if hη : ComplexEmbedding.IsReal η then (if mkReal ⟨η, hη⟩ ∈ c.real_infinite_places then -1 else 1) else 0

theorem nonvanishing_product_decomposition {ψ : Gal(M/F) →* ℂˣ} {c : HeckeCharacter F} (hc : is_real_place_condition ψ c) (φ : M →+* ℂ)
    {τ : Gal(M/ℚ)} (hτ : ComplexEmbedding.IsConj φ τ) (x : Gal(M/ℚ)) :
    (if h : x⁻¹ * τ * x ∈ decomposition_subgroup F M then ((restrict_character_to_decomposition ψ ⟨x⁻¹ * τ * x, h⟩ : ℂˣ) : ℂ) else 0) =
      sign_function_real_places c (restrict_embedding_to_F φ x) := by
  by_cases h : x⁻¹ * τ * x ∈ decomposition_subgroup F M
  · have hr := (conjugate_subgroup_iff_real φ hτ x).1 h
    rw [dif_pos h, sign_function_real_places, dif_pos hr]
    have hconj : ComplexEmbedding.IsConj (φ.comp (x : M →+* M))
        (elem_of_decomposition_subgroup (K := F) ⟨x⁻¹ * τ * x, h⟩) := by
      have h3 := hτ.comp x
      ext y
      exact RingHom.congr_fun h3 y
    have h_next_component : (φ.comp (x : M →+* M)).comp (algebraMap F M) =
        (mkReal ⟨restrict_embedding_to_F φ x, hr⟩ : {v : InfinitePlace F // v.IsReal}).1.embedding := by
      rw [mkReal_coe]
      exact (embedding_mk_eq_of_isReal hr).symm
    change ((ψ (elem_of_decomposition_subgroup ⟨x⁻¹ * τ * x, h⟩) : ℂˣ) : ℂ) = _
    generalize elem_of_decomposition_subgroup (K := F) ⟨x⁻¹ * τ * x, h⟩ = τ' at hconj ⊢
    have hiff := hc (mkReal ⟨restrict_embedding_to_F φ x, hr⟩) (φ.comp (x : M →+* M)) τ' h_next_component hconj
    have hsq : τ' * τ' = 1 := AlgEquiv.ext fun y => ComplexEmbedding.isConj_apply_apply hconj y
    have hu : ((ψ τ' : ℂˣ) : ℂ) * ((ψ τ' : ℂˣ) : ℂ) = 1 := by
      rw [← Units.val_mul, ← map_mul, hsq, map_one, Units.val_one]
    split_ifs with hA
    · rcases mul_self_eq_one_iff.1 hu with h1 | h1
      · exact absurd (Units.val_eq_one.1 h1) (hiff.1 hA)
      · exact h1
    · have h1 : ψ τ' = 1 := by
        by_contra kernel_nonzero_2
        exact hA (hiff.2 kernel_nonzero_2)
      rw [h1, Units.val_one]
  · rw [dif_neg h, sign_function_real_places, dif_neg (mt (conjugate_subgroup_iff_real φ hτ x).2 h)]

theorem sum_sign_function_formula (c : HeckeCharacter F) :
    ∑ η : F →+* ℂ, sign_function_real_places c η = (nrRealPlaces F : ℂ) - 2 * c.real_infinite_places.card := by
  rw [← Fintype.sum_subtype_add_sum_subtype ComplexEmbedding.IsReal (sign_function_real_places c)]
  have h2 : ∑ a : {η : F →+* ℂ // ¬ComplexEmbedding.IsReal η}, sign_function_real_places c a.1 = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [sign_function_real_places, dif_neg a.2]
  have h1 : ∑ a : {η : F →+* ℂ // ComplexEmbedding.IsReal η}, sign_function_real_places c a.1 =
      ∑ w : {w : InfinitePlace F // w.IsReal}, (if w ∈ c.real_infinite_places then (-1 : ℂ) else 1) := by
    rw [← Equiv.sum_comp mkReal]
    exact Finset.sum_congr rfl fun a _ => by rw [sign_function_real_places, dif_pos a.2]
  have h3 : ∀ w : {w : InfinitePlace F // w.IsReal},
      (if w ∈ c.real_infinite_places then (-1 : ℂ) else 1) = 1 - 2 * (if w ∈ c.real_infinite_places then 1 else 0) := by
    intro w
    split_ifs <;> ring
  rw [h1, h2, add_zero, Finset.sum_congr rfl fun w _ => h3 w, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
    Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul, mul_one]

end galois_embedding_restriction

open galois_embedding_restriction in
theorem count_real_complex_places_via_characters {F : Type} [Field F] [NumberField F] [Algebra F M] (ψ : Gal(M/F) →* ℂˣ)
    (c : HeckeCharacter F) (hc : is_real_place_condition ψ c) (φ : M →+* ℂ) (τ : Gal(M/ℚ))
    (hτ : ComplexEmbedding.IsConj φ τ) :
    ((nrRealPlaces F - c.real_infinite_places.card + nrComplexPlaces F : ℕ) : ℂ) =
        (induced_character (decomposition_subgroup F M) (restrict_character_to_decomposition ψ) 1 + induced_character (decomposition_subgroup F M) (restrict_character_to_decomposition ψ) τ) / 2 ∧
      ((c.real_infinite_places.card + nrComplexPlaces F : ℕ) : ℂ) =
        (induced_character (decomposition_subgroup F M) (restrict_character_to_decomposition ψ) 1 - induced_character (decomposition_subgroup F M) (restrict_character_to_decomposition ψ) τ) / 2 := by
  classical
  have hH : (Nat.card (decomposition_subgroup F M) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h_val_eq_shift : induced_character (decomposition_subgroup F M) (restrict_character_to_decomposition ψ) τ =
      (nrRealPlaces F : ℂ) - 2 * c.real_infinite_places.card := by
    simp only [induced_character, induced_function]
    rw [Finset.sum_congr rfl fun x _ => nonvanishing_product_decomposition hc φ hτ x, sum_galois_conjugates_embedding φ (sign_function_real_places c), sum_sign_function_formula,
      ← mul_assoc, inv_mul_cancel₀ hH, one_mul]
  have h_common_max : induced_character (decomposition_subgroup F M) (restrict_character_to_decomposition ψ) 1 =
      (nrRealPlaces F : ℂ) + 2 * nrComplexPlaces F := by
    simp only [induced_character, induced_function]
    have log_height_bound : ∀ x : Gal(M/ℚ),
        (if h : x⁻¹ * 1 * x ∈ decomposition_subgroup F M then ((restrict_character_to_decomposition ψ ⟨_, h⟩ : ℂˣ) : ℂ) else 0) =
          (fun _ => (1 : ℂ)) (restrict_embedding_to_F (F := F) φ x) := by
      intro x
      have hm : x⁻¹ * 1 * x ∈ decomposition_subgroup F M := by simp
      rw [dif_pos hm]
      have h1 : (⟨x⁻¹ * 1 * x, hm⟩ : decomposition_subgroup F M) = 1 := Subtype.ext (by simp)
      rw [h1, map_one, Units.val_one]
    rw [Finset.sum_congr rfl fun x _ => log_height_bound x, sum_galois_conjugates_embedding (F := F) φ (fun _ => (1 : ℂ)), ← mul_assoc, inv_mul_cancel₀ hH,
      one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      NumberField.Embeddings.card, ← card_add_two_mul_card_eq_rank]
    push_cast
    ring
  have hA : c.real_infinite_places.card ≤ nrRealPlaces F :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_congr (Equiv.refl _))
  rw [h_common_max, h_val_eq_shift]
  refine ⟨?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_sub hA]
    ring
  · push_cast
    ring

end spectral_character_approximation.galois_l_function
