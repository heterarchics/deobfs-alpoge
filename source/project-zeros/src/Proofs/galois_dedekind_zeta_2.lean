module

public import Proofs.positive_type_character
public import Proofs.prime_ideal_norm_map
public import Proofs.galois_dedekind_zeta
public import Proofs.galois_restriction_fiber
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

@[expose] public section

namespace spectral_character_approximation.l_function_analytic.zeta_functional_equation

open NumberField NumberField.InfinitePlace Complex

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem galois_group_fixed_field (K' : Subgroup Gal(M/ℚ)) :
    decomposition_subgroup (IntermediateField.fixedField K') M = K' := by
  refine Eq.trans ?_ (IntermediateField.fixingSubgroup_fixedField K')
  ext σ
  change (∀ x : IntermediateField.fixedField K', σ (algebraMap _ M x) = algebraMap _ M x) ↔
    σ ∈ _root_.fixingSubgroup Gal(M/ℚ) ((IntermediateField.fixedField K' : Set M))
  rw [mem_fixingSubgroup_iff]
  exact ⟨fun h y hy => h ⟨y, hy⟩, fun h x => h x x.2⟩

theorem induced_character_congruence_for_equal_subgroups {H H' : Subgroup Gal(M/ℚ)} (h : H = H') :
    induced_character H (1 : H →* ℂˣ) = induced_character H' (1 : H' →* ℂˣ) := by
  subst h
  rfl

theorem real_place_embedding_extension {E : Type} [Field E] [NumberField E] [Algebra E M] [IsGalois E M]
    (v : {v : InfinitePlace E // v.IsReal}) :
    ∃ (φ : M →+* ℂ) (τ : Gal(M/E)), φ.comp (algebraMap E M) = v.1.embedding ∧
      ComplexEmbedding.IsConj φ τ := by
  have h1 := ComplexEmbedding.lift_comp_algebraMap M v.1.embedding
  have h2 : (ComplexEmbedding.conjugate (ComplexEmbedding.lift M v.1.embedding)).comp
      (algebraMap E M) = (ComplexEmbedding.lift M v.1.embedding).comp (algebraMap E M) := by
    rw [ComplexEmbedding.conjugate_comp, h1]
    exact ComplexEmbedding.isReal_iff.1 (isReal_iff.1 v.2)
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq
    (ComplexEmbedding.lift M v.1.embedding)
    (ComplexEmbedding.conjugate (ComplexEmbedding.lift M v.1.embedding)) h2.symm
  exact ⟨_, σ.symm, h1, hσ.symm⟩

theorem dedekind_zeta_functional_equation_zeta_functional_equation (hR : Artin_from_Hecke) (K' : Subgroup Gal(M/ℚ)) (φ : M →+* ℂ)
    (τ : Gal(M/ℚ)) (hτ : ComplexEmbedding.IsConj φ τ) :
    ∃ (M' : Type) (_ : Field M') (_ : NumberField M'),
      (∀ s : ℂ, 1 < s.re →
        Complex.exp (L_function_series (induced_character K' (1 : K' →* ℂˣ)) s) = dedekindZeta M' s) ∧
      ((nrRealPlaces M' + nrComplexPlaces M' : ℕ) : ℂ) =
        (induced_character K' (1 : K' →* ℂˣ) 1 + induced_character K' (1 : K' →* ℂˣ) τ) / 2 ∧
      ((nrComplexPlaces M' : ℕ) : ℂ) =
        (induced_character K' (1 : K' →* ℂˣ) 1 - induced_character K' (1 : K' →* ℂˣ) τ) / 2 := by
  refine ⟨IntermediateField.fixedField K', inferInstance, inferInstance, ?_⟩
  have hsub := galois_group_fixed_field K'
  have hind : induced_character K' (1 : K' →* ℂˣ) = induced_function (decomposition_subgroup (IntermediateField.fixedField K') M)
      (phi_eval_on_decomposition (fun _ : Gal(M/IntermediateField.fixedField K') => (1 : ℂ))) := by
    rw [← induced_character_congruence_for_equal_subgroups hsub]
    funext g
    simp only [induced_character, MonoidHom.one_apply, Units.val_one]
    rfl
  obtain ⟨c, -, hc⟩ := hR (IntermediateField.fixedField K') M
    (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ)
  have finrank_eq_2 : c.real_infinite_places.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v boolean_component_weight
    obtain ⟨φ', τ', hφ', hτ'⟩ := real_place_embedding_extension (M := M) v
    exact (hc v φ' τ' hφ' hτ').1 boolean_component_weight (MonoidHom.one_apply τ')
  have hch : induced_character (decomposition_subgroup (IntermediateField.fixedField K') M)
      (restrict_character_to_decomposition (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ)) =
        induced_character K' (1 : K' →* ℂˣ) := by
    rw [show restrict_character_to_decomposition (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ) = 1 from
      MonoidHom.one_comp _]
    exact induced_character_congruence_for_equal_subgroups hsub
  obtain ⟨g1, g2⟩ := galois_l_function.count_real_complex_places_via_characters (1 : Gal(M/IntermediateField.fixedField K') →* ℂˣ)
    c hc φ τ hτ
  rw [finrank_eq_2, Nat.sub_zero, hch] at g1
  rw [finrank_eq_2, zero_add, hch] at g2
  refine ⟨fun s hs => ?_, g1, g2⟩
  rw [hind, galois_l_function.artin_l_function_galois_invariance _ hs, galois_l_function.exp_of_galois_sum_equals_dedekind_zeta hs]

end spectral_character_approximation.l_function_analytic.zeta_functional_equation
