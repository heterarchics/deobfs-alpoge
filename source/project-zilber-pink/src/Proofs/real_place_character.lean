import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.artin_l_function_characters

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem real_place_extends_to_conj_embedding (v : {v : InfinitePlace K // v.IsReal}) :
    ∃ (φ : L →+* ℂ) (τ : Gal(L/K)),
      φ.comp (algebraMap K L) = v.1.embedding ∧ ComplexEmbedding.IsConj φ τ := by
  let combined_map_first_component : K →+* ℂ := v.1.embedding
  have h1 : (ComplexEmbedding.lift L combined_map_first_component).comp (algebraMap K L) = combined_map_first_component :=
    ComplexEmbedding.lift_comp_algebraMap L combined_map_first_component
  have finrank_eq_3 : ComplexEmbedding.conjugate combined_map_first_component = combined_map_first_component :=
    ComplexEmbedding.isReal_iff.mp (isReal_iff.mp v.2)
  have h2 : (ComplexEmbedding.conjugate (ComplexEmbedding.lift L combined_map_first_component)).comp (algebraMap K L) =
      (ComplexEmbedding.lift L combined_map_first_component).comp (algebraMap K L) := by
    rw [ComplexEmbedding.conjugate_comp, h1, finrank_eq_3]
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := K)
    (ComplexEmbedding.lift L combined_map_first_component) (ComplexEmbedding.conjugate (ComplexEmbedding.lift L combined_map_first_component)) h2.symm
  exact ⟨ComplexEmbedding.lift L combined_map_first_component, σ.symm, h1, hσ.symm⟩

theorem real_place_in_support_iff_char_nontrivial (hr : Artin_from_Hecke) (ψ : Gal(L/K) →* ℂˣ)
    (v : {v : InfinitePlace K // v.IsReal}) (φ : L →+* ℂ) (τ : Gal(L/K))
    (hφ : φ.comp (algebraMap K L) = v.1.embedding) (hτ : ComplexEmbedding.IsConj φ τ) :
    v ∈ (choose_artin_l_function hr ψ).real_infinite_places ↔ ψ τ ≠ 1 := by
  unfold choose_artin_l_function
  exact (hr K L ψ).choose_spec.2 v φ τ hφ hτ

theorem trivial_char_support_empty (hr : Artin_from_Hecke) :
    (choose_artin_l_function (K := K) (L := L) hr 1).real_infinite_places = ∅ := by
  ext v
  simp only [Finset.notMem_empty, iff_false]
  obtain ⟨φ, τ, hφ, hτ⟩ := real_place_extends_to_conj_embedding (L := L) v
  rw [real_place_in_support_iff_char_nontrivial hr 1 v φ τ hφ hτ]
  simp

end

end artin_l_function_frobenius
end invariant_function_structure
