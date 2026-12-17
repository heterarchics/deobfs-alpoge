module

public import Proofs.lift_submodule_constructions
public import Proofs.algebraic_endomorphism_subalg
import Proofs.finitely_generated_submodule

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace matroid_structure_entropy_decomposition_determinant_2
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem sub_module_closure_inductive.normal_form {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {A : M.Sub ι} (h : sub_module_closure_inductive 𝒰 ι A) :
    ∃ (n m : ℕ) (U : Fin n → M.Sub Unit) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.Sub_prod U ⊓ Sub.reindex_T k ⊥).map p := (submodule_constructions.coloring_type_implies_finitely_generated_submodule h).fin
end matroid_structure_entropy_decomposition_determinant_2
theorem matroid_structure_entropy_decomposition_determinant_2.Hom.nonempty_frobenius_lift {R : Type} [CommRing R] {M N P : matroid_structure_entropy_decomposition_determinant_2.{u} R} (φ : M.Hom N) (ψ : M.Hom P)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hk : ∀ ι [Fintype ι] A B, φ.app ι A = φ.app ι B → ψ.app ι A = ψ.app ι B) :
    ∃ χ : N.Hom P, ∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A := by
  have descend : ∀ ι [Fintype ι], ∃ χ : N.Sub ι → P.Sub ι, ∀ A, χ (φ.app ι A) = ψ.app ι A := fun ι _ =>
    ⟨fun B => ψ.app ι (Function.surjInv (hs ι) B), fun A => hk ι _ _ (Function.surjInv_eq _ _)⟩
  choose χ hχ using descend
  refine ⟨⟨fun ι _ => ⟨⟨⟨χ ι, (hs ι).forall₂.2 fun A B => ?_⟩, (hs ι).forall₂.2 fun A B => ?_⟩, ?_, ?_⟩,
    fun t => (hs _).forall.2 fun A => ?_, fun t => (hs _).forall.2 fun A => ?_⟩, hχ⟩
  · rw [← φ.hom_map_sup_hom_submodule_lattice_action_2, hχ, hχ, hχ, ψ.hom_map_sup_hom_submodule_lattice_action_2]
  · change χ ι _ = χ ι _ ⊓ χ ι _
    rw [← φ.hom_map_inf_hom_submodule_lattice_action_2, hχ, hχ, hχ, ψ.hom_map_inf_hom_submodule_lattice_action_2]
  · change χ ι _ = _
    rw [← φ.hom_map_top_hom_submodule_lattice_action_2, hχ, ψ.hom_map_top_hom_submodule_lattice_action_2]
  · change χ ι _ = _
    rw [← φ.hom_map_bot_hom_submodule_lattice_action_2, hχ, ψ.hom_map_bot_hom_submodule_lattice_action_2]
  · change χ _ _ = (χ _ _).map t
    rw [← φ.graded_component_homomorphism_compat, hχ, hχ, ψ.graded_component_homomorphism_compat]
  · change χ _ _ = (χ _ _).reindex_T t
    rw [← φ.reindex_t_app, hχ, hχ, ψ.reindex_t_app]

end entropy_decomposition_determinant
