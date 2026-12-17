module

public import Proofs.matroid_valuation_modular
public import Proofs.indicator_matrix_submodule

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rank_invariant_under_permutation_matrix (e : κ ≃ ι) (X : M.Sub κ) : log_cubed_bound (M := M) (X.reindex_T (if_then_pick R e)) = log_cubed_bound X := by
  rw [entropy_map_add_comap (if_then_pick R e)]
  have h₁ : (X.reindex_T (if_then_pick R e)).map (if_then_pick R e) = X := sub_ext_iff_mem fun y => by
    simp only [sub_map_of_linearMap_mem, sub_comap_of_linearMap_mem]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa [Function.comp_assoc] using hy,
      by simp [Function.comp_assoc]⟩⟩
  have h₂ : X.reindex_T (if_then_pick R e) ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (if_then_pick R e) ⊥ = ⊥ := bot_unique fun x hx => mem_submodule_bot_iff.2 <| by
    have : x ∘ e = 0 := mem_submodule_bot_iff.1 (sub_comap_of_linearMap_mem.1 hx.2)
    funext i
    simpa using congrFun this (e.symm i)
  rw [h₁, h₂, val_bot_eq_zero_matroid_filtration_valuation, add_zero]

omit [Fintype κ] in
theorem mem_iinf_iff_forall [Finite κ] {S : κ → M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (p := fun T : M.Sub ι => y ∈ T.1) trivial (fun _ h _ h' => ⟨h, h'⟩) fun j _ => h j

theorem rank_map_eq_rank_of_ker_trivial {t : Matrix κ ι R} (h : matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (M := M.tomatroid_structure_entropy_decomposition_determinant_2) t ⊥ = ⊥) (A : M.Sub ι) :
    log_cubed_bound (M := M) (A.map t) = log_cubed_bound A := by
  rw [entropy_map_add_comap t A, h, inf_bot_eq, val_bot_eq_zero_matroid_filtration_valuation, add_zero]

end finite_strict_complete_distance
end entropy_decomposition_determinant
