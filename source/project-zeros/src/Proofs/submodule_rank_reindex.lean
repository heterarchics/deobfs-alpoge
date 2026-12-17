module

public import Proofs.matroid_filtration_valuation
public import Proofs.indicator_matrix_lattice

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rank_eq_of_equiv_reindex (e : κ ≃ ι) (X : M.Sub κ) : is_pow_of_succ (M := M) (X.preimage_2 (ite_choice R e)) = is_pow_of_succ X := by
  have hbot : matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (M := M.tomatroid_structure_entropy_decomposition_determinant_4) (ite_choice R e) (⊥ : M.Sub κ) = ⊥ := by
    ext x
    simp only [sub_comap_of_linearMap_mem, sub_bot_coe, Submodule.mem_bot]
    refine ⟨fun hx => funext fun i => ?_, fun hx => by subst hx; rfl⟩
    simpa using congrFun hx (e.symm i)
  have htop : matroid_structure_entropy_decomposition_determinant_4.Sub.map (M := M.tomatroid_structure_entropy_decomposition_determinant_4) (ite_choice R e) (⊤ : M.Sub ι) = ⊤ := by
    ext y
    simp only [sub_map_pi_index_mem_iff, submodule_top_carrier, Submodule.mem_top, true_and, iff_true]
    exact ⟨y ∘ e.symm, by ext; simp⟩
  rw [rank_map_decomposition (ite_choice R e), comap_map_of_le_pow, htop, top_inf_eq, hbot, inf_bot_eq, rank_bot_zero, add_zero]

omit [Fintype κ] in
theorem mem_iInf_submodule_iff_matroid_filtration_valuation [Finite κ] {S : κ → M.Sub ι} {y} :
    y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact submodule_inf_mem_iff_submodule_lattice_operations_4.trans (by simp)

theorem rank_map_of_ker_trivial {t : Matrix κ ι R} (h : matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (M := M.tomatroid_structure_entropy_decomposition_determinant_4) t ⊥ = ⊥)
    (A : M.Sub ι) : is_pow_of_succ (M := M) (A.map t) = is_pow_of_succ A := by
  rw [rank_map_decomposition t A, h, inf_bot_eq, rank_bot_zero, add_zero]

end finite_strict_complete_distance
end entropy_decomposition_determinant
