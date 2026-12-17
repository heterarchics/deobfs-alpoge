module

public import Proofs.matroid_valuation_modular

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι]

theorem sup_of_finite_set_preserves_property {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι A) : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι (sSup s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [sSup_empty]; exact .bot ι
  | insert _ _ ih =>
    rw [sSup_insert]
    exact (h _ (Set.mem_insert _ _)).sup (ih fun A hA => h A (Set.mem_insert_of_mem _ hA))

theorem inf_of_finite_set_preserves_property {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι A) : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι (sInf s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [sInf_empty]; exact .top ι
  | insert _ _ ih =>
    rw [sInf_insert]
    exact (h _ (Set.mem_insert _ _)).inf (ih fun A hA => h A (Set.mem_insert_of_mem _ hA))
end finite_strict_complete_distance

end entropy_decomposition_determinant
