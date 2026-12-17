module

public import Proofs.matroid_filtration_valuation

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι]

theorem sup_closed_under_property {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι A) :
    matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι (sSup s) := by
  obtain ⟨t, rfl⟩ := hs.exists_finset_coe
  rw [← Finset.sup_id_eq_sSup]
  exact Finset.sup_induction (.bot ι) (fun _ a _ b => a.sup b) fun A hA => h A hA
theorem inf_closed_under_property {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι A) :
    matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι (sInf s) := by
  obtain ⟨t, rfl⟩ := hs.exists_finset_coe
  rw [← Finset.inf_id_eq_sInf]
  exact Finset.inf_induction (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.top ι) (fun _ a _ b => a.inf b) fun A hA => h A hA
end finite_strict_complete_distance

end entropy_decomposition_determinant
