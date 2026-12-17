module

public import Proofs.submodule_invariance

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace matroid_structure_entropy_decomposition_determinant_2
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ι : Type} [Fintype ι]

namespace Sub

def submodule_of_sub (U : M.Sub Unit) : Submodule R M.W := U.1.comap (LinearMap.pi fun _ => LinearMap.id)

variable {U V : M.Sub Unit} {w : M.W}
theorem mem_iff_eval_at_unit {x : Unit → M.W} : x ∈ U.1 ↔ x () ∈ U.submodule_of_sub := Iff.rfl
theorem sub_unit_le_implies_mem (h : U ≤ V) : U.submodule_of_sub ≤ V.submodule_of_sub := fun _ hw => h hw
theorem submodule_le_imp_sub_le (h : ∀ w ∈ U.submodule_of_sub, w ∈ V.submodule_of_sub) : U ≤ V := fun x hx => h (x ()) hx
theorem mem_inf_iff_mem_both : w ∈ (U ⊓ V).submodule_of_sub ↔ w ∈ U.submodule_of_sub ∧ w ∈ V.submodule_of_sub := Iff.rfl
theorem mem_sup_sub_unit_to_submodule_iff : w ∈ (U ⊔ V).submodule_of_sub ↔ ∃ a ∈ U.submodule_of_sub, ∃ b ∈ V.submodule_of_sub, a + b = w :=
  submodule_sup_mem_iff.trans ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a (), ha, b (), hb, congrFun e ()⟩,
    fun ⟨a, ha, b, hb, e⟩ => ⟨fun _ => a, ha, fun _ => b, hb, funext fun _ => e⟩⟩
theorem mem_sup_iff_exists_sub_submodule_lattice_operations_2 : w ∈ (U ⊔ V).submodule_of_sub ↔ ∃ a ∈ U.submodule_of_sub, w - a ∈ V.submodule_of_sub :=
  mem_sup_sub_unit_to_submodule_iff.trans ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, by rwa [← e, add_sub_cancel_left]⟩,
    fun ⟨a, ha, hb⟩ => ⟨a, ha, _, hb, add_sub_cancel a w⟩⟩
theorem mem_top_iff_x (w : M.W) : w ∈ (⊤ : M.Sub Unit).submodule_of_sub := trivial
theorem mem_bot_sub_unit_to_submodule_iff : w ∈ (⊥ : M.Sub Unit).submodule_of_sub ↔ w = 0 :=
  mem_submodule_bot_iff.trans ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩
theorem mem_map_iff_submodule_lattice_operations {t : Matrix Unit ι R} {A : M.Sub ι} :
    w ∈ (A.map t).submodule_of_sub ↔ ∃ x ∈ A.1, base_tag_true M.W t x () = w :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, funext fun _ => e⟩⟩
theorem mem_comap_image_iff {f : M.algEndoSubalgebra} : w ∈ (U.map_algEndo f).submodule_of_sub ↔ ∃ v ∈ U.submodule_of_sub, f.1 v = w :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x (), hx, congrFun e ()⟩, fun ⟨v, frame_derivative_formula, e⟩ => ⟨fun _ => v, frame_derivative_formula, funext fun _ => e⟩⟩
theorem mem_comap_iff_submodule_lattice_operations_2 {f : M.algEndoSubalgebra} : w ∈ (U.comap_algEndo f).submodule_of_sub ↔ f.1 w ∈ U.submodule_of_sub := Iff.rfl
end Sub
end matroid_structure_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
