module

public import Proofs.submodule_invariant_endomorphism

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace matroid_structure_entropy_decomposition_determinant_4
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι : Type} [Fintype ι]

namespace Sub

def submodule_of_sub (U : M.Sub Unit) : Submodule R M.W := U.1.comap (LinearMap.pi fun _ => LinearMap.id)

variable {U V : M.Sub Unit} {w : M.W}

private theorem submodule_unit_equiv : w ∈ U.submodule_of_sub ↔ (fun _ : Unit => w) ∈ U.1 := Iff.rfl

theorem submodule_unit_apply {x : Unit → M.W} : x ∈ U.1 ↔ x () ∈ U.submodule_of_sub := Iff.rfl

theorem sub_le_implies_sub_le (h : U ≤ V) : U.submodule_of_sub ≤ V.submodule_of_sub := fun _ hw => Sub.le_iff_forall_b_le.mp h hw

theorem injective_order (h : ∀ w ∈ U.submodule_of_sub, w ∈ V.submodule_of_sub) : U ≤ V :=
  Sub.le_iff_forall_b_le.mpr fun _ hx => submodule_unit_apply.mpr (h _ (submodule_unit_apply.mp hx))

theorem mem_inf_sub_unit_to_submodule_iff : w ∈ (U ⊓ V).submodule_of_sub ↔ w ∈ U.submodule_of_sub ∧ w ∈ V.submodule_of_sub := by
  rw [submodule_unit_equiv, Sub.submodule_inf_carrier, Submodule.mem_inf]; rfl

theorem carrier_sup_iff_sum_decomposition : w ∈ (U ⊔ V).submodule_of_sub ↔ ∃ a ∈ U.submodule_of_sub, ∃ b ∈ V.submodule_of_sub, a + b = w := by
  rw [submodule_unit_equiv, Sub.submodule_sup_carrier, Submodule.mem_sup]
  exact ⟨fun ⟨y, hy, z, hz, e⟩ => ⟨_, hy, _, hz, congrFun e ()⟩,
    fun ⟨a, ha, b, hb, e⟩ => ⟨_, ha, _, hb, funext fun _ => e⟩⟩

theorem mem_sup_iff_exists_sub_submodule_lattice_operations_3 : w ∈ (U ⊔ V).submodule_of_sub ↔ ∃ a ∈ U.submodule_of_sub, w - a ∈ V.submodule_of_sub := by
  simp [carrier_sup_iff_sum_decomposition, ← eq_sub_iff_add_eq']

theorem carrier_top_is_universal (w : M.W) : w ∈ (⊤ : M.Sub Unit).submodule_of_sub := by
  simp [submodule_unit_equiv]

theorem carrier_bot_iff_eq_zero : w ∈ (⊥ : M.Sub Unit).submodule_of_sub ↔ w = 0 := by
  simp [submodule_unit_equiv, funext_iff]

theorem map_sub_carrier_iff_exists_preimage {t : Matrix Unit ι R} {A : M.Sub ι} :
    w ∈ (A.map t).submodule_of_sub ↔ ∃ x ∈ A.1, multiplicative_action_instance M.W t x () = w := by
  simp [submodule_unit_equiv, funext_iff, Unique.forall_iff]

theorem image_mem_iff_preimage {f : M.algEndoSubalgebra} : w ∈ (U.sub_map_by_endomorphism f).submodule_of_sub ↔ ∃ v ∈ U.submodule_of_sub, f.1 v = w := by
  rw [submodule_unit_equiv, Sub.mem_map_algEndo]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨_, hx, congrFun e ()⟩, fun ⟨v, boolean_component_weight, e⟩ => ⟨_, boolean_component_weight, funext fun _ => e⟩⟩

theorem mem_comap_iff_submodule_lattice_operations_2 {f : M.algEndoSubalgebra} : w ∈ (U.sub_comap_by_endomorphism f).submodule_of_sub ↔ f.1 w ∈ U.submodule_of_sub := Iff.rfl
end Sub
end matroid_structure_entropy_decomposition_determinant_4

end entropy_decomposition_determinant
