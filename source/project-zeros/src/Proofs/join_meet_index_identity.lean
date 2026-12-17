import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.kummer_subgroup_structure

namespace invariant_function_structure.hecke_characters_and_lseries.covering_map_topology

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem join_meet_index_identity {G : Type*} [CommGroup G] (H U : Subgroup G) :
    (H ⊔ U).index * (H.subgroupOf U).index = H.index := by
  have h := Subgroup.relIndex_mul_index (le_sup_left : H ≤ H ⊔ U)
  rw [Subgroup.relIndex_sup_left] at h
  rw [mul_comm]
  exact h

end

end invariant_function_structure.hecke_characters_and_lseries.covering_map_topology
