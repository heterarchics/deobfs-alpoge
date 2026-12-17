import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.kummer_subgroup_structure

namespace invariant_function_structure.hecke_characters_and_lseries.covering_map_topology

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem primitive_root_divides_torsion {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    n ∣ Units.torsionOrder K := by
  have : NeZero n := ⟨hn.ne'⟩
  exact NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot hζ

end

end invariant_function_structure.hecke_characters_and_lseries.covering_map_topology
