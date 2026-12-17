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

theorem unit_in_ray_polytope (S : Finset (Ideal (𝓞 K))) (x : 𝓞 K) (u : Kˣ) (hu : (u : K) = (x : K))
    (hx : ∀ q : Ideal (𝓞 K), q.IsMaximal → Ideal.span {x} ≤ q → q ∈ S) :
    u ∈ artin_l_frobenius.congruence_subgroups_units.comaximal_congruence_subgroup K S := by
  classical
  simp only [artin_l_frobenius.congruence_subgroups_units.comaximal_congruence_subgroup, Subgroup.mem_iInf]
  rintro q ⟨hqm, q_in_set⟩
  apply Subgroup.subset_closure
  refine ⟨x, 1, ?_, ?_, ?_, ?_⟩
  · intro hxq
    exact q_in_set (hx q hqm ((Ideal.span_singleton_le_iff_mem q).2 hxq))
  · intro h1
    exact hqm.ne_top ((Ideal.eq_top_iff_one q).2 h1)
  · simp [hu]
  · simp

end

end invariant_function_structure.hecke_characters_and_lseries.covering_map_topology
