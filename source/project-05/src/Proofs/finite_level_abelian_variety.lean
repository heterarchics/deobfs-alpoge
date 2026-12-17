import Proofs.abelian_variety_nullstellensatz
import Proofs.group_scheme_equiv
import Proofs.sharp_mordell_height

namespace abelian_variety_computability

open NumberField

theorem finite_level_property_holds : finite_level_property := by
  intro K _ A
  obtain ⟨feasible_set_def, lists⟩ := computability_conjunction_holds_abelian_variety_computability
  obtain ⟨⟨⟨n, β, T, table⟩, divisors⟩, prime_homogeneous_ideal_from_evaluation⟩ := feasible_set_def.1 K
  obtain ⟨δ, δ₀, hδ⟩ := divisors (prime_homogeneous_ideal_from_evaluation A).2.2.1.toFinset
  have good : A.cover_condition A.topological_krull_dim_nat_ramification_uniformization δ :=
    ⟨le_rfl, fun w hw => by_contra fun h => hw ((hδ w).1 (by simpa using h))⟩
  obtain ⟨_, -, trivial_cone_ring_equiv_extension⟩ :=
    (((lists _ _).1 bounded_height_framework.sharp_mordell_instances.elimination_height_bound_applied).2.2.2.1 K n β T δ _ table δ₀).2 A good
  obtain ⟨c, -⟩ := trivial_cone_ring_equiv_extension
  exact ⟨_, ⟨c⟩⟩

end abelian_variety_computability
