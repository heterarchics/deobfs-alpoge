import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.congruence_norm_subgroups
import Proofs.height_one_valuation

namespace invariant_function_structure.hecke_characters_and_lseries.covering_map_topology.valuation_index_bounds

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem surjection_from_units_to_integers_ker_containment (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    ∃ g : Kˣ →* Multiplicative ℤ, g.ker ≤ artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K p 0 := by
  obtain ⟨φ, -, existence_of_differentiable_determinant_function, -⟩ := artin_l_frobenius.congruence_subgroups_units.modular_action_structure.valuation_at_height_one_2.galois_unit_surjection_onto_fiber (K := K) (M := K) 1 p hp
    (Equiv.refl _) (fun Q => by ext x; simp [Ideal.mem_comap])
  have hsub : ∀ Q : {Q : Ideal (𝓞 K) // Q.IsMaximal ∧ Q.under (𝓞 K) = p}, Q.1 = p := by
    intro Q
    have h := Q.2.2
    simpa [Ideal.under] using h
  let vandermonde_and_nonvanishing : {Q : Ideal (𝓞 K) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} :=
    ⟨p, hp, by simp [Ideal.under]⟩
  refine ⟨(Pi.evalMonoidHom (fun _ => Multiplicative ℤ) vandermonde_and_nonvanishing).comp φ, ?_⟩
  intro x hx
  have hQ : ∀ Q, Q = vandermonde_and_nonvanishing := fun Q => Subtype.ext (hsub Q)
  have h1 : φ x = 1 := by
    funext Q
    rw [hQ Q]
    exact MonoidHom.mem_ker.mp hx
  exact (existence_of_differentiable_determinant_function x).1 h1 vandermonde_and_nonvanishing

end

end invariant_function_structure.hecke_characters_and_lseries.covering_map_topology.valuation_index_bounds
