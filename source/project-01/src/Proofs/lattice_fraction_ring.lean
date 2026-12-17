import Proofs.valuation_wronskian_bound_3
import Proofs.valuation_subring_integrality_3
import Proofs.integral_closure_derivations
set_option autoImplicit false

namespace ideal_saturation_main_theorems.K

theorem ideal_dimension_formula.ex (o : k_data_bundle_structure) {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E] (A : Subalgebra k E) (fg : A.FG)
    (fr : IsFractionRing A E) : ∃ 𝓛, ideal_dimension_formula.auxiliary_sequence_data A 𝓛 := by
  have proper_subgroup_existence := o.noetherian_prop k E A fg
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 fg
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : Module.Finite A (integralClosure A E) := proper_subgroup_existence
  have : IsNoetherianRing (integralClosure A E) := Algebra.FiniteType.isNoetherianRing A _
  have : IsFractionRing (integralClosure A E) E := integralClosure.isFractionRing_of_finite_extension E E
  refine ⟨{O | ideal_saturation_main_theorems.B.valuation_subring_integrality_5.continuity_law_structure (integralClosure A E) O}, fun O h => ⟨⟨h.1, (ideal_saturation_main_theorems.integral_closure_and_derivations.implies_loc A 0 (fun _ _ => isIntegral_zero) O h.2).1⟩,
    fun a ha => ideal_saturation_main_theorems.B.valuation_subring_integrality_5.continuity_law_structure.sub_2 h (algebraMap A (integralClosure A E) ⟨a, ha⟩)⟩, fun f => ?_,
    fun δ hδ O h => (ideal_saturation_main_theorems.integral_closure_and_derivations.implies_loc A δ (o.derivation_preserves_integral_2 k E A fg δ hδ) O h.2).2, fun q hq O hO => ?_⟩
  · obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := integralClosure A E) f
    have index_three := nonZeroDivisors.ne_zero hb
    refine (ideal_saturation_main_theorems.B.valuation_subring_integrality_5.fin (K := E) index_three).subset fun O h => ⟨h.1, fun h1 => h.2 ((h.1.2 _).2 ⟨a, b, h1, ?_⟩)⟩
    exact div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective (integralClosure A E) E)).2 index_three)
  · exact ideal_saturation_main_theorems.B.valuation_subring_integrality_5.mem_2 (R := A) O (fun r => hO r r.2)
      (ideal_saturation_main_theorems.integral_closure_and_derivations.c_prime_is_valid A fg proper_subgroup_existence q fun _ _ _ => o.dvr_characterization_of_range (integralClosure A E) E q fun O' adjugate_times_eval h => hq O' ⟨adjugate_times_eval, h⟩)

theorem opaque_type_function_composition : k_data_bundle_structure → derivation_extension_lattice_reduction → atlas_data := fun o _ _ _ _ _ _ _ _ _ _ _ y μ F orbit_action => ideal_dimension_formula.from_avg o (ideal_dimension_formula.ex o) y μ F orbit_action

end ideal_saturation_main_theorems.K
