import Proofs.derivation_filtration
import Proofs.dvr_transcendence_basis
import Proofs.intermediate_field_generation
set_option autoImplicit false

noncomputable section
namespace derivation_approximation_framework.span_power_intermediate_field
open GT
open IntermediateField (adjoin adjoin_le_iff)
open Set (range range_subset_iff)
open MvPolynomial (aeval restrictTotalDegree)

theorem ghost_component_zero_is_witt_vector : derivation_approximation_framework.main_implication_chain_derivation_approximation_framework_3 := by
  intro lifted_char_poly_eval _ deg denominator_clearing_property_valuation_bound_transcendence_basis_replacement bdd k _ _ _ N δ
  obtain ⟨B, hB⟩ := deg k N δ
  choose m₀ hm using bdd
  obtain ⟨m, mm⟩ : ∃ m, ∀ n ≤ N, m₀ n ≤ m := ⟨∑ n ∈ Finset.range (N + 1), m₀ n, fun n h =>
    Finset.single_le_sum (f := m₀) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le h))⟩
  obtain ⟨c, hc⟩ := denominator_clearing_property_valuation_bound_transcendence_basis_replacement N B m
  refine ⟨max c (Module.finrank k (restrictTotalDegree (Fin N) k c)), ?_⟩
  rintro X cut e ⟨L, _, _, ξ, a, b, W, gp, -, -, hW, ne, gt⟩
  obtain ⟨K, index_map_x, main_conclusion_quotients_generate_valuation_conditions, ev⟩ := eval_state_grade (k := k) ξ
  have mem : ∀ P : MvPolynomial (Fin N) k, aeval ξ P ∈ K := fun P => by rw [← ev]; exact Subtype.property _
  have le : W ≤ K := hW.le.trans (adjoin_le_iff.2 (range_subset_iff.2 fun i => div_mem (mem _) (mem _)))
  letI : Algebra W K := (IntermediateField.inclusion le).toRingHom.toAlgebra
  haveI : IsScalarTower k W K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨-, n, z, D, _, _, tb, quotient_finite_rank, -⟩ := id gt
  obtain ⟨nN, σ, _, _, y, E, φ, teichmuller_rep_eval, eval_sum_poly, phi_is_nonzero, h⟩ := pull lifted_char_poly_eval (fun O o => derivation_approximation_framework.wronskian_resultant_transcendence_invariance.valuation_ring_comap_dichotomy O o _) index_map_x main_conclusion_quotients_generate_valuation_conditions tb quotient_finite_rank
  have w_ij_in_sphere_radius_two : ∀ P, aeval index_map_x P = 0 ↔ ∀ x ∈ X, MvPolynomial.eval x P = 0 := fun P => by
    rw [← gp, ← ev]
    exact Subtype.ext_iff
  obtain ⟨d, d0, hd⟩ := hc k K teichmuller_rep_eval.fg σ y E teichmuller_rep_eval index_map_x eval_sum_poly main_conclusion_quotients_generate_valuation_conditions fun θ hθ => opt teichmuller_rep_eval.tb θ fun n e => hB X cut K index_map_x w_ij_in_sphere_radius_two n _ fun i => by
    show Option.elim (e i) θ y ∈ _
    rcases e i with _ | s
    · exact hθ
    · exact Submodule.subset_span (eval_sum_poly ⟨s, rfl⟩)
  obtain ⟨a', b', h1, h2, h3⟩ := all_elements ξ W (integrality_condition_valuation_transcendence D m) (hm n m (mm n nN) k W z D property_transfer_to_module gt tb quotient_finite_rank) ne (d := ((d * φ ^ m : K) : L))
    (fun e => mul_ne_zero d0 (pow_ne_zero _ phi_is_nonzero) (Subtype.ext e)) (fun g r => by
      obtain ⟨P, p, q⟩ := span_power_is_aeval_image index_map_x c _ (hd _ (h m g r))
      exact ⟨P, p, by rw [← ev, q, ← mul_assoc]; rfl⟩) (le_max_right c _)
  exact ⟨L, _, _, ξ, a', b', W, gp, fun i => (h1 i).trans (le_max_left _ _), h2.trans (le_max_left _ _), h3, ne, gt⟩
end derivation_approximation_framework.span_power_intermediate_field
