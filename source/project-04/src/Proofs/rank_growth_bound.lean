import Proofs.valuation_submodule_constructions
import Proofs.transcendence_basis_degree
import Proofs.transcendence_degree_vanishing
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.jacobian_transcendence.C
open derivation_approximation_framework MvPowerSeries

theorem idx_2 (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (binomial_matrix_filtration_bounds_and_binomial_weights : derivation_approximation_framework.main_conjecture_derivation_approximation_framework) (existence_nonzero_denominator : derivation_approximation_framework.cross_coefficient_transfer_for_char_zero_fields) : transcendence_main_conjectures.C.rank_bound_implies_growth_bound := by
  intro k K _ _ _ _ hg n t D τ U T fg b cp E q hq i p
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k E
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (hs.cardinalMk_eq_trdeg.trans hq)
  have hz := hs.comp_equiv e.symm
  have lift_to_zmod_p_pow := fg_scalar_tower_transfer (K := K) T.fg hz
  obtain ⟨D', f, -⟩ := (lifted_char_poly_eval k E lift_to_zmod_p_pow (Fin q) _ hz).1
  obtain ⟨τ', T'⟩ := (binomial_matrix_filtration_bounds_and_binomial_weights.1 k E lift_to_zmod_p_pow (Fin q) _ D' f).1
  refine encard_cover_bound τ' T'.const (fg.pow i) (fun m u c => (binomial_matrix_filtration_bounds_and_binomial_weights.2 k E K T.fg hg q _ D' τ' U T' fg m u c).1) ?_
  rintro _ ⟨m, u, c, hu, rfl⟩ s0
  have shift_odd_indexed_linear_map : (linear_combination_tau τ' u c).order = (linear_combination_tau τ u fun i => algebraMap E K (c i)).order := ENat.eq_of_forall_natCast_le_iff fun N => (transcendence_degree_vanishing.order_bound_via_vanishing existence_nonzero_denominator T T' u c).trans (transcendence_degree_vanishing.order_bound_via_vanishing existence_nonzero_denominator T T u _).symm
  exact shift_odd_indexed_linear_map ▸ cp i p _ ⟨m, u, _, hu, rfl⟩ fun h => s0 (order_eq_top_iff.1 (shift_odd_indexed_linear_map.trans (order_eq_top_iff.2 h)))
end transcendence_main_conjectures.jacobian_transcendence.C
