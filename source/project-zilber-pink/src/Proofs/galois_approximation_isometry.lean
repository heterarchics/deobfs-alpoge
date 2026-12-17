module
public import Proofs.field_isometry_surjection
public import Proofs.bilinear_lipschitz_bounds
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.kernel_equivariance_local
public import Proofs.probabilistic_independence_bounds_5

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L}

theorem field_surj_onto.F_map_mean_zero {u : h.W.M.F} (hu : field_surj_onto h u) : u.step_mean = 0 := by
  obtain ⟨x, hx, rfl⟩ := hu
  exact (h.W.F_d_vanishes hx).1

theorem field_surj_onto.valid_implies_well_formed {u : h.W.M.F} (hu : field_surj_onto h u) : is_nonpositive_on_special_set u := by
  obtain ⟨x, hx, rfl⟩ := hu
  exact implies_probabilistic_independence_bounds_5 hx

theorem field_surj_onto.smul {u : h.W.M.F} (hu : field_surj_onto h u) (t : ℝ≥0) : field_surj_onto h (t • u) := by
  obtain ⟨x, hx, rfl⟩ := hu
  by_cases ht : t = 0
  · subst ht
    refine ⟨path_x.integrable_zero_2, ⟨∅, path_x.monotone_on_empty⟩, ?_⟩
    rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]
    exact h.W.B_F_zero_is_zero
  · refine ⟨x.scaling t, ?_, h.W.scale t x ht hx⟩
    obtain ⟨I, h_fx⟩ := hx
    exact ⟨I, h_fx.scaling (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht))⟩

theorem loc_implies_property {Γ : Type} {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) : field_surj_onto h (gamma_condition h.W Z) := by
  exact ⟨_, kernel_quotient_valid one_point_weighted_sum_probabilistic_independence_bounds, rfl⟩

theorem element_of_type_B_satisfies_property (B : partition_block) : field_surj_onto h (B.neg_2 h.W) := by
  have hg : is_renaming_perm B.g.1 := B.g.2
  exact ⟨(path_x.transcendence_degree ⊤ B.I).move B.g.1, (top_level_finset_satisfies_property B.I).move hg, (h.W.action_commutes_with_embedding_admissible_group_action B.g (top_level_finset_satisfies_property B.I)).symm⟩

theorem field_surj_onto.lift_map_ring_equiv_compat (hI : isometry_on_units h) (p : transcendental_witness L) {u u' : h.W.M.F} (hu : field_surj_onto h u) (hu' : field_surj_onto h u') :
    dist ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one u) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one u') = dist u u' := by
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨x', hx', rfl⟩ := hu'
  rw [hI p x x' hx hx', zero_component_implies_identity_additive_combinatorics_sieve (h.W.F_d_vanishes hx).1, zero_component_implies_identity_additive_combinatorics_sieve (h.W.F_d_vanishes hx').1]

theorem field_surj_onto.scaled_distance_on_predicate_elements (hI : isometry_on_units h) (p : transcendental_witness L) {u u' : h.W.M.F} (hu : field_surj_onto h u)
    (hu' : field_surj_onto h u') (t : ℝ≥0) :
    dist ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (t • u)) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (t • u')) = t * dist u u' := by
  rw [(hu.smul t).lift_map_ring_equiv_compat hI p (hu'.smul t), normed_smul_metric_space.dist_smul_nnreal]

end additive_combinatorics_sieve.Field.field_galois_approximation
