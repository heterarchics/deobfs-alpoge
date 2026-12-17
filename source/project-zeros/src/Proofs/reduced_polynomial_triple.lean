module

public import Proofs.valuation_truncation_identities
public import Proofs.resultant_vanishing_multiplicity
public import Proofs.mobius_embedding_resultant

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.cone_sequence_polynomial_identities

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.coprime_polynomial_existence spectral_character_approximation.Filter spectral_character_approximation.Filter.admissible_data_probabilistic_independence_bounds

theorem base_case_polynomial_identity {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    coprime_valuation_condition_cone_sequence_polynomial_identities p 1 X (fun _ => 1) (some 0) ∧ max_nat_degree (1 : (ZMod p)[X]) X = 1 := by
  have hl : max_nat_degree (1 : (ZMod p)[X]) X = 1 := point_satisfies_relation.degree_one_poly_mobius
  refine ⟨⟨isCoprime_one_left, hl.ge, fun v _ => ?_, ?_⟩, hl⟩
  · obtain ⟨h1, h2⟩ := point_satisfies_relation.fixed_point_embedded_consequences (1 : (ZMod p)[X]) X _ (point_satisfies_relation.identity_mobius_fixes_points _)
    refine ⟨h1, ?_⟩
    rw [h2, hl, point_satisfies_relation.identity_mobius_derivative_trivial]
  · rw [point_satisfies_relation.embed_commutes_mobius, point_satisfies_relation.identity_mobius_fixes_points]

theorem existence_of_reduced_polynomial_triple {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (e : Fin 3 → ℕ) (d : ℕ) (hsum : ∑ v, e v = 2 * d + 1)
    (h_lift_preserves_pair : ∀ v v', v ≠ v' → d < e v + e v') :
    ∃ (f g : (ZMod p)[X]) (e' : Fin 3 → ℕ) (t : option_int_type), coprime_valuation_condition_cone_sequence_polynomial_identities p f g e' t ∧ (∀ v, e' v ≤ e v) ∧
      ∑ v, e v + 2 * max_nat_degree f g + 1 ≤ 2 * ∑ v, e' v := by
  classical
  have h_summable_norm : ∑ x ∈ three_point_set_sieve_constructions p, e (three_point_index p x) = 2 * d + 1 := by
    rw [point_satisfies_relation.sum_reindex_by_cube_root (p := p) (fun v => e v)]; exact hsum
  have pair_distinct_bound : ∀ x ∈ three_point_set_sieve_constructions p, ∀ y ∈ three_point_set_sieve_constructions p, x ≠ y → d < e (three_point_index p x) + e (three_point_index p y) := by
    intro x hx y hy hxy
    refine h_lift_preserves_pair _ _ fun h => hxy ?_
    rw [← point_satisfies_relation.roundtrip_cube_root_on_set hx, ← point_satisfies_relation.roundtrip_cube_root_on_set hy, h]
  obtain ⟨f, g, hcop, h_last_component_47, h_coprime_factor, c, hc, hN⟩ :=
    spectral_character_approximation.coprime_polynomial_existence.exists_coprime_reduction (three_point_set_sieve_constructions p) (point_satisfies_relation.cube_root_set_cardinality (p := p)) (fun x => e (three_point_index p x)) d h_summable_norm pair_distinct_bound
  obtain ⟨e', coroot_commutes_with_other_e⟩ : ∃ e' : Fin 3 → ℕ, ∀ v, e' v = e v - c (option_int_type.mk_word p (Q_to_B v)) := ⟨_, fun _ => rfl⟩
  obtain ⟨t, ht⟩ := point_satisfies_relation.every_point_is_cube_root (p := p) (reduce_modulo_place f g (option_int_type.mk_word p (some 0)))
  refine ⟨f, g, e', t, ⟨hcop, h_last_component_47, fun v boolean_component_weight => ?_, ?_⟩, fun v => by rw [coroot_commutes_with_other_e]; exact Nat.sub_le _ _, ?_⟩
  · rw [coroot_commutes_with_other_e] at boolean_component_weight ⊢
    have hlt : c (option_int_type.mk_word p (Q_to_B v)) < e (three_point_index p (option_int_type.mk_word p (Q_to_B v))) := by
      rw [point_satisfies_relation.left_inverse_of_cube_root (p := p)]; omega
    obtain ⟨complex_sign_to_zmod2, add_order_eq_n⟩ := (hN _ (point_satisfies_relation.cube_root_image_in_set v)).2 hlt
    obtain ⟨h1, h2⟩ := point_satisfies_relation.fixed_point_embedded_consequences f g _ complex_sign_to_zmod2
    refine ⟨h1, ?_⟩
    rw [h2]
    rw [point_satisfies_relation.left_inverse_of_cube_root (p := p)] at add_order_eq_n
    exact add_order_eq_n
  · rw [ht, point_satisfies_relation.embed_commutes_mobius]
  · have pow_le_house_pow : ∑ x ∈ three_point_set_sieve_constructions p, c x = ∑ v, c (option_int_type.mk_word p (Q_to_B v)) := by
      rw [← point_satisfies_relation.sum_reindex_by_cube_root (p := p) (fun v => c (option_int_type.mk_word p (Q_to_B v)))]
      exact Finset.sum_congr rfl fun x hx => by rw [point_satisfies_relation.roundtrip_cube_root_on_set hx]
    have key : ∑ v, e v ≤ ∑ v, e' v + ∑ v, c (option_int_type.mk_word p (Q_to_B v)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => by rw [coroot_commutes_with_other_e]; omega
    rw [pow_le_house_pow] at hc
    omega

end spectral_character_approximation.Filter.cone_sequence_polynomial_identities
