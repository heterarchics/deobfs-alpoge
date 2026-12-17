import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.galois_ideal_factor
import Proofs.hilbert90_galois_cohomology
import Proofs.galois_s_unit_norm

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem finrank_rel_index_bound (hcyc : IsCyclic Gal(M/K)) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ p ∈ S, p.IsMaximal) (hK : ideal_divisibility_property K (· ∈ S))
    (h_diff_det_hyp : ∀ p : Ideal (𝓞 K), p.IsMaximal → has_ramification_above K M p → p ∈ S) (k : Ideal (𝓞 K) → ℕ) :
    Module.finrank K M * (restricted_congruence_subgroup K M S k).relIndex (comaximal_congruence_subgroup K S) ≤
      (∏ p ∈ S, Module.finrank K M / fiber_cardinality_over_ideal K M p) * 2 ^ (complex_places_filter K M).card := by
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  have hn : 0 < Module.finrank K M := Module.finrank_pos
  obtain ⟨hfin, hq⟩ := galois_divisor_group.galois_ideal_factorization_formula σ hσ S hS
  have h2 := galois_divisor_group.hilbert90_cohomology_trivial σ hσ S hS hK h_diff_det_hyp
  have h3 := galois_divisor_group.S_unit_group_relIndex_bound σ hσ S hS k hfin.1
  unfold shift_operator_exact_sequences.rational_cardinality_ratio at hq
  rw [h2, Nat.cast_one, div_one] at hq
  have hn' : (Module.finrank K M : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have key : Module.finrank K M * Nat.card (shift_operator_exact_sequences.quotient_ker_one_minus_sigma_mod_range (galois_divisor_group.endomorphism_on_additive_subgroup (galois_divisor_group.galois_unit_homomorphism K M σ)
      (galois_divisor_group.unit_group_avoiding_ideals K M S) (galois_divisor_group.galAction_preserves_S_unit_group S σ)) (Module.finrank K M)) =
      (∏ p ∈ S, Module.finrank K M / fiber_cardinality_over_ideal K M p) * 2 ^ (complex_places_filter K M).card := by
    have : ((Module.finrank K M : ℕ) : ℚ) * (Nat.card (shift_operator_exact_sequences.quotient_ker_one_minus_sigma_mod_range (galois_divisor_group.endomorphism_on_additive_subgroup (galois_divisor_group.galois_unit_homomorphism K M σ)
      (galois_divisor_group.unit_group_avoiding_ideals K M S) (galois_divisor_group.galAction_preserves_S_unit_group S σ)) (Module.finrank K M)) : ℚ) =
      ((∏ p ∈ S, Module.finrank K M / fiber_cardinality_over_ideal K M p : ℕ) : ℚ) * 2 ^ (complex_places_filter K M).card := by
      rw [hq]; field_simp
    exact_mod_cast this
  rw [← key]
  exact Nat.mul_le_mul_left _ h3

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
