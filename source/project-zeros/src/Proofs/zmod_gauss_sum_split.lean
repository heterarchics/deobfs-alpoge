module
public import Proofs.zmod_tuple_bijections
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.gauss_sum_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.zmod_split_preservation

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

def split (n k : ℕ) (x : ZMod (2 ^ k)) : ZMod (2 ^ n) × ZMod (2 ^ (k - n)) :=
  ((x.val : ZMod (2 ^ n)), ((x.val / 2 ^ n : ℕ) : ZMod (2 ^ (k - n))))

theorem split_bijective {n k : ℕ} (hn : n ≤ k) : Function.Bijective (split n k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => ?_, ?_⟩
  · simp only [split, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : x.val % 2 ^ n = y.val % 2 ^ n := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
    have e2 : x.val / 2 ^ n = y.val / 2 ^ n := by
      have h3 := congrArg ZMod.val h2
      rwa [ZMod.val_natCast_of_lt (additive_combinatorics_sieve.zmod_val_div_pow_bound hn x), ZMod.val_natCast_of_lt (additive_combinatorics_sieve.zmod_val_div_pow_bound hn y)]
        at h3
    apply ZMod.val_injective
    rw [← Nat.div_add_mod x.val (2 ^ n), ← Nat.div_add_mod y.val (2 ^ n), e1, e2]
  · rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, ← pow_add, Nat.add_sub_cancel' hn]

theorem split_preserves_property {n k : ℕ} (hn : n ≤ k) {B : product_finite_type → ZMod (2 ^ k)} (hB : uniform_random_variable B) :
    uniform_random_variable (shifted_pair (fun o => ((B o).val : ZMod (2 ^ n))) fun o => (((B o).val / 2 ^ n : ℕ) : ZMod (2 ^ (k - n)))) :=
  modular_pair_constructions.bijective_map_preserves_independent hB (split_bijective hn)

theorem split_preserves_weight {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {n k : ℕ} (hn : n ≤ k) (B : product_finite_type → ZMod (2 ^ k)) :
    kernel_quotient_path_construction W (shifted_pair (fun o => ((B o).val : ZMod (2 ^ n))) fun o => (((B o).val / 2 ^ n : ℕ) : ZMod (2 ^ (k - n)))) =
      kernel_quotient_path_construction W B := by
  refine W_eq_of_mutual_equiv (fun ω ω' h => ?_) (fun ω ω' h => (split_bijective hn).1 h)
  show split n k (B ω) = split n k (B ω')
  rw [h]

end spectral_character_approximation.Filter.zmod_split_preservation
