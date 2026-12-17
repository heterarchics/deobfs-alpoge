import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

open NumberField NumberField.InfinitePlace

noncomputable section

open scoped Classical

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

def congruence_unit_subgroup (p : Ideal (𝓞 K)) (k : ℕ) : Subgroup Kˣ :=
  Subgroup.closure {a | ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ (a : K) * (y : K) = (x : K) ∧ x - y ∈ p ^ k}

def norm_units_subgroup : Subgroup Kˣ := (Units.map (Algebra.norm K : M →* K)).range

def congruence_norm_index (p : Ideal (𝓞 K)) (k : ℕ) : ℕ := (congruence_unit_subgroup K p k ⊔ norm_units_subgroup K M).index

def totally_positive_units_subgroup : Subgroup Kˣ :=
  Subgroup.closure {a | ∀ v ∈ complex_places_filter K M, 0 < embedding_of_isReal v.2 (a : K)}

def comaximal_congruence_subgroup (S : Finset (Ideal (𝓞 K))) : Subgroup Kˣ :=
  ⨅ (q : Ideal (𝓞 K)) (_ : q.IsMaximal ∧ q ∉ S), congruence_unit_subgroup K q 0

def restricted_congruence_subgroup (S : Finset (Ideal (𝓞 K))) (k : Ideal (𝓞 K) → ℕ) : Subgroup Kˣ :=
  totally_positive_units_subgroup K M ⊓ ⨅ p ∈ S, (congruence_unit_subgroup K p (k p) ⊔ norm_units_subgroup K M)

def fiber_cardinality_over_ideal (p : Ideal (𝓞 K)) : ℕ :=
  Nat.card {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p}

def ideal_divisibility_property (F : Type) [Field F] [NumberField F] (P : Ideal (𝓞 F) → Prop) : Prop :=
  ∀ I : Ideal (𝓞 F), I ≠ ⊥ → ∃ (J : Ideal (𝓞 F)) (a b : 𝓞 F), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
    Ideal.span {a} * I = Ideal.span {b} * J ∧ ∀ Q : Ideal (𝓞 F), Q.IsMaximal → J ≤ Q → P Q

def summand_weight (m p : Ideal (𝓞 K)) : ℕ :=
  Multiset.count p (UniqueFactorizationMonoid.normalizedFactors m)

def support_function_set (m : Ideal (𝓞 K)) : Finset (Ideal (𝓞 K)) :=
  (UniqueFactorizationMonoid.normalizedFactors m).toFinset

end

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
