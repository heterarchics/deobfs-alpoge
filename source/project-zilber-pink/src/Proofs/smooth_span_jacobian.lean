import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace zero_count_main

open Filter Topology

noncomputable section

def iterated_power_tower_bounded_height_finiteness : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ iterated_power_tower_bounded_height_finiteness k x

abbrev bracket_structure (ι : Type) : Type := (ι → ℝ) → ℝ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def W (L : List (bracket_structure ι)) : Submodule ℝ (bracket_structure ι) :=
  Submodule.span ℝ ({1} ∪ Set.range (fun (i : ι) (x : ι → ℝ) => x i) ∪ {f | f ∈ L})

def prime_span_is_prime (j : ι) (f : bracket_structure ι) : bracket_structure ι := fun x => fderiv ℝ f x (Pi.single j 1)

def chain_of_boxes (α : ℕ) : List (bracket_structure ι) → Prop
  | [] => True
  | φ :: L => chain_of_boxes α L ∧ (∀ k : ℕ, ContDiff ℝ k φ) ∧ ∀ j, prime_span_is_prime j φ ∈ W (φ :: L) ^ α

def size_and_smoothness_hypothesis (S : ℕ) (L : List (bracket_structure ι)) : Prop := 16 ≤ S ∧ Fintype.card ι + L.length ≤ S ∧ chain_of_boxes S L

def structure_morphism (H : ι → bracket_structure ι) (p : ι → ℝ) : Prop := ∀ ξ : ι → ℝ, (∀ i, fderiv ℝ (H i) p ξ = 0) → ξ = 0

def matroid_isomorphism (g : bracket_structure ι) (Λ : Finset ι) (p : ι → ℝ) : Prop :=
  ∀ H : ι → ι → MvPolynomial (Fin 2) ℝ, (∀ l l', H l l' ≠ 0) → ∀ᶠ x in 𝓝 p, g x = 0 →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, MvPolynomial.eval ![x l, x l'] (H l l') = 0) → x = p

def uniform_zero_bound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (bracket_structure ι)) (H : ι → bracket_structure ι) (P : Finset (ι → ℝ)), size_and_smoothness_hypothesis S L →
    (∀ i, H i ∈ W L ^ S) → (∀ p ∈ P, (∀ i, H i p = 0) ∧ structure_morphism H p) → P.card ≤ iterated_power_tower_bounded_height_finiteness 3 S

def property_with_bound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (bracket_structure ι)) (g : bracket_structure ι) (Λ : Finset ι) (T : ℝ)
    (P : Finset (ι → ℝ)), size_and_smoothness_hypothesis S L → g ∈ W L ^ S → 1 ≤ T →
    (∀ p ∈ P, g p = 0 ∧ matroid_isomorphism g Λ p ∧ ∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) →
      (P.card : ℝ) ≤ iterated_power_tower_bounded_height_finiteness (Λ.card + 12) S * T ^ (1 / (S : ℝ))

end

end zero_count_main
