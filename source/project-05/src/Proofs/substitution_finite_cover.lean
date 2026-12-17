module
public import Proofs.bounded_poly_mobius_data
public import Proofs.bounded_model_framework

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.bounded_model_framework MvPolynomial

def main_theorem_41 {γ ι : Type} (c : γ → ℤ) : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial (Empty ⊕ ι) ℤ :=
  eval₂Hom C (Sum.elim (fun g => C (c g)) fun i => X (.inr i))
structure structure_equivalence_under_substitution {γ Φ B : Type} {s : ℕ} (𝓖 : generating_tuple_data γ s Φ B) (c : γ → ℤ) (𝓜 : generating_tuple_data Empty s Φ B) : Prop where
  tree : 𝓖.inv = 𝓜.inv ∧ 𝓖.fr = 𝓜.fr ∧ 𝓖.root = 𝓜.root ∧ 𝓖.par = 𝓜.par ∧ 𝓖.pos = 𝓜.pos ∧ 𝓖.u = 𝓜.u ∧ 𝓖.u' = 𝓜.u' ∧ 𝓖.lattice_elem_from_scalars = 𝓜.lattice_elem_from_scalars
  poly : main_theorem_41 c 𝓖.dl = 𝓜.dl ∧ 𝓖.W.map (main_theorem_41 c) = 𝓜.W ∧ (∀ f, (𝓖.el f).map (main_theorem_41 c) = 𝓜.el f ∧
    (𝓖.mp f).map (main_theorem_41 c) = 𝓜.mp f) ∧ ∀ β, main_theorem_41 c (𝓖.P β) = 𝓜.P β
def substitution_preserves_evaluation_algebraic_height_bounds_5_3 : Prop := ∀ {γ Φ B : Type} {s : ℕ} (𝓖 : generating_tuple_data γ s Φ B) (c : γ → ℤ) (𝓜 : generating_tuple_data Empty s Φ B), structure_equivalence_under_substitution 𝓖 c 𝓜 →
  (𝓜.representable Empty.elim → 𝓖.representable c) ∧ (∀ (S : Type) [CommRing S] (t : Fin s → S), mv_eval_with_integer_and_ring_vars c t 𝓖.dl = mv_eval_with_integer_and_ring_vars Empty.elim t 𝓜.dl ∧
    𝓖.W.map (mv_eval_with_integer_and_ring_vars c t) = 𝓜.W.map (mv_eval_with_integer_and_ring_vars Empty.elim t) ∧ ∀ f, (𝓖.mp f).map (mv_eval_with_integer_and_ring_vars c t) = (𝓜.mp f).map (mv_eval_with_integer_and_ring_vars Empty.elim t)) ∧
  ∀ (L : Type) [Field L] [NumberField L] (t : Fin s → ℚ) (ϑ : L), 𝓖.val c t ϑ = 𝓜.val Empty.elim t ϑ
abbrev poly_index_type (Φ B : Type) (s b : ℕ) := ((Bool ⊕ Φ × Bool) × Fin (b + 1) × (Fin s → Fin (b + 1))) ⊕ B × (Option (Fin s) → Fin (b + 1))
def finite_cover_existence_algebraic_height_bounds_5 : Prop := ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s b : ℕ), ∃ 𝒢 : Set (generating_tuple_data (poly_index_type Φ B s b) s Φ B), 𝒢.Finite ∧
  (∀ 𝓖 ∈ 𝒢, model_bounded_at_level ((s + 1) * b + 1) 𝓖) ∧ ∀ (X : ℕ) (𝓜 : generating_tuple_data Empty s Φ B), model_bounded_data X b 𝓜 →
    ∃ 𝓖 ∈ 𝒢, ∃ c, structure_equivalence_under_substitution 𝓖 c 𝓜 ∧ ∀ g, (c g).natAbs ≤ X ^ b

def main_consequence_proposition : Prop := substitution_preserves_evaluation_algebraic_height_bounds_5_3 → finite_cover_existence_algebraic_height_bounds_5 → existence_of_bounds_algebraic_height_bounds_5

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
