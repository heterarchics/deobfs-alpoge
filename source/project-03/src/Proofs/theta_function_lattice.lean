import Proofs.proportional_stability_cover

namespace group_action_lifting.T

open CategoryTheory Matrix MvPolynomial galois_stabilizer_arithmetic vanishing_ideal_cone_geometry

structure T_structure {k G ι : Type} [Field k] (x : G → ι → k) : Prop where
  ne : ∀ a, x a ≠ 0
  inj : ∀ a b (c : k), x a = c • x b → a = b
  closed : ∀ y : ι → k, y ≠ 0 → (∀ p : MvPolynomial ι k,
    (∀ a (c : k), eval (c • x a) p = 0) → eval y p = 0) → ∃ (a : G) (c : k), y = c • x a
  irreducible_of_monic_mod_maximal : ∀ p q : MvPolynomial ι k, (∀ a (c : k), eval (c • x a) (p * q) = 0) →
    (∀ a (c : k), eval (c • x a) p = 0) ∨ ∀ a (c : k), eval (c • x a) q = 0

structure T_analytic_structure {k E ι : Type} [Field k] [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι]
    (e : k →+* ℂ) (Λ : AddSubgroup E) (X : E → ι → ℂ) : Prop where
  diff : Differentiable ℂ X
  ne : ∀ z, X z ≠ 0
  inj : ∀ z w, (∃ c : ℂ, X z = c • X w) ↔ z - w ∈ Λ
  derivative_injectivity : ∀ z t (c : ℂ), fderiv ℂ X z t = c • X z → t = 0
  q_bounded_closed_is_compact : ∃ C : Set E, IsCompact C ∧ ∀ z, ∃ w ∈ C, z - w ∈ Λ
  alg : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ (c : ℂ) (y : ι → k), X z = c • fun i => e (y i)

def Sub {A k G ι : Type} [CommRing A] [Field k] [AddCommGroup G] (e : A →+* k) (x : G → ι → k) :
    Prop := entropy_admissibility e (fun (a : G × G) (j : Fin 2) => x (![a.1, a.2] j)) fun a => x (a.1 - a.2)

end group_action_lifting.T
