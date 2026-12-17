import Proofs.shifted_cone_generation
set_option autoImplicit false
namespace algebraic_height_dependence

def iterated_power_vanishing_property (k : Type) [Field k] : Prop := ∀ (ι : Type) [Fintype ι] (f : ι → Polynomial k) (x : ι → k)
  (W : Set (MvPolynomial ι k)), (∀ i, 2 ≤ (f i).natDegree) →
  (∀ i j, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (f i).natDegree ^ a = (f j).natDegree ^ b) →
  is_finitely_degenerate_cover {n : ι → ℕ | ∀ A ∈ W, MvPolynomial.eval (fun i => (fun a => (f i).eval a)^[n i] (x i)) A = 0}

def iterated_power_vanishing_over_alg_closure : Prop := iterated_power_vanishing_property (AlgebraicClosure ℚ)

end algebraic_height_dependence
