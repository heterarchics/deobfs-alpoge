import Proofs.shifted_cone_generation
import Proofs.homogeneous_system_transcendence
set_option autoImplicit false

namespace transcendental_extension_setup
open E291425

def main_theorems_and_valuation_conditions : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ι → ℕ) (f : ∀ i, homogeneous_triple_with_trivial_zero 1 (d i))
  (x : ι → Fin 2 → dual_algebraic_closure_Q) (W : Set (MvPolynomial (ι × Fin 2) dual_algebraic_closure_Q)), (∀ i, 2 ≤ d i) → (∀ i, x i ≠ 0) →
  (∀ A ∈ W, ∀ i, ∃ m : ℕ, A.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) m) →
  algebraic_height_dependence.is_finitely_degenerate_cover {n : ι → ℕ | ∀ A ∈ W, MvPolynomial.eval (fun p => (f p.1).small_truncation_span (x p.1) (n p.1) p.2) A = 0}

end transcendental_extension_setup
