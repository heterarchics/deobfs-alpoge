import Proofs.canonical_height_annihilator
set_option autoImplicit false

namespace transcendence_bounded_freeness
open MvPolynomial

def choice_admissibility : Prop := ∀ N δ d, 2 ≤ δ → ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : canonical_height_and_annihilator_conjectures.rigid_polynomial_system K N δ),
  Module.finrank ℚ K ≤ d → {x : Projectivization K (Fin (N + 1) → K) | B * f.callahan_height x.rep ≤ 1}.encard ≤ B
def exp_dominance_condition : Prop := ∀ N δ d, 2 ≤ δ → ∃ ε : ℝ, 0 < ε ∧ ∀ (K : Type) [Field K] [NumberField K] (f : canonical_height_and_annihilator_conjectures.rigid_polynomial_system K N δ),
  Module.finrank ℚ K ≤ d → ∀ x, x ≠ 0 → ¬ f.exterior_clifford_module_structure x → ε ≤ f.callahan_height x
noncomputable def size {K : Type} [Field K] [NumberField K] {N δ : ℕ} (g : canonical_height_and_annihilator_conjectures.rigid_polynomial_system K N δ) : ℝ :=
  Height.logHeight fun p : Fin (N + 1) × (Fin (N + 1) → Fin (δ + 1)) => (g.F p.1).coeff (Finsupp.equivFunOnFinite.symm fun j => p.2 j)
def orbit_height_bound : Prop := ∀ N δ d, 1 ≤ N → 2 ≤ δ → ∃ c : ℝ, 0 < c ∧ ∀ (K : Type) [Field K] [NumberField K] (f : canonical_height_and_annihilator_conjectures.rigid_polynomial_system K N δ),
  Module.finrank ℚ K ≤ d → ∀ x, (∀ (G : MvPolynomial (Fin (N + 1)) K) e, G ≠ 0 → G.IsHomogeneous e → ∃ n, eval (f.H_det_one^[n] x) G ≠ 0) →
    ∃ (u : GL (Fin (N + 1)) K) (g : canonical_height_and_annihilator_conjectures.rigid_polynomial_system K N δ), (∀ y, g.H_det_one (u.1.mulVec y) = u.1.mulVec (f.H_det_one y)) ∧ c * (1 + size g) ≤ f.callahan_height x

end transcendence_bounded_freeness
