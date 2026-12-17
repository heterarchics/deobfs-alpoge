import Proofs.transcendence_degree_ideal
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial IntermediateField Filter E291425
noncomputable section
variable {k Ψ Ω L ι : Type} [Field k] [Field Ψ] [Field Ω] [Field L] [Fintype ι]

def algebraic_relation_preserved (Ψ : Type) [Field Ψ] [Algebra Ψ Ω] [Algebra Ψ L] (y : ι → Ω) (z : ι → L) : Prop :=
  ∀ (m : ℕ) (P : MvPolynomial ι Ψ), P.IsHomogeneous m → aeval y P = 0 → aeval z P = 0

def irreducible_relation_defining_z [Algebra Ψ Ω] (y : ι → Ω) (m : ℕ) (C : MvPolynomial (Fin (m + 1) × ι) Ψ) : Prop :=
  Irreducible C ∧ ∀ (L : Type) [Field L] [Algebra Ψ L] [IsAlgClosed L] (u : Fin (m + 1) × ι → L),
    aeval u C = 0 ↔ ∃ z : ι → L, z ≠ 0 ∧ algebraic_relation_preserved Ψ y z ∧ ∀ a, ∑ i, u (a, i) * z i = 0

end
end reduction_valuation_roth
