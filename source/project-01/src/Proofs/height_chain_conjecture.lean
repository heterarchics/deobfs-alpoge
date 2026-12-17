import Proofs.roth_theorem_height

set_option autoImplicit false

noncomputable section
namespace height_chain_conjectures
open IntermediateField reduction_valuation_roth E291425

def height_bound_main_conjecture_height_chain_conjectures : Prop := ∀ (Ω B : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [Fintype B] (n : ℕ) (D : Fin n → Derivation dual_algebraic_closure_Q Ω Ω)
  (y : Fin n → Ω) (u : B → Fin n → Ω), (∀ a b, D a (y b) = if a = b then 1 else 0) → (∀ β, normalized_jacobian_ratio D (u β) ≠ 0) →
  (∀ β i, IsAlgebraic (adjoin dual_algebraic_closure_Q (Set.range y)) (u β i)) → ∀ ε : ℝ, 0 < ε →
    (∀ β, normalized_jacobian_ratio D (u β) ∈ Subfield.closure (Set.range (eval_option_indexed y u))) ∧
    ∃ G : Finset Ω, (∀ g ∈ G, g ∈ Subfield.closure (Set.range (eval_option_indexed y u))) ∧ ∃ C : ℕ, ∀ (F : Type) [Field F]
      [NumberField F] (z : bounded_height_framework_2.V.pointed_stalk_hom Ω F), (∀ g ∈ G, g ∈ z.A) → ∀ a b,
        height_correction_sum (fun w => Real.log (hermitian_norm w)) (fun β => z.val (normalized_jacobian_ratio D (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * Height.logHeight (fun o => z.val (eval_option_indexed y u o)) +
            C * (Module.finrank ℚ F : ℝ) ^ (C + 1) * (1 + Real.log |(NumberField.discr F : ℝ)|)

end height_chain_conjectures
