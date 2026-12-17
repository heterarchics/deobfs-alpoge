module
public import Proofs.diophantine_height_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.pls_height_bound_system
open elimination_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence
open Fintype (card)

def height_bound_property_pls_height_bound_system (S : System) (lead : S.B → S.σ) (d : ℕ) (ε : ℝ) (e : ℕ) (C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.valid_induction_hypothesis x v → S.is_normalized_x lead x → S.bounded_algebraic_dependence e x ∨ logHeight (S.tangent_determinant v) ≤ bounded_height_framework.V.pls_height_bound_system.rhs S ε C x

def uniform_height_bound_pls_height_bound_system (G : ℕ → ℕ) : Prop :=
  ∀ (S : System) (lead : S.B → S.σ) (n d : ℕ), S.lead_is_section lead → card (S.σ ⊕ S.ν) ≤ n → (∀ i, MainHypothesis S.β n (S.ρ i)) →
    height_bound_property_pls_height_bound_system S lead d (1 / (n + 1)) (G (n + d)) (G (n + d))

def iterated_ninety_nine_cubed (G : ℕ → ℕ) : ℕ → ℕ := G^[99 ^ 3]

def shifted_iterated_bound (G : ℕ → ℕ) (d n : ℕ) : ℕ := iterated_ninety_nine_cubed G (n + d)

end bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.pls_height_bound_system
