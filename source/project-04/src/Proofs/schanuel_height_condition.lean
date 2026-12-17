import Proofs.transcendence_height_bounds_4

namespace bounded_height_framework.algebraic_independence_derivations

open MvPolynomial NumberField Module Height V.extended_scheme_height_properties V.algebraic_independence_bounding transcendence_height_bounds

def schanuel_height_condition (G : ℕ → ℕ) : Prop := ∀ (g t M N : ℕ) (π : Fin (N + 1) → Fin (M + 1)) (L : Type) [Field L] [CharZero L]
  (Y : Fin (M + 1) → L) (F : Type) [Field F] [NumberField F] (j : F →+* L) (y : Fin (N + 1) → F), M ≤ g → N ≤ g →
  t ≤ g → π 0 = 0 → Y 0 = 1 → j ∘ y = Y ∘ π →
  (∀ (K : Type) [Field K] [CharZero K] (Z : Fin (M + 1) → K), val_in_adjoin Z Y →
    (∀ P, main_estimates_and_descent g P → aeval Y P = 0 → aeval Z P = 0) → ∀ (X : transcendence_data_transcendence_height_bounds_2 N) (ι : X.K →+* K), ι ∘ X.x = Z ∘ π → t ≤ X.n →
      satisfies_global_condition ℚ X.K X.n) →
  (∀ c : Fin t → Fin (N + 1), bounded_algebraic_dependence (G g) (y ∘ c)) ∨
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def sign_type_decomposition_exists_sign_decomposition_obstruction : Prop := schanuel_height_condition fun g => ack 21 (g + 5)

end bounded_height_framework.algebraic_independence_derivations
