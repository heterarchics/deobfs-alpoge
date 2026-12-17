module
public import Proofs.prime_height_bound_curve

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds NumberField Real Module
open scoped MatrixGroups Classical

def galois_rep_full_surjectivity {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e, full_p_torsion_embedding W p e ∧ ∀ g : GL (Fin 2) (ZMod p), ∃ σ, ∀ v,
    galois_action_on_weierstrass_points W σ (e v) = e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

def explicit_bound_formula_valuation_height_bounds_5_2 (c γ d A D : ℕ) : ℕ :=
  tower_exponent_bound_valuation_height_bounds_5_2 + 120 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
    c * (2 * (d + 100 * A * (2 + Nat.log 2 D))) ^ γ

def effective_bound_property (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → cm_by_integer_multiplication W →
    p.Prime → B (finrank ℚ F) (discr F).natAbs < p → ¬ (p : ℤ) ∣ discr F → galois_rep_full_surjectivity W p

def rational_effective_bound_property (B : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (p : ℕ), W.Δ ≠ 0 → cm_by_integer_multiplication W → p.Prime → B < p → galois_rep_full_surjectivity W p

def large_prime_surjectivity_implies_full : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 20 ≤ p →
    ¬ (p : ℤ) ∣ discr F → galois_equivariant_torsion_embedding W p → galois_rep_full_surjectivity W p

def galois_action_modular_decomposition : Prop := weierstrass_points_galois_action → modular_character_sum → rep_mod_p_satisfies_condition → elliptic_curve_height_bound_valuation_height_bounds_5_4 → large_prime_surjectivity_implies_full

def effective_bound_from_hypotheses : Prop :=
  explicit_prime_bound_statement → large_prime_surjectivity_implies_full → ∀ (c γ : ℕ) (A : ℕ → ℕ), prime_polynomial_bound_statement c γ →
    (∀ d, extended_graph_type d (1 / 100) (A d)) → effective_bound_property (fun d D => explicit_bound_formula_valuation_height_bounds_5_2 c γ d (A d) D) ∧
      rational_effective_bound_property (explicit_bound_formula_valuation_height_bounds_5_2 c γ 1 (A 1) 1)

def non_cm_and_nonzero_discriminant_valuation_height_bounds_5_2 : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    ¬ IsIntegral ℤ (j_invariant_variant W) → cm_by_integer_multiplication W) ∧ ¬ cm_by_integer_multiplication (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ)

end valuation_height_bounds_4
