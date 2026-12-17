module
public import Proofs.modular_form_fourier

@[expose] public section

open valuation_height_bounds_3 diophantine_approximation_height_bounds Matrix Real Module

namespace modular_forms_core

def height_bound_statement_modular_forms_core : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) (P : dual_pair_separation) (φ : mat2_zmod_p p)
  (j : K), 37 ≤ p → ι j = modular_j_invariant_ratio P.τ → good_ordinary_point ι P.τ φ → squarefree_det_condition p P.τ → finrank ℚ K ≤ p →
  (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) ↔ is_g_invariant_measurable σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆) →
  normalized_log_discriminant_modular_forms_core K ≤ 10 ^ 50 * (finrank ℚ K / determinant_weight φ + exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / p ^ (1 / 80 : ℝ)) *
    (ht j + log p ^ 3 + binomial_poly_def p j) + 10 * log p ^ 2 * (1 + binomial_poly_def p j)

end modular_forms_core
