module
public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open MvPolynomial

def coefficient_norm_option_reindexing : Prop := ∀ {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (a : K),
  (bounded_dependence_with_constant g y a → bounded_dependence_with_constant g y (-a) ∧ bounded_dependence_with_constant (2 * g) y a⁻¹) ∧ (∀ i, bounded_dependence_with_constant 1 y (y i)) ∧
    ∀ m : ℤ, m.natAbs ≤ 2 ^ g → bounded_dependence_with_constant (g + 1) y (m : K)

def algebraic_element_minimal_polynomial_bounded_complexity_framework : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (a : E.K), bounded_dependence_with_constant g E.y a →
  ∃ (c : MvPolynomial E.τ ℤ) (W : Polynomial (MvPolynomial E.τ ℤ)), bounded_height_number_field_structure g c ∧ aeval E.y c ≠ 0 ∧ W.Monic ∧
    poly_of_mv_poly_bounded_bounded_model_framework (g * g) W ∧ W.eval₂ (aeval E.y).toRingHom (aeval E.y c * a) = 0

def charpoly_degree_bound_bounded_complexity_framework : Prop := ∀ {τ ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (MvPolynomial τ ℤ)) (s : ℕ),
  (∀ i j, bounded_height_number_field_structure s (M i j)) → poly_of_mv_poly_bounded_bounded_model_framework ((Fintype.card ι + s + 1) ^ 2) M.charpoly

def algebraic_sum_product_matrix : Prop := ∀ {τ K : Type} [Field K] (y : τ → K) (n : ℕ) (V W : Polynomial (MvPolynomial τ ℤ))
  (α β : K), V.Monic → W.Monic → poly_of_mv_poly_bounded_bounded_model_framework n V → poly_of_mv_poly_bounded_bounded_model_framework n W → V.eval₂ (aeval y).toRingHom α = 0 →
    W.eval₂ (aeval y).toRingHom β = 0 → ∃ (N : ℕ) (S P : Matrix (Fin N) (Fin N) (MvPolynomial τ ℤ)), N ≤ n ^ 2 ∧
      (∀ i j, bounded_height_number_field_structure (2 * n) (S i j) ∧ bounded_height_number_field_structure (2 * n) (P i j)) ∧
      S.charpoly.eval₂ (aeval y).toRingHom (α + β) = 0 ∧ P.charpoly.eval₂ (aeval y).toRingHom (α * β) = 0

def algebraic_division_closure : Prop := ∀ {τ K : Type} [Field K] (y : τ → K) (s : ℕ) (c : MvPolynomial τ ℤ)
  (W : Polynomial (MvPolynomial τ ℤ)) (x : K), bounded_height_number_field_structure s c → aeval y c ≠ 0 → W.Monic → poly_of_mv_poly_bounded_bounded_model_framework s W →
    W.eval₂ (aeval y).toRingHom (aeval y c * x) = 0 → bounded_dependence_with_constant ((s + 2) ^ 2) y x

def main_theorem_hypotheses_implication_bounded_complexity_framework_2 : Prop :=
  coefficient_norm_option_reindexing → algebraic_element_minimal_polynomial_bounded_complexity_framework → charpoly_degree_bound_bounded_complexity_framework → algebraic_sum_product_matrix → algebraic_division_closure → lift_preserves_bounded_complexity_framework

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
