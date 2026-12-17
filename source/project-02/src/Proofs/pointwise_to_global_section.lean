module
public import Proofs.bounded_poly_approximation_mono

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.V.algebraic_independence_bounding NumberField Polynomial valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

private theorem opaque_private_theorem : good_function_structure_probabilistic_independence_bounds fun b => (b + 2) ^ (b + 2) :=
  ⟨fun _ _ hab => (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)),
    fun _ => le_rfl⟩

theorem pointwise_membership_implies_global {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)]
    [∀ o, NumberField (F o)] {H : Ω → ℝ} {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]
    {x y w : ∀ o, K o} {n : ℕ} (h : ∀ o, approximable_by_bounded_polys (F o) (H o) (x o) (y o) n (w o)) :
    w ∈ localized_ring_of_ratios F H x y := by
  choose P Q hP hQ kernel_nonzero hw using h
  obtain ⟨p, hp, -⟩ := fiberwise_size_bounds.basis_change_preserves_F opaque_private_theorem (i := 0) (b := n) P hP
  obtain ⟨q, hq, -⟩ := fiberwise_size_bounds.basis_change_preserves_F opaque_private_theorem (i := 0) (b := n) Q hQ
  refine ⟨p, q, fun o => ?_⟩
  rw [eval_ring_hom_formula_linear_recurrence_and_polynomial_bounds, eval_ring_hom_formula_linear_recurrence_and_polynomial_bounds, hp o, hq o]
  exact ⟨kernel_nonzero o, hw o⟩

theorem pointwise_condition_implies_global {g d c k n : ℕ} {Ω : Type} {X : Ω → geometric_setup_linear_recurrence_and_polynomial_bounds g d} {J : Ω → ℝ}
    {e : ∀ o, Fin (basis_count_formula g d) → (X o).K} {la : Fin 3 → Fin (basis_count_formula g d) → Fin (c + 1)}
    {t : ∀ o, (X o).K} (h : ∀ o, (X o).membership_with_approximation (J o) (e o) la k n (t o)) :
    bounded_section_structure X J e la k t :=
  ⟨fun o => (h o).mem, pointwise_membership_implies_global fun o => (h o).small⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
