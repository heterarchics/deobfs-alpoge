import Mathlib
import Proofs.analytic_ode_continuation

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

private lemma matrix_mul_zero_identity_block {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    M * fromRows (0 : Matrix n n ℂ) (1 : Matrix n n ℂ) = fromRows M.toBlocks₁₂ M.toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [fromBlocks_mul_fromRows]
  simp

private lemma fderiv_zero_implies_sym_zero {g : ℕ} {d : Type} [Fintype d] {σ : (d → ℂ) → upper_triangle_function g} {w z : d → ℂ}
    (hσ : AnalyticAt ℂ σ w) (hz : fderiv ℂ σ w z = 0) :
    matrix_fderiv ℂ (fun y => sym (σ y)) w z = 0 := by
  have hcomp : ∀ p : finset_inr_univ g, fderiv ℂ (fun y => σ y p) w z = 0 := by
    intro p
    have hp := (hasFDerivAt_pi'.1 hσ.differentiableAt.hasFDerivAt) p
    rw [hp.fderiv]
    simp [hz]
  ext i j
  by_cases h : i ≤ j
  · simpa [matrix_fderiv, sym, h] using hcomp ⟨(i, j), h⟩
  · simpa [matrix_fderiv, sym, h] using hcomp ⟨(j, i), le_of_not_ge h⟩

theorem derivative_vanishing_hypothesis_main_result : hypothesis_for_derivative_vanishing := by
  intro hU g d _ block_map σ w z hgm hσ hB det_bound_divisibility hz
  set G := block_map w with hG
  set S := sym (σ w) with hS
  set polynomial_evaluation_pairing := matrix_fderiv ℂ block_map w z with d_hyp
  have hB0 : G.toBlocks₁₂ = S * G.toBlocks₂₂ := hB.self_of_nhds
  have sym_analytic : matrix_analytic_on ℂ (fun y => sym (σ y)) {w} := by
    intro i j x hx
    rw [Set.mem_singleton_iff.1 hx]
    have hp : ∀ p : finset_inr_univ g, AnalyticAt ℂ (fun y => σ y p) w := analyticAt_pi_iff.1 hσ
    by_cases h : i ≤ j
    · simpa [sym, h] using hp ⟨(i, j), h⟩
    · simpa [sym, h] using hp ⟨(j, i), le_of_not_ge h⟩
  have h_analytic_blocks : matrix_analytic_on ℂ (fun y => (block_map y).toBlocks₂₂) {w} := fun i j => hgm (Sum.inr i) (Sum.inr j)
  have H_product_rule := ((hU ℂ (d → ℂ) {w}).1 (Fin g) (Fin g) (Fin g) _ _ sym_analytic h_analytic_blocks).2 w rfl z
  have d_le_b : polynomial_evaluation_pairing.toBlocks₁₂ = S * polynomial_evaluation_pairing.toBlocks₂₂ := by
    have jacobian_eq_2 : matrix_fderiv ℂ (fun y => (block_map y).toBlocks₁₂) w z =
        matrix_fderiv ℂ (fun y => sym (σ y) * (block_map y).toBlocks₂₂) w z := by
      ext i j
      simp only [matrix_fderiv, of_apply]
      rw [Filter.EventuallyEq.fderiv_eq (hB.mono fun y hy => congrFun (congrFun hy i) j)]
    rw [H_product_rule, fderiv_zero_implies_sym_zero hσ hz, Matrix.zero_mul, zero_add] at jacobian_eq_2
    have h12 : polynomial_evaluation_pairing.toBlocks₁₂ = matrix_fderiv ℂ (fun y => (block_map y).toBlocks₁₂) w z := by ext i j; rfl
    have blocks_eq : polynomial_evaluation_pairing.toBlocks₂₂ = matrix_fderiv ℂ (fun y => (block_map y).toBlocks₂₂) w z := by ext i j; rfl
    rw [h12, blocks_eq, jacobian_eq_2]
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.2 det_bound_divisibility
  have hcol : G⁻¹ * fromRows S (1 : valuation_ring_structure g) * G.toBlocks₂₂ = fromRows (0 : valuation_ring_structure g) (1 : valuation_ring_structure g) := by
    have height_bound_bilinear : fromRows S (1 : valuation_ring_structure g) * G.toBlocks₂₂ = G * fromRows (0 : valuation_ring_structure g) (1 : valuation_ring_structure g) := by
      rw [matrix_mul_zero_identity_block, fromRows_mul, one_mul, hB0]
    rw [Matrix.mul_assoc, height_bound_bilinear, ← Matrix.mul_assoc, nonsing_inv_mul _ hunit, Matrix.one_mul]
  have hleft : (fromCols (0 : valuation_ring_structure g) (1 : valuation_ring_structure g) * G⁻¹ * fromRows S (1 : valuation_ring_structure g)) * G.toBlocks₂₂ = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc G⁻¹, hcol, fromCols_mul_fromRows]
    simp
  have hright : G.toBlocks₂₂ * (fromCols (0 : valuation_ring_structure g) (1 : valuation_ring_structure g) * G⁻¹ * fromRows S (1 : valuation_ring_structure g)) = 1 :=
    mul_eq_one_comm.1 hleft
  have h_forall_b_y : ev S (polynomial_evaluation_pairing * G⁻¹) * G.toBlocks₂₂ = 0 := by
    simp only [ev]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc G⁻¹, hcol,
      matrix_mul_zero_identity_block, fromCols_mul_fromRows, d_le_b]
    simp
  calc ev S (polynomial_evaluation_pairing * G⁻¹) = ev S (polynomial_evaluation_pairing * G⁻¹) * (G.toBlocks₂₂ *
        (fromCols (0 : valuation_ring_structure g) (1 : valuation_ring_structure g) * G⁻¹ * fromRows S (1 : valuation_ring_structure g))) := by rw [hright, Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc, h_forall_b_y, Matrix.zero_mul]

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
