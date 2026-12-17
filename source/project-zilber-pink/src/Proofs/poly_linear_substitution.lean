import Mathlib
import Proofs.analytic_matrix_cocycle
set_option autoImplicit false
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

noncomputable def mv_poly_linear_substitution {d : Type} (h : MvPolynomial d ℂ) (x y : d → ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)) h

theorem eval_line_segment_param {d : Type} (h : MvPolynomial d ℂ) (x y : d → ℂ) (t : ℂ) :
    (mv_poly_linear_substitution h x y).eval t = MvPolynomial.eval (x + t • (y - x)) h := by
  unfold mv_poly_linear_substitution
  rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  change MvPolynomial.eval (fun i => Polynomial.aeval t
    (Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i))) h = _
  congr 2
  funext i
  simp [mul_comm]

theorem nonvanishing_set_of_polynomial_is_connected : nonvanishing_set_connected_symmetric_matrix_foundation := by
  intro d _ h hh
  apply IsPathConnected.isConnected
  rw [isPathConnected_iff]
  refine ⟨?_, ?_⟩
  · by_contra kernel_nonzero
    apply hh
    apply MvPolynomial.funext
    intro w
    rw [map_zero]
    by_contra hw
    exact kernel_nonzero ⟨w, hw⟩
  · intro x hx y hy
    have hq : mv_poly_linear_substitution h x y ≠ 0 := by
      intro h0
      apply hx
      have h1 := eval_line_segment_param h x y 0
      rw [h0] at h1
      simpa using h1.symm
    have one_point_weighted_sum_probabilistic_independence_bounds : ({t : ℂ | (mv_poly_linear_substitution h x y).IsRoot t} : Set ℂ).Countable :=
      (Polynomial.finite_setOfPred_isRoot hq).countable
    have hrank : 1 < Module.rank ℝ ℂ := Complex.rank_real_complex ▸ Nat.one_lt_ofNat
    have hpc := one_point_weighted_sum_probabilistic_independence_bounds.isPathConnected_compl_of_one_lt_rank hrank
    have h0 : (0 : ℂ) ∈ ({t : ℂ | (mv_poly_linear_substitution h x y).IsRoot t} : Set ℂ)ᶜ := by
      simpa [Polynomial.IsRoot, eval_line_segment_param] using hx
    have h1 : (1 : ℂ) ∈ ({t : ℂ | (mv_poly_linear_substitution h x y).IsRoot t} : Set ℂ)ᶜ := by
      simpa [Polynomial.IsRoot, eval_line_segment_param] using hy
    have hj := hpc.joinedIn 0 h0 1 h1
    have hL : Continuous (fun t : ℂ => x + t • (y - x)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hj' := hj.map hL.continuousOn
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at hj'
    refine hj'.mono ?_
    rintro _ ⟨t, ht, rfl⟩
    show MvPolynomial.eval (x + t • (y - x)) h ≠ 0
    rw [← eval_line_segment_param]
    exact ht

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
