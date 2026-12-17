import Proofs.diophantine_valuation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures main_approximation_theorem Polynomial
open smooth_proper_integral_curve (lindelof_integral scheme_pullback_condition quadratic_extension_data sum_log_height_coefficients)
open scoped Classical

namespace algebraic_element_bivariate_polynomial

open scoped IntermediateField.algebraAdjoinAdjoin

theorem exists_nonzero_poly_vanishing_bivariate_polynomial_evaluation {F K : Type} [Field F] [Field K] [Algebra F K] (t a : K)
    (ha : IsAlgebraic F⟮t⟯ a) :
    ∃ G : MvPolynomial (Fin 2) F, G ≠ 0 ∧ MvPolynomial.aeval ![t, a] G = 0 := by
  by_contra h
  push Not at h
  have hind : AlgebraicIndependent F ![t, a] :=
    algebraicIndependent_iff.2 fun p hp => by
      by_contra hp0
      exact h p hp0 hp
  have pred_trace := hind.transcendental_adjoin (s := {0}) (i := 1) (by simp)
  have h0 : (![t, a] '' {(0 : Fin 2)}) = {t} := by simp
  rw [h0] at pred_trace
  exact pred_trace (by simpa using ha.restrictScalars (Algebra.adjoin F {t}))

end algebraic_element_bivariate_polynomial

theorem algebraic_element_bivariate_polynomial : prop_scheme_implies_diophantine_approximation_main_8_3 := by
  intro hS F _ _ C
  obtain ⟨t, ht, hfin⟩ := (hS.dedekind_valuation_local_props F C).1
  have : Algebra.IsAlgebraic F⟮t⟯ C.field := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨a, hTop⟩ := Field.exists_primitive_element F⟮t⟯ C.field
  obtain ⟨G, h_min_spec, w_analytic_at⟩ := algebraic_element_bivariate_polynomial.exists_nonzero_poly_vanishing_bivariate_polynomial_evaluation (F := F) t a
    (Algebra.IsAlgebraic.isAlgebraic a)
  refine ⟨G.totalDegree, ![t, a], G, ?_, h_min_spec, w_analytic_at, le_rfl⟩
  have hadj := adjoin_adjoin_left F {t} {a}
  rw [hTop, restrictScalars_top] at hadj
  have hr : Set.range ![t, a] = {t} ∪ {a} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_union, Set.mem_singleton_iff]
    constructor <;> rintro (h | h) <;> simp [h]
  rw [hr, ← hadj]

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3
