import Proofs.root_height_bounds_3

namespace bounded_height_framework.polynomial_height_bounds_4
open NumberField Polynomial
section
variable {F : Type} [Field F]
structure complex_structure_matrix (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))
noncomputable def lift_zmod_equidistribution_approximation (G H : (MvPolynomial (Fin 2) F)[X]) : MvPolynomial (Fin 2) F :=
  Algebra.norm (MvPolynomial (Fin 2) F) (AdjoinRoot.mk G H)
noncomputable def dvd_map (i : Fin 2) (G : (MvPolynomial (Fin 2) F)[X]) : (MvPolynomial (Fin 2) F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))
noncomputable def weighted_derivative_combination (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F) :=
  C (MvPolynomial.C α) * dvd_map 0 G + C (MvPolynomial.C β) * dvd_map 1 G + C lm * derivative G
structure matrix_step_function_data_structure (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : complex_structure_matrix a N G
  lam : lm.IsHomogeneous (a - 1)
  divisor_x_is_variable : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : MvPolynomial (Fin 2) F, h ∣ lift_zmod_equidistribution_approximation G (derivative G) → h ∣ lift_zmod_equidistribution_approximation G (weighted_derivative_combination G α β lm) →
    h.totalDegree + 2 * N < a * N * (N - 1)
variable [NumberField F]
noncomputable def height_of_mv_polynomial (P : MvPolynomial (Fin 2) F) : ℝ := ∑ m ∈ P.support, diophantine_approximation_height_bounds.ht (P.coeff m)
noncomputable def polynomial_in_X_height (G : (MvPolynomial (Fin 2) F)[X]) : ℝ := ∑ i ∈ G.support, height_of_mv_polynomial (G.coeff i)
end
def prop_pmt_transfer_estimate (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F), matrix_step_function_data_structure a N G α β lm →
  ∀ s t : F, eval₂ (MvPolynomial.eval ![1, t]) s G = 0 →
    diophantine_approximation_height_bounds.ht t ≤ A * (1 + polynomial_in_X_height G + diophantine_approximation_height_bounds.ht α + diophantine_approximation_height_bounds.ht β + height_of_mv_polynomial lm + Real.log |(discr F : ℝ)|)
def height_bound_exists_polynomial_height_bounds_5 : Prop := ∀ a N d : ℕ, ∃ A : ℝ, prop_pmt_transfer_estimate a N d A
def height_bound_effective : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ a N d, prop_pmt_transfer_estimate a N d (A (a, N, d))

theorem height_bound_unfold {a N d : ℕ} {A : ℝ} (h : bounded_height_framework.D.prop_pmt_transfer_estimate a N d A) : prop_pmt_transfer_estimate a N d A := by
  intro F _ _ hd G α β lm hD s t hst
  exact h F hd G α β lm ⟨hD.a1, hD.N2, ⟨hD.form.monic, hD.form.deg, hD.form.hom⟩, hD.lam, hD.divisor_x_is_variable, hD.R⟩ s t hst

theorem height_bound_from_main (h : bounded_height_framework.D.existence_of_root_height_bound) : height_bound_exists_polynomial_height_bounds_5 := fun a N d => (h a N d).imp fun _ => height_bound_unfold

theorem computable_root_height_bound_implies_effective (h : bounded_height_framework.D.computable_root_height_bound) : height_bound_effective := by
  obtain ⟨A, hA, hc⟩ := h
  exact ⟨fun q => A q.1 q.2.1 q.2.2, hA, fun a N d => height_bound_unfold (hc a N d)⟩

end bounded_height_framework.polynomial_height_bounds_4
