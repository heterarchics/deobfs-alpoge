import Proofs.computable_bound_functions

noncomputable section

namespace multivariate_polynomial_homogeneous.heights_valuations_kahler.height_bound_for_adjoined_roots

open NumberField Polynomial

section
variable {F : Type} [Field F]

structure monic_homogeneous_polynomial (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

noncomputable def norm_of_adjoin_root (G H : (MvPolynomial (Fin 2) F)[X]) : MvPolynomial (Fin 2) F :=
  Algebra.norm (MvPolynomial (Fin 2) F) (AdjoinRoot.mk G H)

noncomputable def partial_derivative_polynomial_height_bound_for_adjoined_roots (i : Fin 2) (G : (MvPolynomial (Fin 2) F)[X]) :
    (MvPolynomial (Fin 2) F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

noncomputable def linear_combination_derivatives_height_bound_for_adjoined_roots (G : (MvPolynomial (Fin 2) F)[X]) (α β : F)
    (lm : MvPolynomial (Fin 2) F) :=
  C (MvPolynomial.C α) * partial_derivative_polynomial_height_bound_for_adjoined_roots 0 G + C (MvPolynomial.C β) * partial_derivative_polynomial_height_bound_for_adjoined_roots 1 G +
    C lm * derivative G

structure good_polynomial_conditions_height_bound_for_adjoined_roots (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) (α β : F)
    (lm : MvPolynomial (Fin 2) F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : monic_homogeneous_polynomial a N G
  lam : lm.IsHomogeneous (a - 1)
  irreducible_of_monic_mod_maximal : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : MvPolynomial (Fin 2) F, h ∣ norm_of_adjoin_root G (derivative G) →
    h ∣ norm_of_adjoin_root G (linear_combination_derivatives_height_bound_for_adjoined_roots G α β lm) → h.totalDegree + 2 * N < a * N * (N - 1)

end

section
variable {F : Type} [Field F]
variable [NumberField F]

noncomputable def sum_coeff_heights (P : MvPolynomial (Fin 2) F) : ℝ :=
  ∑ m ∈ P.support, diophantine_approximation_height_bounds.ht (P.coeff m)

noncomputable def sum_coeff_poly_heights (G : (MvPolynomial (Fin 2) F)[X]) : ℝ :=
  ∑ i ∈ G.support, sum_coeff_heights (G.coeff i)

end

section

def height_bound_property_height_bound_for_adjoined_roots (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F),
    good_polynomial_conditions_height_bound_for_adjoined_roots a N G α β lm →
  ∀ s t : F, eval₂ (MvPolynomial.eval ![1, t]) s G = 0 →
    diophantine_approximation_height_bounds.ht t ≤ A * (1 + sum_coeff_poly_heights G + diophantine_approximation_height_bounds.ht α + diophantine_approximation_height_bounds.ht β + sum_coeff_heights lm +
      Real.log |(discr F : ℝ)|)

def height_conjectures_and_cross_ratio : Prop := ∀ a N d : ℕ, ∃ A : ℝ, height_bound_property_height_bound_for_adjoined_roots a N d A

def computable_height_bound_height_bound_for_adjoined_roots : Prop :=
  ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ a N d, height_bound_property_height_bound_for_adjoined_roots a N d (A (a, N, d))

theorem height_bound_from_assumption {a N d : ℕ} {A : ℝ} (h : bounded_height_framework.D.eisenstein_implication_chain_e a N d A) : height_bound_property_height_bound_for_adjoined_roots a N d A :=
  fun F _ _ hd G α β lm hD ↦
    h F hd G α β lm
      ⟨hD.a1, hD.N2, ⟨hD.form.monic, hD.form.deg, hD.form.hom⟩, hD.lam, hD.irreducible_of_monic_mod_maximal, hD.R⟩

theorem existence_from_assumption (h : bounded_height_framework.D.existence_of_root_height_bound) : height_conjectures_and_cross_ratio :=
  fun a N d ↦ (h a N d).imp fun _ ↦ height_bound_from_assumption

theorem computable_from_assumption (h : bounded_height_framework.D.computable_root_height_bound) : computable_height_bound_height_bound_for_adjoined_roots :=
  let ⟨A, hA, hc⟩ := h
  ⟨fun q ↦ A q.1 q.2.1 q.2.2, hA, fun a N d ↦ height_bound_from_assumption (hc a N d)⟩

end

theorem existence_of_height_bound_unconditional : height_conjectures_and_cross_ratio :=
  existence_from_assumption root_height_bound_exists_root_height_bound_homogenization_3

theorem computable_height_bound_unconditional : computable_height_bound_height_bound_for_adjoined_roots :=
  computable_from_assumption root_height_bound_exists_root_height_bound_homogenization_2

end multivariate_polynomial_homogeneous.heights_valuations_kahler.height_bound_for_adjoined_roots
