import Proofs.transcendence_height_bounds_4
import Proofs.gram_determinant_potential

noncomputable section

namespace bounded_height_framework.transcendence_height_bounds_2

open MvPolynomial NumberField Module Height IsDedekindDomain Filter V.algebraic_independence_bounding transcendence_height_bounds main_multivariable_approximation

variable {M r s : ℕ}

def multiplicity_limsup (X : transcendence_data_transcendence_height_bounds_2 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) : ENNReal :=
  limsup (fun m : ℕ => X.n.factorial * (Module.rank ℚ (Submodule.span ℚ {f | X.bounded_degree_polynomial_family B m 0 f})).toENat /
    (m : ENNReal) ^ X.n) atTop

def height_bound_algebraic_independence {N : ℕ} (S : Set (complex_vector_main_multivariable_approximation N)) (c : ℝ) : Prop := ∀ f : ℂ → complex_vector_main_multivariable_approximation N, DifferentiableOn ℂ f (Metric.ball 0 1) →
  (∀ z ∈ Metric.ball (0 : ℂ) 1, f z ∈ S) → normalized_schur_complement (f 0) (deriv f 0) ≤ c

def extend_eval_to_K {R : Type} [CommRing R] (θ : R) (y : Fin (M + 1) → R) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) : R :=
  aeval (fun o : Option (Fin (M + 1)) => o.elim θ y) P

def separated_uniform_bound (g e : ℕ) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) : Prop :=
  P.IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) e ∧ main_estimates_and_descent g P

def span_set {R : Type} [CommRing R] (θ : R) (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ)
    (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) : Set (Fin (M + 1) → R) :=
  {y | y ≠ 0 ∧ (∀ i, extend_eval_to_K θ y (E i) = 0) ∧ ∃ j, extend_eval_to_K θ y (B j) ≠ 0}

def boundary_data {F : Type} [Field F] [NumberField F] (θ : F) (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ)
    (e : Fin r → ℕ) (y : Fin (M + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ j, ∃ b, v.valuation F (extend_eval_to_K θ y (B j)) < v.valuation F (y b) ^ e j),
    Real.log (Ideal.absNorm v.asIdeal)

variable (G : ℕ → ℕ)

def multiplicity_one_height_bound : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ), bounded_degree_polynomial_system g B e ![] →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    (∀ X : transcendence_data_transcendence_height_bounds_2 M, 0 < X.n → val_in_adjoin X.x y → (∀ ρ, main_estimates_and_descent g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) →
      1 ≤ g * multiplicity_limsup X B) →
    logHeight y ≤ G (g + finrank ℚ F) * (1 + fiber_card B e y + Real.log |(discr F : ℝ)|)

def multiplicity_general_height_bound : Prop := ∀ (g M r s : ℕ) (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ) (a : Fin s → ℕ)
  (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (e : Fin r → ℕ), M + r ≤ g → (∀ i, separated_uniform_bound g (a i) (E i)) →
  (∀ j, separated_uniform_bound g (e j) (B j)) → ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (θ : 𝓞 F),
    bounded_algebraic_dependence g ![(θ : F)] → height_bound_algebraic_independence (span_set (σ θ) E B) g → ∀ y ∈ span_set (θ : F) E B,
      logHeight y ≤ G (g + finrank ℚ F) * (1 + boundary_data (θ : F) B e y + Real.log |(discr F : ℝ)|)

def equal_sums_powers_main : Prop := Computable (iterated_99_composition^[2] const) ∧ multiplicity_one_height_bound (iterated_99_composition^[2] const) ∧ multiplicity_general_height_bound (iterated_99_composition^[2] const)

end bounded_height_framework.transcendence_height_bounds_2
