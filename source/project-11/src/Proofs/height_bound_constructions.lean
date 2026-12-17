import Proofs.specialization_degree_bounds

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
open bounded_height_framework MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding witt_vector_height_assembly.step_finite_decomposition witt_vector_height_assembly.hensel_lift_transcendence
open Fintype (card)

def rational_function_split : Prop := polynomial_l1_norm_height →
    ∀ (g e : ℕ) (τ Ψ K : Type) [Fintype Ψ] [Field K] (w : τ → K)
  (q : Ψ → K) (P Q : MvPolynomial (τ ⊕ Ψ) ℤ), (∀ f, bounded_rational_expression e w (q f)) → main_estimates_and_descent g P →
      main_estimates_and_descent g Q →
  aeval (Sum.elim w q) Q ≠ 0 →
    bounded_rational_expression (2 * (g + 1) * (card Ψ * e + 1)) w (aeval (Sum.elim w q) P / aeval (Sum.elim w q) Q)

def denominator_clearing_height : Prop := polynomial_l1_norm_height →
    ∀ (g e : ℕ) (τ Ψ K S : Type) [Fintype Ψ] [Field K] [CommRing S]
  (y : τ → K) (w : τ → S) (num den : Ψ → MvPolynomial τ ℤ) (q : Ψ → K) (q' : Ψ → S),
  (∀ f, main_estimates_and_descent e (num f) ∧ main_estimates_and_descent e (den f)) →
      (∀ f, aeval y (den f) ≠ 0 ∧ aeval y (den f) * q f = aeval y (num f)) →
  (∀ f, IsUnit (aeval w (den f)) ∧ aeval w (den f) * q' f = aeval w (num f)) →
  algebraic_specialization_preservation (2 * (g + 1) * (card Ψ * e + 1)) y w → algebraic_specialization_preservation g (Sum.elim y q) (Sum.elim w q')

def cramer_rule_determinant : Prop := polynomial_l1_norm_height → ∀ (g : ℕ) (ι τ K : Type) [Fintype ι] [DecidableEq ι] [Field K]
    (w : τ → K)
  (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (y : ι → K),
      (∀ i j, main_estimates_and_descent g (M i j)) →
  (∀ i, main_estimates_and_descent g (b i)) → (∀ u : ι → K, (∀ i, ∑ j, aeval w (M i j) * u j = 0) → u = 0) →
  (∀ i, ∑ j, aeval w (M i j) * y j = aeval w (b i)) → ∀ j,
      bounded_rational_expression ((card ι + 1) * (g + card ι + 1)) w (y j)

def cubic_lower_bound : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : system_data σ r)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ), 𝓛.size_parameter_class g →
      𝓛.good_point_structure_auxiliary_data_good_points x V A →
  ∀ l, (∀ i, bounded_rational_expression (aux_bound_ng (card σ + r) g) (Sum.elim 𝓛.c x) (V i l)) ∧
    ∀ k, bounded_rational_expression (aux_bound_ng (card σ + r) g) (Sum.elim 𝓛.c x) (A k l)

def kappa_map_commutes : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ)
    (κ : reduction_problem_data σ s s' r)
  (S S' : Type) [CommRing S] [CommRing S'] (f : S →+* S') (z : matrix_data_bundle (σ ⊕ Fin r) s s' r' S),
  (∀ i, κ.reduction_leading_minor (z.map f) i = f (κ.reduction_leading_minor z i)) ∧ κ.sieve_main_bound (z.map f) = f (κ.sieve_main_bound z) ∧
    (∀ i, κ.indicator_map (z.map f) i = Prod.map f (Prod.map f id) (κ.indicator_map z i)) ∧
    κ.power_param (z.map f) D W l' = Prod.map f (Prod.map f id) (κ.power_param z D W l')

def polynomial_height_bound : Prop := polynomial_l1_norm_height → ∀ (σ : Type) [Fintype σ] [DecidableEq σ]
    (s s' r r' D W l' : ℕ)
  (κ : reduction_problem_data σ s s' r), s' ≤ card σ → κ.bounded_error_term W →
  let z := mv_polynomial_generators (σ ⊕ Fin r) s s' r'
  let b := aux_bound_nwdl (card σ + r) W D l'
  (∀ i, main_estimates_and_descent b (κ.reduction_leading_minor z i)) ∧ main_estimates_and_descent b (κ.sieve_main_bound z) ∧
    (∀ i, main_estimates_and_descent b (κ.indicator_map z i).1 ∧ main_estimates_and_descent b (κ.indicator_map z i).2.1) ∧
    main_estimates_and_descent b (κ.power_param z D W l').1 ∧ main_estimates_and_descent b (κ.power_param z D W l').2.1

def problem_data_encoding : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ),
  {κ : reduction_problem_data σ s s' r | κ.bounded_error_term W}.Finite ∧
    Set.ncard {κ : reduction_problem_data σ s s' r | κ.bounded_error_term W} ≤ degree_bound_formula_height_bound_main_4 (card σ + r) s' W

def matrix_sum_elim : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ)
    (A : Matrix (Fin s') σ ℚ)
  (ν : Matrix (Fin r') σ ℚ), (∀ z : σ → ℚ, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j =>
      Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0

def jacobian_degree_bound : Prop := polynomial_l1_norm_height → cramer_rule_determinant → cubic_lower_bound

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
