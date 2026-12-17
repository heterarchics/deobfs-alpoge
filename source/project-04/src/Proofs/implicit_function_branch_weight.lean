import Proofs.subharmonic_viscosity

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation

variable {n : ℕ}

def ring_hom_from_pq (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : complex_vector_main_multivariable_approximation n × ℂ) : ℂ := S.eval₂ (MvPolynomial.eval p.1) p.2

structure implicit_function_data_main_multivariable_approximation (n : ℕ) where
  eqn : Polynomial (MvPolynomial (Fin n) ℂ)
  discriminant_bound_polynomial_coefficient_height_bounds : MvPolynomial (Fin n) ℂ
  monic : eqn.Monic
  degree_pos : 0 < eqn.natDegree
  period_pair_discriminant_nonzero : discriminant_bound_polynomial_coefficient_height_bounds ≠ 0
  bezout_identity_for_norm_derivative : ∃ a b, a * eqn + b * eqn.derivative = Polynomial.C discriminant_bound_polynomial_coefficient_height_bounds

namespace implicit_function_data_main_multivariable_approximation
variable (Z : implicit_function_data_main_multivariable_approximation n)

def cone_set : Set (complex_vector_main_multivariable_approximation n × ℂ) := {p | ring_hom_from_pq Z.eqn p = 0 ∧ MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0}

def local_section (U : Set (complex_vector_main_multivariable_approximation n)) (t : complex_vector_main_multivariable_approximation n → ℂ) : Prop :=
  IsOpen U ∧ DifferentiableOn ℂ t U ∧ ∀ ξ ∈ U, (ξ, t ξ) ∈ Z.cone_set

def compatible_with_branches (h : complex_vector_main_multivariable_approximation n × ℂ → ℂ) : Prop := ∀ U t, Z.local_section U t → DifferentiableOn ℂ (fun ξ => h (ξ, t ξ)) U

def distance_p1X_2L (a : ℕ) (ξ : complex_vector_main_multivariable_approximation n) : ℝ := (‖MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds‖ / (2 + squared_norm_sum_main_multivariable_approximation ξ) ^ a) ^ a

def admissible_weight_bounded_integrable (w : complex_vector_main_multivariable_approximation n × ℂ → ℝ) : Prop :=
  ∀ U t, Z.local_section U t → usc_locally_bounded_below U (fun ξ => w (ξ, t ξ)) ∧ viscosity_subsolution U fun ξ => w (ξ, t ξ)

def admissible_weight_local_bound (w : complex_vector_main_multivariable_approximation n × ℂ → ℝ) : Prop := ∀ U t, Z.local_section U t → usc_locally_bounded_below U (fun ξ => w (ξ, t ξ)) ∧
  ∀ y ∈ U, ∃ r > 0, ∃ c > 0, fully_nonlinear_subsolution (ball y r) c fun ξ => w (ξ, t ξ)

def uniform_bounded_integral_estimate (a : ℕ) (w : complex_vector_main_multivariable_approximation n × ℂ → ℝ) (h : complex_vector_main_multivariable_approximation n × ℂ → ℂ) : Prop := ∃ B : NNReal, ∀ U t, Z.local_section U t →
  top_val U (fun ξ => Z.distance_p1X_2L a ξ * ‖h (ξ, t ξ)‖ ^ 2) (fun ξ => w (ξ, t ξ)) ≤ B

def ratio_def {ι : Type} (S : ι → Polynomial (MvPolynomial (Fin n) ℂ)) (e : ℕ) (p : complex_vector_main_multivariable_approximation n × ℂ) : ι → ℂ :=
  fun i => ring_hom_from_pq (S i) p / MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e

end implicit_function_data_main_multivariable_approximation

def root_continuation_monodromy : Prop := ∀ (n N e : ℕ) (Z : implicit_function_data_main_multivariable_approximation n) (S : Fin N → Polynomial (MvPolynomial (Fin n) ℂ)),
  Z.cone_set.Nonempty ∧ (∀ p ∈ Z.cone_set, ∀ U t, Z.local_section U t → p.1 ∈ U → t p.1 = p.2 → ∀ᶠ q in 𝓝[Z.cone_set] p, t q.1 = q.2) ∧
  ∀ᶠ a : ℕ in atTop, ∀ p ∈ Z.cone_set, Z.distance_p1X_2L a p.1 ≤ 1 ∧ ‖p.2‖ ≤ (2 + squared_norm_sum_main_multivariable_approximation p.1) ^ a ∧ ∃ t, Z.local_section (ball p.1 (Z.distance_p1X_2L a p.1)) t ∧
    t p.1 = p.2 ∧ ∀ ξ ∈ ball p.1 (Z.distance_p1X_2L a p.1), ‖MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ≤ 2 * ‖MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ∧
      ‖Z.ratio_def S e (ξ, t ξ) - Z.ratio_def S e p‖ ≤ 1 / 2

def local_section_weighted_sum_bound : Prop := ∀ (n : ℕ) (Z : implicit_function_data_main_multivariable_approximation n), ∃ (Ω : Set (complex_vector_main_multivariable_approximation (n + 1))) (root : complex_vector_main_multivariable_approximation (n + 1) → ℂ) (a : ℕ),
  admissible_exhaustion Ω ∧ DifferentiableOn ℂ root Ω ∧ (∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.cone_set ∧ ‖q 0 - root q‖ ≤ 1) ∧
    ∀ p ∈ Z.cone_set, ∀ s : ℂ, ‖s - p.2‖ ^ 2 < Z.distance_p1X_2L a p.1 → Fin.cons s p.1 ∈ Ω ∧ root (Fin.cons s p.1) = p.2

def weight_function_comparison : Prop := ∀ (n : ℕ) (Z : implicit_function_data_main_multivariable_approximation n), ∃ a : ℕ, ∀ (U : Set (complex_vector_main_multivariable_approximation n)) (t : complex_vector_main_multivariable_approximation n → ℂ) (y₀ : complex_vector_main_multivariable_approximation n)
  (r : ℝ), Z.local_section U t → closedBall y₀ r ⊆ U → ∃ C : NNReal, ∀ (w : complex_vector_main_multivariable_approximation n × ℂ → ℝ) (l : ℝ) (g : complex_vector_main_multivariable_approximation n → ℂ),
    Z.admissible_weight_bounded_integrable w → 0 < l → compact_support_test_function (ball y₀ r) g → ∃ h, Z.compatible_with_branches h ∧
      Z.uniform_bounded_integral_estimate a (fun p => w p + l * Real.log (1 + squared_norm_sum_main_multivariable_approximation p.1)) h ∧
      ENNReal.ofReal l * top_val (ball y₀ r) (fun ξ => ‖g ξ - h (ξ, t ξ)‖ ^ 2)
          (fun ξ => w (ξ, t ξ) + l * Real.log (1 + squared_norm_sum_main_multivariable_approximation ξ)) ≤
        C * top_val (ball y₀ r) (fun ξ => squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative g ξ (pigeonhole_large_coordinate j))
          (fun ξ => w (ξ, t ξ) + l * Real.log (1 + squared_norm_sum_main_multivariable_approximation ξ))

def polynomial_divisibility_property_main_multivariable_approximation : Prop := ∀ (n : ℕ) (Z : implicit_function_data_main_multivariable_approximation n), ∃ e : ℕ, ∀ h, Z.compatible_with_branches h →
  (∃ (B : ℝ) (a : ℕ), ∀ p ∈ Z.cone_set, ‖h p‖ ≤ B * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ a) → ∃ S : Polynomial (MvPolynomial (Fin n) ℂ),
    S.natDegree < Z.eqn.natDegree ∧ ∀ p ∈ Z.cone_set, ring_hom_from_pq S p = MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e * h p

def linear_independence_property : Prop := ∀ (n : ℕ) (Z : implicit_function_data_main_multivariable_approximation n) (w : complex_vector_main_multivariable_approximation n × ℂ → ℝ), 0 < n → Z.admissible_weight_local_bound w → ∃ a : ℕ,
  ∀ C : NNReal, ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ᶠ m : ℕ in atTop, ∃ (k : ℕ) (h : Fin k → complex_vector_main_multivariable_approximation n × ℂ → ℂ), C * τ * m ^ n ≤ k ∧
    (∀ i, Z.compatible_with_branches (h i) ∧ Z.uniform_bounded_integral_estimate a (fun p => m * w p + τ * m * Real.log (1 + squared_norm_sum_main_multivariable_approximation p.1)) (h i)) ∧
      ∀ c : Fin k → ℂ, (∀ p ∈ Z.cone_set, ∑ i, c i * h i p = 0) → c = 0

def weighted_bound_with_powers : Prop := ∀ (n N e a : ℕ) (Z : implicit_function_data_main_multivariable_approximation n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ)),
  X 0 = Polynomial.C (Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e) → ∃ E E' : ℕ, ∀ (h : complex_vector_main_multivariable_approximation n × ℂ → ℂ) (w : complex_vector_main_multivariable_approximation n × ℂ → ℝ) (i j : ℕ) (A : ℝ),
    Z.compatible_with_branches h → Z.uniform_bounded_integral_estimate a w h →
    (∀ p ∈ Z.cone_set, w p ≤ A + j * Real.log (1 + squared_norm_sum_main_multivariable_approximation p.1) - i * Real.log (squared_norm_sum_main_multivariable_approximation (Z.ratio_def X e p))) → ∃ B : ℝ, ∀ p ∈ Z.cone_set,
      ‖MvPolynomial.eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ E * h p‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (Z.ratio_def X e p) ^ i ≤ B * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ (j + E')

def linear_independence_with_weighted_bound : Prop := ∀ (n N e b : ℕ) (Z : implicit_function_data_main_multivariable_approximation n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ))
  (w : complex_vector_main_multivariable_approximation n × ℂ → ℝ) (a A : ℝ), 0 < n → 0 ≤ a → X 0 = Polynomial.C (Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e) → Z.admissible_weight_local_bound w →
  (∀ p ∈ Z.cone_set, w p ≤ A + a * Real.log (1 + squared_norm_sum_main_multivariable_approximation p.1) - b * Real.log (squared_norm_sum_main_multivariable_approximation (Z.ratio_def X e p))) →
  ∀ C : NNReal, ∃ τ ∈ Ioc (0 : ℝ) 1, ∃ E : ℕ, ∀ᶠ m : ℕ in atTop,
    ∃ (k : ℕ) (S : Fin k → Polynomial (MvPolynomial (Fin n) ℂ)), C * τ * m ^ n ≤ k ∧ LinearIndependent ℂ S ∧
      ∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ p ∈ Z.cone_set,
        ‖ring_hom_from_pq (S i) p‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (Z.ratio_def X e p) ^ (b * m) ≤ B * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ (⌈m * (a + τ)⌉₊ + E)

end bounded_height_framework.main_multivariable_approximation
