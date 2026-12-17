import Proofs.subharmonic_viscosity

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation

variable {n : ℕ}

def ring_hom_from_pq (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : lifting_data_valuation_ring_axioms n × ℂ) : ℂ := S.eval₂ (MvPolynomial.eval p.1) p.2

structure abelian_data (n : ℕ) where
  eqn : Polynomial (MvPolynomial (Fin n) ℂ)
  affine_ratio_map : MvPolynomial (Fin n) ℂ
  monic : eqn.Monic
  degree_pos : 0 < eqn.natDegree
  period_pair_discriminant_nonzero : affine_ratio_map ≠ 0
  bezout_identity_polynomial : ∃ a b, a * eqn + b * eqn.derivative = Polynomial.C affine_ratio_map

namespace abelian_data
variable (Z : abelian_data n)

def adjoin_element_of_sequence : Set (lifting_data_valuation_ring_axioms n × ℂ) := {p | ring_hom_from_pq Z.eqn p = 0 ∧ MvPolynomial.eval p.1 Z.affine_ratio_map ≠ 0}

def local_section (U : Set (lifting_data_valuation_ring_axioms n)) (t : lifting_data_valuation_ring_axioms n → ℂ) : Prop :=
  IsOpen U ∧ DifferentiableOn ℂ t U ∧ ∀ ξ ∈ U, (ξ, t ξ) ∈ Z.adjoin_element_of_sequence

def compatible_with_branches (h : lifting_data_valuation_ring_axioms n × ℂ → ℂ) : Prop := ∀ U t, Z.local_section U t → DifferentiableOn ℂ (fun ξ => h (ξ, t ξ)) U

def distance_p1X_2L (a : ℕ) (ξ : lifting_data_valuation_ring_axioms n) : ℝ := (‖MvPolynomial.eval ξ Z.affine_ratio_map‖ / (2 + squared_norm_sum_main_multivariable_approximation ξ) ^ a) ^ a

def admissible_weight_bounded_integrable (w : lifting_data_valuation_ring_axioms n × ℂ → ℝ) : Prop :=
  ∀ U t, Z.local_section U t → usc_locally_bounded_below U (fun ξ => w (ξ, t ξ)) ∧ viscosity_subsolution U fun ξ => w (ξ, t ξ)

def admissible_weight_local_bound (w : lifting_data_valuation_ring_axioms n × ℂ → ℝ) : Prop := ∀ U t, Z.local_section U t → usc_locally_bounded_below U (fun ξ => w (ξ, t ξ)) ∧
  ∀ y ∈ U, ∃ r > 0, ∃ c > 0, fully_nonlinear_subsolution (ball y r) c fun ξ => w (ξ, t ξ)

def uniform_bounded_integral_estimate (a : ℕ) (w : lifting_data_valuation_ring_axioms n × ℂ → ℝ) (h : lifting_data_valuation_ring_axioms n × ℂ → ℂ) : Prop := ∃ B : NNReal, ∀ U t, Z.local_section U t →
  top_val U (fun ξ => Z.distance_p1X_2L a ξ * ‖h (ξ, t ξ)‖ ^ 2) (fun ξ => w (ξ, t ξ)) ≤ B

def ratio_def {ι : Type} (S : ι → Polynomial (MvPolynomial (Fin n) ℂ)) (e : ℕ) (p : lifting_data_valuation_ring_axioms n × ℂ) : ι → ℂ :=
  fun i => ring_hom_from_pq (S i) p / MvPolynomial.eval p.1 Z.affine_ratio_map ^ e

end abelian_data

def root_continuation_monodromy : Prop := ∀ (n N e : ℕ) (Z : abelian_data n) (S : Fin N → Polynomial (MvPolynomial (Fin n) ℂ)),
  Z.adjoin_element_of_sequence.Nonempty ∧ (∀ p ∈ Z.adjoin_element_of_sequence, ∀ U t, Z.local_section U t → p.1 ∈ U → t p.1 = p.2 → ∀ᶠ q in 𝓝[Z.adjoin_element_of_sequence] p, t q.1 = q.2) ∧
  ∀ᶠ a : ℕ in atTop, ∀ p ∈ Z.adjoin_element_of_sequence, Z.distance_p1X_2L a p.1 ≤ 1 ∧ ‖p.2‖ ≤ (2 + squared_norm_sum_main_multivariable_approximation p.1) ^ a ∧ ∃ t, Z.local_section (ball p.1 (Z.distance_p1X_2L a p.1)) t ∧
    t p.1 = p.2 ∧ ∀ ξ ∈ ball p.1 (Z.distance_p1X_2L a p.1), ‖MvPolynomial.eval p.1 Z.affine_ratio_map‖ ≤ 2 * ‖MvPolynomial.eval ξ Z.affine_ratio_map‖ ∧
      ‖Z.ratio_def S e (ξ, t ξ) - Z.ratio_def S e p‖ ≤ 1 / 2

def local_section_weighted_sum_bound : Prop := ∀ (n : ℕ) (Z : abelian_data n), ∃ (Ω : Set (lifting_data_valuation_ring_axioms (n + 1))) (root : lifting_data_valuation_ring_axioms (n + 1) → ℂ) (a : ℕ),
  admissible_exhaustion Ω ∧ DifferentiableOn ℂ root Ω ∧ (∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.adjoin_element_of_sequence ∧ ‖q 0 - root q‖ ≤ 1) ∧
    ∀ p ∈ Z.adjoin_element_of_sequence, ∀ s : ℂ, ‖s - p.2‖ ^ 2 < Z.distance_p1X_2L a p.1 → Fin.cons s p.1 ∈ Ω ∧ root (Fin.cons s p.1) = p.2

def weight_function_comparison : Prop := ∀ (n : ℕ) (Z : abelian_data n), ∃ a : ℕ, ∀ (U : Set (lifting_data_valuation_ring_axioms n)) (t : lifting_data_valuation_ring_axioms n → ℂ) (y₀ : lifting_data_valuation_ring_axioms n)
  (r : ℝ), Z.local_section U t → closedBall y₀ r ⊆ U → ∃ C : NNReal, ∀ (w : lifting_data_valuation_ring_axioms n × ℂ → ℝ) (l : ℝ) (g : lifting_data_valuation_ring_axioms n → ℂ),
    Z.admissible_weight_bounded_integrable w → 0 < l → compact_support_test_function (ball y₀ r) g → ∃ h, Z.compatible_with_branches h ∧
      Z.uniform_bounded_integral_estimate a (fun p => w p + l * Real.log (1 + squared_norm_sum_main_multivariable_approximation p.1)) h ∧
      ENNReal.ofReal l * top_val (ball y₀ r) (fun ξ => ‖g ξ - h (ξ, t ξ)‖ ^ 2)
          (fun ξ => w (ξ, t ξ) + l * Real.log (1 + squared_norm_sum_main_multivariable_approximation ξ)) ≤
        C * top_val (ball y₀ r) (fun ξ => squared_norm_sum_main_multivariable_approximation fun j => complex_holomorphic_derivative g ξ (standard_basis_vector_main_multivariable_approximation j))
          (fun ξ => w (ξ, t ξ) + l * Real.log (1 + squared_norm_sum_main_multivariable_approximation ξ))

def polynomial_divisibility_property_main_multivariable_approximation : Prop := ∀ (n : ℕ) (Z : abelian_data n), ∃ e : ℕ, ∀ h, Z.compatible_with_branches h →
  (∃ (B : ℝ) (a : ℕ), ∀ p ∈ Z.adjoin_element_of_sequence, ‖h p‖ ≤ B * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ a) → ∃ S : Polynomial (MvPolynomial (Fin n) ℂ),
    S.natDegree < Z.eqn.natDegree ∧ ∀ p ∈ Z.adjoin_element_of_sequence, ring_hom_from_pq S p = MvPolynomial.eval p.1 Z.affine_ratio_map ^ e * h p

def linear_independence_property : Prop := ∀ (n : ℕ) (Z : abelian_data n) (w : lifting_data_valuation_ring_axioms n × ℂ → ℝ), 0 < n → Z.admissible_weight_local_bound w → ∃ a : ℕ,
  ∀ C : NNReal, ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ᶠ m : ℕ in atTop, ∃ (k : ℕ) (h : Fin k → lifting_data_valuation_ring_axioms n × ℂ → ℂ), C * τ * m ^ n ≤ k ∧
    (∀ i, Z.compatible_with_branches (h i) ∧ Z.uniform_bounded_integral_estimate a (fun p => m * w p + τ * m * Real.log (1 + squared_norm_sum_main_multivariable_approximation p.1)) (h i)) ∧
      ∀ c : Fin k → ℂ, (∀ p ∈ Z.adjoin_element_of_sequence, ∑ i, c i * h i p = 0) → c = 0

def weighted_bound_with_powers : Prop := ∀ (n N e a : ℕ) (Z : abelian_data n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ)),
  X 0 = Polynomial.C (Z.affine_ratio_map ^ e) → ∃ E E' : ℕ, ∀ (h : lifting_data_valuation_ring_axioms n × ℂ → ℂ) (w : lifting_data_valuation_ring_axioms n × ℂ → ℝ) (i j : ℕ) (A : ℝ),
    Z.compatible_with_branches h → Z.uniform_bounded_integral_estimate a w h →
    (∀ p ∈ Z.adjoin_element_of_sequence, w p ≤ A + j * Real.log (1 + squared_norm_sum_main_multivariable_approximation p.1) - i * Real.log (squared_norm_sum_main_multivariable_approximation (Z.ratio_def X e p))) → ∃ B : ℝ, ∀ p ∈ Z.adjoin_element_of_sequence,
      ‖MvPolynomial.eval p.1 Z.affine_ratio_map ^ E * h p‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (Z.ratio_def X e p) ^ i ≤ B * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ (j + E')

def linear_independence_with_weighted_bound : Prop := ∀ (n N e b : ℕ) (Z : abelian_data n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ))
  (w : lifting_data_valuation_ring_axioms n × ℂ → ℝ) (a A : ℝ), 0 < n → 0 ≤ a → X 0 = Polynomial.C (Z.affine_ratio_map ^ e) → Z.admissible_weight_local_bound w →
  (∀ p ∈ Z.adjoin_element_of_sequence, w p ≤ A + a * Real.log (1 + squared_norm_sum_main_multivariable_approximation p.1) - b * Real.log (squared_norm_sum_main_multivariable_approximation (Z.ratio_def X e p))) →
  ∀ C : NNReal, ∃ τ ∈ Ioc (0 : ℝ) 1, ∃ E : ℕ, ∀ᶠ m : ℕ in atTop,
    ∃ (k : ℕ) (S : Fin k → Polynomial (MvPolynomial (Fin n) ℂ)), C * τ * m ^ n ≤ k ∧ LinearIndependent ℂ S ∧
      ∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ p ∈ Z.adjoin_element_of_sequence,
        ‖ring_hom_from_pq (S i) p‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (Z.ratio_def X e p) ^ (b * m) ≤ B * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ (⌈m * (a + τ)⌉₊ + E)

end bounded_height_framework.main_multivariable_approximation
