module
public import Proofs.vojta_inequality_conjecture

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module MvPolynomial diophantine_approximation_height_bounds

def cross_product_2d_valuation_height_bounds_5 {K : Type} [Field K] (x y : Fin 2 → K) : K := x 0 * y 1 - x 1 * y 0

structure rigid_pair (F : Type) [Field F] (d : ℕ) where
  form : Fin 2 → MvPolynomial (Fin 2) F
  homogeneous : ∀ e, (form e).IsHomogeneous d
  coeff_norm_nullstellensatz : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0

namespace rigid_pair

variable {F : Type} [Field F] {d : ℕ} (f : rigid_pair F d)

def apply (x : Fin 2 → F) : Fin 2 → F := fun e => eval x (f.form e)

def aeval_at_point (x : Fin 2 → AlgebraicClosure F) : Fin 2 → AlgebraicClosure F :=
  fun e => aeval x (f.form e)

def iterate_apply (α : Fin 2 → F) (n : ℕ) : Fin 2 → F := f.apply^[n] α

def has_degenerate_pair (α : Fin 2 → F) : Prop :=
  ∃ i j : ℕ, i < j ∧ cross_product_2d_valuation_height_bounds_5 (f.iterate_apply α i) (f.iterate_apply α j) = 0

def has_eigenvector_condition (β : F) : Prop :=
  ∃ γ : Fin 2 → AlgebraicClosure F, γ ≠ 0 ∧
    (f.aeval_at_point^[2] γ) 0 = algebraMap F _ β * (f.aeval_at_point^[2] γ) 1 ∧ γ 0 ≠ algebraMap F _ β * γ 1

def iterated_polynomial_substitution_resultant_iteration (φ : rigid_pair F d) : ℕ → Fin 2 → MvPolynomial (Fin 2) F
  | 0 => X
  | i + 1 => fun e => bind₁ (iterated_polynomial_substitution_resultant_iteration φ i) (φ.form e)

def difference_polynomial_resultant_iteration (β : F) (i : ℕ) : MvPolynomial (Fin 2) F :=
  f.iterated_polynomial_substitution_resultant_iteration i 0 - MvPolynomial.C β * f.iterated_polynomial_substitution_resultant_iteration i 1

def simple_root_condition_resultant_iteration (β : F) (i : ℕ) (γ : Fin 2 → AlgebraicClosure F) : Prop :=
  aeval γ (f.difference_polynomial_resultant_iteration β i) = 0 ∧ ∃ k, aeval γ (pderiv k (f.difference_polynomial_resultant_iteration β i)) ≠ 0

def infinitely_many_simple_roots (β : F) : Prop :=
  {P : Projectivization (AlgebraicClosure F) (Fin 2 → AlgebraicClosure F) |
    ∃ i, f.simple_root_condition_resultant_iteration β i P.rep}.Infinite

variable [NumberField F]

def ideal_supported_on_set (v : HeightOneSpectrum (𝓞 F)) (β : F) (x : Fin 2 → F) : Prop :=
  v.valuation F (x 0 - β * x 1) < v.valuation F (x 1)

def valuation_dominates_beta_strict (v : HeightOneSpectrum (𝓞 F)) (β : F) (x : Fin 2 → F) : Prop :=
  ideal_supported_on_set v β x ∧ ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (x 0 / x 1 - β)

def first_good_approximation_step (α : Fin 2 → F) (β : F) (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ideal_supported_on_set v β (f.iterate_apply α n) ∧
    ∀ m < n, (f.iterate_apply α m) 0 ≠ β * (f.iterate_apply α m) 1 → ¬ ideal_supported_on_set v β (f.iterate_apply α m)

end rigid_pair

def main_convergence_property_valuation_height_bounds_5 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (d : ℕ) (f : rigid_pair F d) (α : Fin 2 → F) (β : F), 2 ≤ d → α ≠ 0 → ¬ f.has_degenerate_pair α →
    f.has_eigenvector_condition β → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ v, f.first_good_approximation_step α β n v

def height_growth_property_valuation_height_bounds_5 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (d : ℕ) (f : rigid_pair F d) (α : Fin 2 → F) (β : F), 2 ≤ d → α ≠ 0 → ¬ f.has_degenerate_pair α →
    f.infinitely_many_simple_roots β → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ v,
      f.first_good_approximation_step α β n v ∧ rigid_pair.valuation_dominates_beta_strict v β (f.iterate_apply α n)

def prime_divisor_growth_integers : Prop :=
  ∀ (f : Polynomial ℤ) (α : ℤ), 2 ≤ f.natDegree →
    (∀ c : ℤ, f ≠ Polynomial.C c * Polynomial.X ^ f.natDegree) →
    (Set.range fun n : ℕ => (fun t => f.eval t)^[n] α).Infinite →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ (fun t => f.eval t)^[n] α ∧
      ∀ m < n, (fun t => f.eval t)^[m] α ≠ 0 → ¬ (p : ℤ) ∣ (fun t => f.eval t)^[m] α

def implies_height_bound_valuation_height_bounds_5_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], vojta_for_field F → main_convergence_property_valuation_height_bounds_5 F

def implies_height_growth : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], vojta_for_field F → height_growth_property_valuation_height_bounds_5 F

def rational_implies_prime_growth : Prop := vojta_for_field ℚ → prime_divisor_growth_integers

namespace rigid_pair

variable {F : Type} [Field F] {d : ℕ} (f : rigid_pair F d)

def specialized_aeval (G : MvPolynomial (Fin 2) F) : Polynomial F := aeval ![Polynomial.X, 1] G

def ratio_of_pair (x : Fin 2 → F) : F := x 0 / x 1

def good_factor_condition (β : F) (i : ℕ) (g : Polynomial F) : Prop :=
  g.Monic ∧ g.Separable ∧ g ∣ specialized_aeval (f.difference_polynomial_resultant_iteration β i) ∧
    (∀ s < i, IsCoprime g (specialized_aeval (f.difference_polynomial_resultant_iteration β s))) ∧
    ∀ k : ℕ, (f.apply^[k] ![β, 1]) 1 ≠ 0 → g.eval (ratio_of_pair (f.apply^[k] ![β, 1])) ≠ 0

variable [NumberField F]

def normalized_log_height_resultant_iteration (x : Fin 2 → F) : ℝ := Height.logHeight x / finrank ℚ F

def valuation_strict_inequality_resultant_iteration (v : HeightOneSpectrum (𝓞 F)) (x y : Fin 2 → F) : Prop :=
  v.valuation F (cross_product_2d_valuation_height_bounds_5 x y) <
    max (v.valuation F (x 0)) (v.valuation F (x 1)) *
      max (v.valuation F (y 0)) (v.valuation F (y 1))

def count_roots_mod_n (g : Polynomial F) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≤ 1 ∧ v.valuation F (g.eval x) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def minimal_valuation_sum (g : Polynomial F) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≤ 1 ∧ v.valuation F (g.eval x) < 1 ∧
      ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (g.eval x)),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def iterate_local_height_sum (α : Fin 2 → F) (β : F) (i : ℕ) (g : Polynomial F) (n : ℕ) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (ratio_of_pair (f.iterate_apply α (n - i))) ≤ 1 ∧
      v.valuation F (g.eval (ratio_of_pair (f.iterate_apply α (n - i)))) < 1 ∧
      ∃ m < n, (f.iterate_apply α m) 0 ≠ β * (f.iterate_apply α m) 1 ∧ ideal_supported_on_set v β (f.iterate_apply α m)),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end rigid_pair

open rigid_pair

def iterate_eval_commutes : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (f : rigid_pair F d) (i : ℕ) (x : Fin 2 → F),
    f.apply^[i] x = fun e => eval x (f.iterated_polynomial_substitution_resultant_iteration i e)

def height_of_ratio_eq_normalized : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : Fin 2 → F), x 1 ≠ 0 → ht (ratio_of_pair x) = normalized_log_height_resultant_iteration x

def height_bounded_distortion : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : rigid_pair F d), ∃ C : ℝ,
    ∀ x : Fin 2 → F, x ≠ 0 → |normalized_log_height_resultant_iteration (f.apply x) - d * normalized_log_height_resultant_iteration x| ≤ C

def bounded_height_projectivization_finite : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
    {P : Projectivization F (Fin 2 → F) | normalized_log_height_resultant_iteration P.rep ≤ B}.Finite

def iterate_height_upper_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : rigid_pair F d), 2 ≤ d → ∃ C : ℝ,
    ∀ y : Fin 2 → F, y ≠ 0 → ∀ n : ℕ, normalized_log_height_resultant_iteration (f.apply^[n] y) ≤ (d : ℝ) ^ n * (normalized_log_height_resultant_iteration y + C)

def non_periodic_orbit_height_growth : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : rigid_pair F d) (α : Fin 2 → F),
    2 ≤ d → α ≠ 0 → ¬ f.has_degenerate_pair α → ∃ c C : ℝ, 0 < c ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁,
      c * (d : ℝ) ^ n ≤ normalized_log_height_resultant_iteration (f.iterate_apply α n) ∧ normalized_log_height_resultant_iteration (f.iterate_apply α n) ≤ C * (d : ℝ) ^ n

def implies_iterate_height_bound : Prop := height_bounded_distortion → iterate_height_upper_bound

def implies_non_periodic_growth : Prop := height_bounded_distortion → bounded_height_projectivization_finite → non_periodic_orbit_height_growth

def height_bounds_product_formula : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : rigid_pair F d) (β : F),
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ v ∉ S, ∀ x y : Fin 2 → F, x ≠ 0 → y ≠ 0 →
      (valuation_strict_inequality_resultant_iteration v x y → valuation_strict_inequality_resultant_iteration v (f.apply x) (f.apply y)) ∧ (ideal_supported_on_set v β x ↔ valuation_strict_inequality_resultant_iteration v x ![β, 1])

def tree_data_witt_verschiebung_filtration_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : rigid_pair F d) (β : F), 2 ≤ d →
    f.has_eigenvector_condition β → ∀ D : ℕ, ∃ (i : ℕ) (g : Polynomial F),
      D ≤ g.natDegree ∧ f.good_factor_condition β i g

def preperiodic_coprime_factorization : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : rigid_pair F d) (β : F), 2 ≤ d →
    f.infinitely_many_simple_roots β → ∀ D : ℕ, ∃ (i : ℕ) (g h : Polynomial F),
      D ≤ g.natDegree ∧ f.good_factor_condition β i g ∧ specialized_aeval (f.difference_polynomial_resultant_iteration β i) = g * h ∧ IsCoprime g h

def height_lower_bound_degree_minus_three (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ g : Polynomial F, g.Separable → ∃ C : ℝ, ∀ x : F, g.eval x ≠ 0 →
    ((g.natDegree : ℝ) - 3) * ht x ≤ count_roots_mod_n g x + C

def height_lower_bound_degree_minus_six (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ g : Polynomial F, g.Separable → ∃ C : ℝ, ∀ x : F, g.eval x ≠ 0 →
    ((g.natDegree : ℝ) - 6) * ht x ≤ minimal_valuation_sum g x + C

def implies_height_bound_deg_minus_three : Prop := ∀ (F : Type) [Field F] [NumberField F], vojta_for_field F → height_lower_bound_degree_minus_three F

def implies_height_bound_deg_minus_six : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], height_lower_bound_degree_minus_three F → height_lower_bound_degree_minus_six F

def orbit_height_subexponential_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : rigid_pair F d) (α : Fin 2 → F) (β : F)
    (i : ℕ) (g : Polynomial F), 2 ≤ d → α ≠ 0 → ¬ f.has_degenerate_pair α → f.good_factor_condition β i g →
    ∃ C : ℝ, ∀ n ≥ i, f.iterate_local_height_sum α β i g n ≤ C * (n + 1) * (d : ℝ) ^ ((n : ℝ) / 2)

def main_theorem_path_one_valuation_height_bounds_5 : Prop :=
  iterate_eval_commutes → height_of_ratio_eq_normalized → non_periodic_orbit_height_growth → height_bounds_product_formula → tree_data_witt_verschiebung_filtration_2 → orbit_height_subexponential_bound → implies_height_bound_deg_minus_three →
    implies_height_bound_valuation_height_bounds_5_3

def main_theorem_path_two_valuation_height_bounds_5 : Prop :=
  iterate_eval_commutes → height_of_ratio_eq_normalized → non_periodic_orbit_height_growth → preperiodic_coprime_factorization → orbit_height_subexponential_bound → implies_height_bound_deg_minus_three →
    implies_height_bound_deg_minus_six → implies_height_growth

def implies_rational_specialization : Prop := main_convergence_property_valuation_height_bounds_5 ℚ → prime_divisor_growth_integers

end valuation_height_bounds_4
