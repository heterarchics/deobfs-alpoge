module
public import Proofs.elliptic_curve_height_bounds_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.elliptic_curve_height_bounds_2

open diophantine_approximation_height_bounds bounded_height_framework.height_conjectures_and_cross_ratio IsDedekindDomain NumberField Real Module Height

def height_bound_conjecture_elliptic_curve_height_bounds_4 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ) (C : ℝ), G.IsHomogeneous e ∧
    ¬ (∑ i, MvPolynomial.X i) ∣ G ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ t : Fin 4 → F, Function.Injective t → MvPolynomial.aeval t G ≠ 0 →
        logHeight (cyclic_triple_product t) ≤ valuation_sum_height_conjectures_and_cross_ratio (homogenizing_matrix t) + ε * injection_height_sum (homogenizing_matrix t) +
          log |(discr F : ℝ)| + C

def height_bound_conditional_elliptic_curve_height_bounds_4 : Prop := height_bound_conjecture_height_conjectures_and_cross_ratio_3 → height_bound_conjecture_elliptic_curve_height_bounds_4

def weighted_homogeneous_descent_elliptic_curve_height_bounds_4 : Prop :=
  ∀ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ), G.IsHomogeneous e → ¬ (∑ i, MvPolynomial.X i) ∣ G →
    ∃ G' : MvPolynomial (Fin 3) ℤ, G' ≠ 0 ∧ G'.IsWeightedHomogeneous ![2, 3, 4] (24 * e) ∧
      ∀ (K : Type) [Field K] (a x y : K) (t : Fin 4 → K), four_root_symmetric_relations a x y t →
        MvPolynomial.aeval ![x, y, a] G' ≠ 0 → MvPolynomial.aeval t G ≠ 0

def elliptic_curve_height_bound_elliptic_curve_height_bounds_4 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → four_root_symmetric_relations (a : F) x y t →
      Function.Injective t ∧
      valuation_sum_height_conjectures_and_cross_ratio (homogenizing_matrix t) ≤ (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
        (_ : v.valuation F (((2 * (4 * a ^ 3 + 27 * b ^ 2)).natAbs : ℕ) : F) < 1),
          log (Ideal.absNorm v.asIdeal)) ∧
      injection_height_sum (homogenizing_matrix t) ≤
        C * finrank ℚ F * log (max (max |(x : ℝ)| 2) (max |(a : ℝ)| |(b : ℝ)|))

def elliptic_torsion_height_bounds : Prop := four_point_difference_identities → elliptic_curve_height_bound_elliptic_curve_height_bounds_4

end bounded_height_framework.elliptic_curve_height_bounds_2
