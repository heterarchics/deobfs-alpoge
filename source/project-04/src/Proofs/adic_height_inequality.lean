import Mathlib
import Proofs.normalized_log_height_2
import Proofs.weierstrass_curve_points

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.Core

open NumberField IsDedekindDomain MvPolynomial

noncomputable section

variable {F : Type*} [Field F] [NumberField F]

abbrev adic_abv_on_spectrum (w : HeightOneSpectrum (𝓞 F)) (x : F) : ℝ := NumberField.HeightOneSpectrum.adicAbv F w x

def concat_five_vectors (y q : Fin 5 → F) : Fin 11 → F :=
  ![1, y 0, y 1, y 2, y 3, y 4, q 0, q 1, q 2, q 3, q 4]

def graded_valuation_witt_vectors (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F) (T : ℕ) : Prop :=
  (∀ i, w.valuation F (y i) ≤ 1) ∧ (∀ i, w.valuation F (q i) ≤ 1) ∧
    adic_abv_on_spectrum w (q 0 - y 0) < 1 ∧
    ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      adic_abv_on_spectrum w ((T.factorial : F) * (q i - ∑ j ∈ Finset.range T,
          aeval y ((D ℤ)^[j] (X i)) * (q 0 - y 0) ^ j / (j.factorial : F))) ≤
        adic_abv_on_spectrum w (q 0 - y 0) ^ T

def auxiliary_polynomial_vanishing_core_height_inequality (y : Fin 5 → F) (M : ℕ) : Prop :=
  ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ G.totalDegree ≤ M ∧
    ∀ j : ℕ, aeval y ((D ℚ)^[j] (aeval (![X 0, X i] : Fin 2 → mv_poly_fin5 ℚ) G)) = 0

def height_bound_exponent_core_height_inequality (K : ℕ) : ℕ := K ^ (50000 ^ 11)

def Core : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), good_function_structure_probabilistic_independence_bounds y → good_function_structure_probabilistic_independence_bounds q → q 0 - y 0 ≠ 0 →
    ∀ K : ℕ, 1024 ≤ K →
      abs_log_height (y 0) ≤ (height_bound_exponent_core_height_inequality K : ℝ) ∨ auxiliary_polynomial_vanishing_core_height_inequality y (height_bound_exponent_core_height_inequality K) ∨
        ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ w ∈ S, ∀ T ≤ height_bound_exponent_core_height_inequality K, graded_valuation_witt_vectors w y q T) →
          ∑ w ∈ S, Real.log (adic_abv_on_spectrum w (q 0 - y 0))⁻¹ / (Module.finrank ℚ F : ℝ) ≤
            Height.logHeight (concat_five_vectors y q) / (Module.finrank ℚ F : ℝ) / (K : ℝ) + (height_bound_exponent_core_height_inequality K : ℝ)

end

end elliptic_torsion_conjecture.Core
