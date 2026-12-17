import Mathlib
import Proofs.normalized_log_height
import Proofs.weierstrass_curve_points
import Proofs.adic_height_inequality
import Proofs.height_field_extension

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.G

open NumberField IsDedekindDomain

noncomputable section

def log_height_degree_scaling_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    Height.logHeight₁ x = (Module.finrank ℚ F : ℝ) * weighted_sum_sieve_parameters_and_approximation x

def absolute_value_ring_hom_invariant : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [CharZero E] [CharZero F] (φ : E →+* F) (x : E),
    weighted_sum_sieve_parameters_and_approximation (φ x) = weighted_sum_sieve_parameters_and_approximation x

def log_height_ring_hom_invariant : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (ι : Type) [Fintype ι] (v : ι → E), v ≠ 0 →
    Height.logHeight (fun i => φ (v i)) / (Module.finrank ℚ F : ℝ) =
      Height.logHeight v / (Module.finrank ℚ E : ℝ)

theorem log_height_degree_scaling_proof : log_height_degree_scaling_2 := log_height_one_eq_degree_times

theorem absolute_value_ring_hom_invariant_proof : absolute_value_ring_hom_invariant := invariant_under_embedding_height_bounds_and_derivations

theorem log_height_ring_hom_invariant_proof : log_height_ring_hom_invariant := log_height_normalized_invariant_under_embedding

def prepend_one_vector {F : Type} [Field F] (y : Fin 5 → F) : Fin 6 → F := ![1, y 0, y 1, y 2, y 3, y 4]

def cross_product_height_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F),
    Height.logHeight (Core.concat_five_vectors y q) ≤ Height.logHeight (prepend_one_vector y) + Height.logHeight (prepend_one_vector q)

def absolute_value_one_minus_x_bound : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : F),
    weighted_sum_sieve_parameters_and_approximation (1 - x) ≤ weighted_sum_sieve_parameters_and_approximation x + Real.log 2 ∧ weighted_sum_sieve_parameters_and_approximation x⁻¹ = weighted_sum_sieve_parameters_and_approximation x

def height_one_spectrum_valuation_properties : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
    (∀ x : F, Core.adic_abv_on_spectrum w x = 1 ↔ w.valuation F x = 1) ∧
    (∀ x : F, Core.adic_abv_on_spectrum w x ≤ 1 ↔ w.valuation F x ≤ 1) ∧
    (∀ x : F, Core.adic_abv_on_spectrum w x < 1 → Core.adic_abv_on_spectrum w x ≤ (Ideal.absNorm w.asIdeal : ℝ)⁻¹) ∧
    (∀ m : ℤ, Core.adic_abv_on_spectrum w (m : F) ≤ 1 ∧ ((m : 𝓞 F) ∈ w.asIdeal ↔ Core.adic_abv_on_spectrum w (m : F) < 1)) ∧
    (∀ p : ℕ, p.Prime → (p : 𝓞 F) ∈ w.asIdeal →
      (p : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) ∧ ∀ m : ℤ, ((m : 𝓞 F) ∈ w.asIdeal ↔ (p : ℤ) ∣ m)) ∧
    ∃ O : ValuationSubring F, ∀ x : F,
      (O.valuation x ≤ 1 ↔ Core.adic_abv_on_spectrum w x ≤ 1) ∧ (O.valuation x = 1 ↔ Core.adic_abv_on_spectrum w x = 1)

def height_one_spectrum_finite_place_bijection : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ partial_sum_mul_element : HeightOneSpectrum (𝓞 F) → FinitePlace F, Function.Injective partial_sum_mul_element ∧
      ∀ (w : HeightOneSpectrum (𝓞 F)) (x : F), partial_sum_mul_element w x = Core.adic_abv_on_spectrum w x

def valuation_compatibility_forward : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)), ∃ (w_is_grade_zero : HeightOneSpectrum (𝓞 E)) (c : ℕ), 0 < c ∧
      ∀ x : E, Core.adic_abv_on_spectrum w (φ x) = Core.adic_abv_on_spectrum w_is_grade_zero x ^ c

def valuation_extension_kahler_2 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (v : HeightOneSpectrum (𝓞 E)), ∃ (w : HeightOneSpectrum (𝓞 F)) (c : ℕ), 0 < c ∧
      ∀ x : E, Core.adic_abv_on_spectrum w (φ x) = Core.adic_abv_on_spectrum v x ^ c

def valuation_power_relation_implies_additive_valuation_height_bounds_and_derivations_3 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 F)) (c : ℕ), 0 < c →
    (∀ x : E, Core.adic_abv_on_spectrum w (φ x) = Core.adic_abv_on_spectrum v x ^ c) →
    ∃ (va : AddValuation E (WithTop ℤ)) (weight_shift_formula_graded_module_commutators : AddValuation F (WithTop ℤ)) (e : ℕ), 0 < e ∧
      (∀ x : E, weight_shift_formula_graded_module_commutators (φ x) = e • va x) ∧
      (∀ (x : E) (k : ℤ), va x = (k : WithTop ℤ) →
        Core.adic_abv_on_spectrum v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-k)) ∧
      (∀ (x : F) (k : ℤ), weight_shift_formula_graded_module_commutators x = (k : WithTop ℤ) →
        Core.adic_abv_on_spectrum w x = (Ideal.absNorm w.asIdeal : ℝ) ^ (-k))

def sum_log_norm_bound_height_bounds_and_derivations : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m : ℕ), 0 < m →
    ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ w ∈ S, (m : 𝓞 F) ∈ w.asIdeal) →
      ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ) ≤ (Module.finrank ℚ F : ℝ) * Real.log m

def mahler_measure_nonneg_formula : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : F), t ≠ 0 → t ≠ 1 →
    0 ≤ normalized_log_height_elliptic_torsion_conjecture F t ∧ ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ w, w ∈ S ↔ (w.valuation F t ≠ 1 ∨ w.valuation F (1 - t) ≠ 1)) ∧
      normalized_log_height_elliptic_torsion_conjecture F t = (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ)) / (Module.finrank ℚ F : ℝ)

def height_ratio_bound_under_ring_hom_height_bounds_and_derivations_3 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F) (t : E),
    t ≠ 0 → t ≠ 1 →
    (Module.finrank ℚ E : ℝ) * normalized_log_height_elliptic_torsion_conjecture E t ≤ (Module.finrank ℚ F : ℝ) * normalized_log_height_elliptic_torsion_conjecture F (φ t)

def height_one_spectrum_transfer_height_bounds_and_derivations : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)) (w_is_grade_zero : HeightOneSpectrum (𝓞 E)) (c : ℕ), 0 < c →
    (∀ x : E, Core.adic_abv_on_spectrum w (φ x) = Core.adic_abv_on_spectrum w_is_grade_zero x ^ c) →
    ∀ (y q : Fin 5 → E) (T : ℕ), Core.graded_valuation_witt_vectors w (fun i => φ (y i)) (fun i => φ (q i)) T →
      Core.graded_valuation_witt_vectors w_is_grade_zero y q T

def predicate_preservation_under_ring_hom : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (y : Fin 5 → E) (M : ℕ),
    (good_function_structure_probabilistic_independence_bounds (fun i => φ (y i)) ↔ good_function_structure_probabilistic_independence_bounds y) ∧ (Core.torus_chart_compatibility (fun i => φ (y i)) M ↔ Core.torus_chart_compatibility y M)

def equivariant_function_space : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (t : F), t ≠ 0 → t ≠ 1 →
    weighted_sum_sieve_parameters_and_approximation (256 * (t ^ 2 - t + 1) ^ 3 / (t ^ 2 * (t - 1) ^ 2)) ≤ 6 * weighted_sum_sieve_parameters_and_approximation t + Real.log 6912

end

end elliptic_torsion_conjecture.G
