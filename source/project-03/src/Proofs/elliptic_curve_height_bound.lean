import Proofs.elliptic_division_polynomial
import Proofs.dual_conjecture
import Proofs.finite_etale_twists

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

def elliptic_curve_relation {F : Type} [CommRing F] (t : ℕ) (x y : F) : Prop := y ^ 2 + x * y = x ^ 3 + 4 * t * x ^ 2 + t * x

def generating_tuple_condition (K : Type) {F : Type} [Field K] [Field F] [Algebra K F] {g : ℕ} (t : ℕ) (x y : Fin g → F) : Prop :=
  (∀ i, elliptic_curve_relation t (x i) (y i)) ∧ IntermediateField.adjoin K (Set.range x ∪ Set.range y) = ⊤

def curve_discriminant_integral (t : ℕ) : ℝ≥0∞ := ∫⁻ z : ℂ, (‖z * (4 * z + 1) * (z + 4 * t)‖₊ : ℝ≥0∞)⁻¹

def discriminant_integral_growth_bound_neron_group_law_main_theorems_2 : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 0 < t → curve_discriminant_integral t ≤ ENNReal.ofReal (C * t ^ (ε - 1))

def height_bound_with_coefficient_control : Prop := ∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] (g t : ℕ) (x y b : Fin g → F),
  generating_tuple_condition K t x y → AlgebraicIndependent K b → ∃ m : transcendence_basis_data_gaussian_theta_transformations K F g, (∀ i, (m.coord i : F) = x i) ∧
    (m.coeff : F) = ∏ i, (2 * y i + x i)⁻¹ ∧ ∀ s, 0 < m.embedding_weight_integral s ∧ m.embedding_weight_integral s ≤ (2 * curve_discriminant_integral t) ^ g

def derivative_valuation_divisibility : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (O : ValuationSubring F) (t : ℕ)
  (x y : F), elliptic_curve_relation t x y → ∃ a ∈ O, ∃ u : Fˣ, (2 * y + x)⁻¹ • D K F x = a • (u : F)⁻¹ • D K F u

def height_lower_bound_number_field_neron_group_law_main_theorems : Prop := ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (g : ℕ)
  (m : transcendence_basis_data_gaussian_theta_transformations K F g) (V : ℝ), 0 < V → (∀ s, m.embedding_weight_integral s ≤ ENNReal.ofReal V) →
    (∀ O : ValuationSubring F, kaehler_form_in_subring O 1 (m.canonical_kahler_generator K F)) →
      ((finrank ℚ K * (-Real.log V / 2) : ℝ) : EReal) ≤ m.adjusted_height

def prime_ideal_log_norm_sum_bound : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), n ≠ 0 →
  ∃ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, (n : 𝓞 K) ∉ w.asIdeal) ∧
    ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ finrank ℚ K * Real.log n

def valuation_torsion_point_uniqueness : Prop := ∀ (F : Type) [Field F] [DecidableEq F] (v : Valuation F ℝ≥0) (W : WeierstrassCurve ℤ)
  (n : ℕ) (x y x' y' : F) (h : (W.baseChange F).toAffine.Nonsingular x y)
  (h' : (W.baseChange F).toAffine.Nonsingular x' y'), v (W.Δ : ℤ) = 1 → v n = 1 → n • Affine.Point.some x y h = 0 →
    (v x ≤ 1 ∧ v y ≤ 1) ∧ (n • Affine.Point.some x' y' h' = 0 → v (x' - x) < 1 → v (y' - y) < 1 → x' = x ∧ y' = y)

def integral_scheme_function_field_surjective_neron_group_law_main_theorems_2 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (E : Type) [Field E] (i : E →+* X.functionField)
  (P : Spec (.of E) ⟶ X), Spec.map (CommRingCat.ofHom i) ≫ P = X.fromSpecStalk (genericPoint X) → Function.Surjective i

def congruence_symmetry : Prop := ∀ (K : Type) [Field K] (A B C : geometrically_integral_proper_over_spec K) (p : C.toOver ⟶ A.toOver)
  (q : C.toOver ⟶ B.toOver), IsIso (lift p q) → ∃ (i : A.functionField_abelian_scheme_morphisms →ₐ[K] C.functionField_abelian_scheme_morphisms)
    (j : B.functionField_abelian_scheme_morphisms →ₐ[K] C.functionField_abelian_scheme_morphisms), IntermediateField.adjoin K (Set.range i ∪ Set.range j) = ⊤

def number_field_elliptic_curve_existence : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (t g : ℕ), 0 < t →
  ∃ (A : geometrically_integral_proper_over_spec K) (x y : Fin A.dim → A.functionField_abelian_scheme_morphisms), A.dim = g ∧ generating_tuple_condition K t x y ∧
    ∀ w : HeightOneSpectrum (𝓞 K), ((t * (16 * t - 1) : ℕ) : 𝓞 K) ∉ w.asIdeal → A.galois_triviality_on_torsion w

def implies_valuation_torsion_uniqueness : Prop := valuation_height_bounds_3.division_polynomial_formula_on_weierstrass_curve_valuation_height_bounds_5_3 → valuation_torsion_point_uniqueness
def dual_main_implication_chain_b : Prop := integral_scheme_function_field_surjective_neron_group_law_main_theorems_2 → congruence_symmetry
def dual_conjecture_implication_chain : Prop := ∀ C, Dual.dual_bound_via_lattice C → Dual.rank_one_lattice_existence → Dual.dual_existence_vanishing →
  discriminant_integral_growth_bound_neron_group_law_main_theorems_2 → height_bound_with_coefficient_control → derivative_valuation_divisibility → height_lower_bound_number_field_neron_group_law_main_theorems → prime_ideal_log_norm_sum_bound → number_field_elliptic_curve_existence → height_lower_bound_existence_neron_group_law_main_theorems

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
