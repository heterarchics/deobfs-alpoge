import Proofs.tensor_differential_submodule

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve
open CategoryTheory AlgebraicGeometry Module NumberField MvPolynomial KaehlerDifferential Height IsDedekindDomain

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

def jacobian_determinant_field_extension_valuation {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) :
    MvPolynomial (Fin (n + 1)) A := (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) p f i)).det

def derivation_is_jacobian (δ : Derivation A B B) : Prop := ∃ (n : ℕ) (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)),
  ∀ p, δ (aeval P.val p) = aeval P.val (jacobian_determinant_field_extension_valuation P.relation p)

def derivation_formally_unramified (δ : Derivation A B B) : Prop := Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range δ))

end

section
variable {X T : Scheme.{0}} [IsIntegral X]

def regular_and_invertible (y : X) (f : X.functionField) : Prop := f ≠ 0 ∧ f ∈ stalk_image_subring y ∧ f⁻¹ ∈ stalk_image_subring y

def stalk_eval_at_point {L : Type} [Field L] (p : Spec (.of L) ⟶ X) (f : X.functionField) (z : L) : Prop :=
  ∃ a, algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z

def base_change_fiber_data {n : ℕ} (y : X) (s : Fin n → X.functionField) (u : X.functionField) : Prop :=
  (∀ i, u * s i ∈ stalk_image_subring y) ∧ ∃ i, regular_and_invertible y (u * s i)

def nonvanishing_at_points {L : Type} [Field L] {n : ℕ} (p : Spec (.of L) ⟶ X) (s : Fin n → X.functionField) (a : Fin n → L) : Prop :=
  a ≠ 0 ∧ ∃ u, ∀ i, stalk_eval_at_point p (u * s i) (a i)

def has_pole_order_bound (π : X ⟶ T) (c : X → X.functionField) : Prop := ∀ y, ∃ m > 0, ∃ (V : T.Opens) (s : X.functionField),
  π y ∈ V ∧ (∀ z, π z ∈ V → s / c z ^ m ∈ stalk_image_subring z) ∧ regular_and_invertible y (s / c y ^ m)

def good_frame_structure_algebraic_number_theory_minkowski {n n' : ℕ} (c : X → X.functionField) (s : Fin n → X.functionField) (r : Fin n' → X.functionField)
    (k : ℕ) : Prop := ∀ y, ∃ u, base_change_fiber_data y s u ∧ base_change_fiber_data y r (u * c y ^ k)

def Base (π : X ⟶ T) : Type := T.presheaf.stalk (π (genericPoint X))

instance (π : X ⟶ T) : CommRing (Base π) := inferInstanceAs (CommRing (T.presheaf.stalk _))

instance (π : X ⟶ T) : Algebra (Base π) X.functionField := (π.stalkMap (genericPoint X)).hom.toAlgebra

def derivation_condition_on_open (π : X ⟶ T) (U : X.Opens) (θ : Ω[X.functionField⁄Base π]) : Prop := ∃ (V : T.Opens)
  (h : U ≤ π ⁻¹ᵁ V) (g : genericPoint X ∈ U), IsAffineOpen U ∧ IsAffineOpen V ∧ letI := (π.appLE V U h).hom.toAlgebra
    ∃ δ : Derivation Γ(T, V) Γ(X, U) Γ(X, U), derivation_is_jacobian δ ∧ derivation_formally_unramified δ ∧ ∀ a, D (Base π) X.functionField
      (X.presheaf.germ U _ g a) = (X.presheaf.germ U _ g (δ a) : X.functionField) • θ

end

structure geometric_setup_field_extension_valuation : Type 1 where
  X : Scheme.{0}
  T : Scheme.{0}
  π : X ⟶ T
  b : T ⟶ Spec (.of ℚ)
  [integral : IsIntegral X]
  [proper : IsProper π]
  [number_field_spec_is_proper : IsProper b]
  [connected : GeometricallyConnected π]
  θ : Ω[X.functionField⁄Base π]
  ne : θ ≠ 0
  c : X → X.functionField
  local_deriv_bound : ∀ y, ∃ U e, y ∈ U ∧ derivation_condition_on_open π U (e • θ) ∧ ∀ z ∈ U, regular_and_invertible z (e / c z)

def finite_rational_points {X T : Scheme.{0}} (π : X ⟶ T) : Prop := ∀ (K : Type) [Field K] (C : smooth_proper_integral_curve K),
  {t : Spec (.of K) ⟶ T | ∃ i : C.X ⟶ X, IsPullback i C.hom π t}.Finite

namespace geometric_setup_field_extension_valuation
attribute [instance] integral proper number_field_spec_is_proper connected
variable (Φ : geometric_setup_field_extension_valuation) {n n' : ℕ} (s : Fin n → Φ.X.functionField) (r : Fin n' → Φ.X.functionField) (k : ℕ)

def cone_system_height_sum_bound (g d : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (C : smooth_proper_integral_curve F) (x : C.pointed_stalk_hom) (C' : smooth_proper_integral_curve E) (p : C'.X ⟶ C.X) (x' : C'.pointed_stalk_hom) S
  (t : Spec (.of E) ⟶ Φ.T) (i : C'.X ⟶ Φ.X) a b, finrank ℚ F ≤ d → C.genus_2 = g → C.good_outside_finset S → scheme_pullback_condition p →
  p x'.sequence_term = x.sequence_term → IsPullback i C'.hom Φ.π t → nonvanishing_at_points (x'.1 ≫ i) s a → nonvanishing_at_points (x'.1 ≫ i) r b →
    logHeight a - logHeight b ≤ k * finrank F E * bound S (1 + ε) (1 + ε) B

end geometric_setup_field_extension_valuation

def uniform_height_bound_field_extension_valuation_3 (g : ℕ) : Prop := ∀ (Φ : geometric_setup_field_extension_valuation) (n n' : ℕ) (s : Fin n → Φ.X.functionField)
  (r : Fin n' → Φ.X.functionField) (k : ℕ), has_pole_order_bound Φ.π Φ.c → finite_rational_points Φ.π → 0 < k →
    good_frame_structure_algebraic_number_theory_minkowski Φ.c s r k → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, Φ.cone_system_height_sum_bound s r k g d ε B

def point_evaluation_uniqueness : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (L : Type) [Field L] (n : ℕ) (p : Spec (.of L) ⟶ X)
  (s : Fin n → X.functionField), ((∃ a, nonvanishing_at_points p s a) ↔ ∃ u, base_change_fiber_data (p (IsLocalRing.closedPoint L)) s u) ∧
    ∀ a a', nonvanishing_at_points p s a → nonvanishing_at_points p s a' → ∃ l : Lˣ, a' = l • a

def jacobian_presentation_property : Prop := ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B],
  (∀ (n : ℕ) (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)), ∃ δ : Derivation A B B,
    ∀ p, δ (aeval P.val p) = aeval P.val (jacobian_determinant_field_extension_valuation P.relation p)) ∧
  ∀ δ δ' : Derivation A B B, derivation_is_jacobian δ → derivation_is_jacobian δ' → ∃ a : B, δ' = a • δ

abbrev quotient_by_polynomial {A : Type} [CommRing A] (f : MvPolynomial (Fin 2) A) : Type := MvPolynomial (Fin 2) A ⧸ Ideal.span {f}

def derivation_existence_conjecture : Prop := (∀ (A : Type) [CommRing A] (a : A) (f : MvPolynomial (Fin 2) A), f = .X 0 * .X 1 - C a →
  ∃ δ : Derivation A (quotient_by_polynomial f) (quotient_by_polynomial f), derivation_is_jacobian δ ∧ derivation_formally_unramified δ ∧
    (Ideal.span (Set.range δ) = ⊤ ↔ IsUnit a)) ∧ ∀ f : MvPolynomial (Fin 2) ℚ, f = .X 0 ^ 2 - .X 1 ^ 3 →
      ∃ δ : Derivation ℚ (quotient_by_polynomial f) (quotient_by_polynomial f), derivation_is_jacobian δ ∧ ¬ derivation_formally_unramified δ

def pullback_height_bound_conjecture : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F), 0 < C.genus_2 →
  ∃ (Φ : geometric_setup_field_extension_valuation) (t : Spec (.of F) ⟶ Φ.T) (i : C.X ⟶ Φ.X) (n : ℕ) (s : Fin n → Φ.X.functionField) (k : ℕ),
    has_pole_order_bound Φ.π Φ.c ∧ finite_rational_points Φ.π ∧ IsPullback i C.hom Φ.π t ∧ 0 < k ∧ good_frame_structure_algebraic_number_theory_minkowski Φ.c s ![1] k

def quadratic_extension_data {E L : Type} [Field E] [Field L] [Algebra E L] (n : ℕ) (z : Fin 2 → L)
    (G : MvPolynomial (Fin 2) E) : Prop :=
  IntermediateField.adjoin E (Set.range z) = ⊤ ∧ G ≠ 0 ∧ aeval z G = 0 ∧ G.totalDegree ≤ n

def sum_log_height_coefficients {E : Type} [Field E] [NumberField E] (G : MvPolynomial (Fin 2) E) : ℝ :=
  ∑ m ∈ G.support, logHeight₁ (G.coeff m)

def uniform_height_bound_conjecture_field_extension_valuation (g : ℕ) : Prop := ∀ d : ℕ, ∃ (n : ℕ) (A : ℝ), ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F)
  S, finrank ℚ F ≤ d → C.genus_2 = g → C.good_outside_finset S → ∃ z : Fin 2 → C.field, ∃ G : MvPolynomial (Fin 2) F,
    quadratic_extension_data n z G ∧ sum_log_height_coefficients G ≤ bound S A A A

def height_bound_implication_field_extension_valuation : Prop := ∀ g : ℕ, (∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, uniform_height_bound_field_extension_valuation_2 g 0 d (1 + ε) (1 + ε) B) →
  uniform_height_bound_conjecture_field_extension_valuation g → uniform_height_bound_field_extension_valuation_3 g

end bounded_height_framework.smooth_proper_integral_curve
