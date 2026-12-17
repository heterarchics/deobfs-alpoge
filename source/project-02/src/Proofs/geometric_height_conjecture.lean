import Proofs.jacobian_formally_unramified

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve
open CategoryTheory AlgebraicGeometry Module NumberField Height

def integral_closeness_condition {X T : Scheme.{0}} [IsIntegral X] (π : X ⟶ T) (c : X → X.functionField) : Prop := ∀ (O : X.Opens), ∀ y ∈ O,
  ∃ m > 0, ∃ (V : T.Opens) (s : X.functionField), π y ∈ V ∧ regular_and_invertible y (s / c y ^ m) ∧
    ∀ z, π z ∈ V → s / c z ^ m ∈ stalk_image_subring z ∧ (regular_and_invertible z (s / c z ^ m) → z ∈ O)

structure geometric_setup_structure : Type 1 extends geometric_setup_field_extension_valuation where
  Z : Scheme.{0}
  z : Z ⟶ X
  [closed : IsClosedImmersion z]
  [etale : Etale (z ≫ π)]
  f : X → X.functionField
  eqn_poly : ∀ y, ∃ (U : X.affineOpens) (h : genericPoint X ∈ U.1) (a : Γ(X, U.1)), y ∈ U.1 ∧
    z.ker.ideal U = Ideal.span {a} ∧ ∀ w ∈ U.1, regular_and_invertible w ((X.presheaf.germ U.1 _ h a : X.functionField) / f w)

structure Pair.matrix_split_data {F : Type} [Field F] (P : Pair F) (E : Type) [Field E] [Algebra F E] (n : ℕ) : Type 1 where
  C : smooth_proper_integral_curve E
  p : C.X ⟶ P.C.X
  x : C.pointed_stalk_hom
  y : Fin n → C.pointed_stalk_hom
  change : scheme_pullback_condition p
  point : p x.sequence_term = P.x.sequence_term
  injective : Function.Injective y
  divisor : p ⁻¹' P.Δ = Set.range fun j => (y j).sequence_term

def uniform_property_quantifier_field_extension_valuation (g n d : ℕ) (Q : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {P : Pair F}, P.matrix_split_data E n → Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) → Prop) : Prop := ∀ (F E : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (P : Pair F) (σ : P.matrix_split_data E n) S,
    finrank ℚ F ≤ d → P.C.genus_2 = g → P.good_outside_finset S → Q σ S

namespace geometric_setup_structure
attribute [instance] closed etale
variable (Φ : geometric_setup_structure)

def log_of_bounded (y : Φ.X) : Φ.X.functionField := Φ.c y / Φ.f y

def finite_rational_points (n : ℕ) : Prop := ∀ (K : Type) [Field K] (C : smooth_proper_integral_curve K) (x : C.pointed_stalk_hom) (y : Fin n → C.pointed_stalk_hom),
  Function.Injective y → x ∉ Set.range y → {q : Spec (.of K) ⟶ Φ.X | ∃ i : C.X ⟶ Φ.X, IsPullback i C.hom Φ.π (q ≫ Φ.π) ∧
    x.1 ≫ i = q ∧ ∀ j, i (y j).sequence_term ∈ Set.range Φ.z}.Finite

def cone_system_height_sum_bound {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k g n d : ℕ) (ε B : ℝ) :
    Prop := uniform_property_quantifier_field_extension_valuation g n d fun {F E} _ _ _ _ _ {P} σ S => ∀ (t : Spec (.of E) ⟶ Φ.T) (i : σ.C.X ⟶ Φ.X) a b,
    IsPullback i σ.C.hom Φ.π t → i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ → nonvanishing_at_points (σ.x.1 ≫ i) s a → nonvanishing_at_points (σ.x.1 ≫ i) r b →
      logHeight a - logHeight b ≤ k * finrank F E * bound S (1 + ε) (1 + ε) B

end geometric_setup_structure

def height_bound_conjecture_field_extension_valuation (g n : ℕ) : Prop := ∀ (Φ : geometric_setup_structure) (ν ν' : ℕ) (s : Fin ν → Φ.X.functionField)
  (r : Fin ν' → Φ.X.functionField) (k : ℕ), integral_closeness_condition Φ.π Φ.log_of_bounded → Φ.finite_rational_points n → 0 < k →
    good_frame_structure_algebraic_number_theory_minkowski Φ.log_of_bounded s r k → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, Φ.cone_system_height_sum_bound s r k g n d ε B

def pair_extension_existence : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (E : Type) [Field E] [NumberField E]
  [Algebra F E], (∀ n, P.matrix_split_data E n → n = P.frame_degree) ∧ ∃ (E' : Type) (_ : Field E') (_ : NumberField E')
    (_ : Algebra F E') (_ : Algebra E E') (_ : IsScalarTower F E E'), Nonempty (P.matrix_split_data E' P.frame_degree)

def base_case_hypothesis_field_extension_valuation : Prop := ∃ (Φ : geometric_setup_structure) (s : Fin 2 → Φ.X.functionField), integral_closeness_condition Φ.π Φ.log_of_bounded ∧
  Φ.finite_rational_points 3 ∧ good_frame_structure_algebraic_number_theory_minkowski Φ.log_of_bounded s ![1] 1 ∧ ∀ a : ℚ, a ≠ 0 → a ≠ 1 → ∃ (P : Pair ℚ) (σ : P.matrix_split_data ℚ 3) (t : _)
    (i : σ.C.X ⟶ Φ.X), P.C.genus_2 = 0 ∧ IsPullback i σ.C.hom Φ.π t ∧ i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ ∧
      nonvanishing_at_points (σ.x.1 ≫ i) s ![a, 1]

def height_inequality_property_field_extension_valuation (g n d : ℕ) (ε B : ℝ) : Prop := uniform_property_quantifier_field_extension_valuation g n d fun {F E} _ _ _ _ _ {P} σ S => ∀ m : ℕ, 0 < m →
  height_bound_inequality_field_extension_valuation σ.x (σ.p ⁻¹' P.Δ) m (m * finrank F E * bound S (1 + ε) (1 + ε) B)

def transcendence_approximation_property {E : Type} [Field E] [NumberField E] {C : smooth_proper_integral_curve E} (Y : Set C.pointed_stalk_hom) (n : ℕ) (H : ℝ) : Prop :=
  ∃ (E' L : Type) (_ : Field E') (_ : NumberField E') (_ : Field L) (_ : Algebra E E') (_ : Algebra E' L)
    (e : C.field →+* L) (z : Fin 2 → L) (G : MvPolynomial (Fin 2) E'),
    (∀ a, e (algebraMap E _ a) = algebraMap E' L (algebraMap E E' a)) ∧ IntermediateField.adjoin E' (Set.range e) = ⊤ ∧
    quadratic_extension_data n z G ∧ Transcendental E' (z 0) ∧ sum_log_height_coefficients G ≤ finrank E E' * H ∧ ∀ y ∈ Y, ∃ W : ValuationSubring L,
      (∀ f, e f ∈ W ↔ f ∈ stalk_image_subring y.sequence_term) ∧
        (z 0 ∉ W ∨ ∃ a, W.valuation (z 0 - algebraMap E' L a) < 1 ∧ logHeight₁ a ≤ finrank E E' * H)

def transcendence_bound_conjecture (g n : ℕ) : Prop := ∀ d : ℕ, ∃ (N : ℕ) (A : ℝ), uniform_property_quantifier_field_extension_valuation g n d fun {F E} _ _ _ _ _ _ σ S =>
  transcendence_approximation_property (insert σ.x (Set.range σ.y)) N (finrank F E * bound S A A A)

def main_reduction_theorem_field_extension_valuation : Prop := ∀ g n : ℕ, (∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, height_inequality_property_field_extension_valuation g n d ε B) → transcendence_bound_conjecture g n →
  height_bound_conjecture_field_extension_valuation g n

def genus_g_bound_extension : Prop := ∀ (g n d : ℕ) (ε B : ℝ), 0 < g → pair_bound_statement g n d ε B → height_inequality_property_field_extension_valuation g n d ε (B + 4 * d)

def genus_two_equivalence : Prop := ∀ n : ℕ, 2 ≤ n →
  (∀ (d : ℕ) (ε B : ℝ), root_separation_bound_statement n d (1 + ε) (1 + ε) B → height_inequality_property_field_extension_valuation 0 n d ε (B + 4 * d)) ∧
    ((∀ d : ℕ, ∃ B, root_separation_bound_statement n d 2 2 B) → transcendence_bound_conjecture 0 n)

def genus_one_boundedness_implies_property : Prop := ∀ n : ℕ, (∀ d : ℕ, ∃ B, pair_bound_statement 1 n d 1 B) → transcendence_bound_conjecture 1 n

def genus_g_irreducible_polynomial_existence (g : ℕ) : Prop := ∀ d : ℕ, ∃ (n : ℕ) (A : ℝ), ∀ (F : Type) [Field F] [NumberField F]
  (C : smooth_proper_integral_curve F) S, finrank ℚ F ≤ d → C.genus_2 = g → C.good_outside_finset S → ∃ z : Fin 2 → C.field,
    ∃ G : MvPolynomial (Fin 2) F, quadratic_extension_data n z G ∧ Irreducible G ∧ sum_log_height_coefficients G ≤ bound S A A A

def log_height_bound_for_roots_field_extension_valuation : Prop := ∀ d n : ℕ, ∃ A : ℝ, ∀ (E : Type) [Field E] [NumberField E] (i : E →+* AlgebraicClosure ℚ)
  (G : MvPolynomial (Fin 2) E) (C : smooth_proper_integral_curve (AlgebraicClosure ℚ)) (z : Fin 2 → C.field) (a : Fin 2 → E),
  finrank ℚ E ≤ d → 2 ≤ C.genus_2 → quadratic_extension_data n z (G.map i) → Irreducible (G.map i) →
  Transcendental (AlgebraicClosure ℚ) (z 0) → MvPolynomial.eval a G = 0 →
    ∀ j, logHeight₁ (a j) ≤ A * (sum_log_height_coefficients G + Real.log |(discr E : ℝ)| + 1)

def genus_ge_two_main_implication_2 : Prop := ∀ g n : ℕ, 2 ≤ g → genus_g_irreducible_polynomial_existence g → log_height_bound_for_roots_field_extension_valuation → transcendence_bound_conjecture g n

def nonsmooth_fibration_existence : Prop := ∃ Φ : geometric_setup_field_extension_valuation, has_pole_order_bound Φ.π Φ.c ∧ finite_rational_points Φ.π ∧ ¬ Smooth Φ.π ∧
  ∃ (n n' : ℕ) (s : Fin n → Φ.X.functionField) (r : Fin n' → Φ.X.functionField), good_frame_structure_algebraic_number_theory_minkowski Φ.c s r 1

end bounded_height_framework.smooth_proper_integral_curve
