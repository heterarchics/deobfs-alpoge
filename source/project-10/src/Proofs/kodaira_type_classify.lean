module
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open WeierstrassCurve

inductive kodaira_type where
  | kodaira_type_n (n : ℕ)
  | ctor_kodaira_type
  | kodaira_type_2
  | ctor_variant
  | kodaira_type_n_2 (n : ℕ)
  | kodaira_type_ctor
  | kodaira_type_intro
  | kodaira_type_variant

def kodaira_type.kodaira_type_to_nat : kodaira_type → ℕ
  | kodaira_type_n n => max n 1
  | ctor_kodaira_type => 1
  | kodaira_type_2 => 2
  | ctor_variant => 3
  | kodaira_type_n_2 n => n + 5
  | kodaira_type_ctor => 7
  | kodaira_type_intro => 8
  | kodaira_type_variant => 9

variable {p : ℕ} [Fact p.Prime]

def divisibility_conditions (W : WeierstrassCurve ℤ_[p]) (i₁ i₂ i₃ i₄ i₆ : ℕ) : Prop :=
  (p : ℤ_[p]) ^ i₁ ∣ W.a₁ ∧ (p : ℤ_[p]) ^ i₂ ∣ W.a₂ ∧ (p : ℤ_[p]) ^ i₃ ∣ W.a₃ ∧
    (p : ℤ_[p]) ^ i₄ ∣ W.a₄ ∧ (p : ℤ_[p]) ^ i₆ ∣ W.a₆

def p_divides_a3_a4_a6_b2 (W : WeierstrassCurve ℤ_[p]) : Prop :=
  (p : ℤ_[p]) ∣ W.a₃ ∧ (p : ℤ_[p]) ∣ W.a₄ ∧ (p : ℤ_[p]) ∣ W.a₆ ∧ (p : ℤ_[p]) ∣ W.b₂

noncomputable def weierstrass_discriminant_expr (W : WeierstrassCurve ℤ_[p]) : ℤ_[p] :=
  W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆ + 18 * W.a₂ * W.a₄ * W.a₆ -
    27 * W.a₆ ^ 2

def type_n_condition (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  divisibility_conditions W 1 1 ((n + 4) / 2) ((n + 5) / 2) (n + 3) ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₂

def nondivisibility_condition_n (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  if Odd n then ¬ (p : ℤ_[p]) ^ (n + 4) ∣ W.b₆
  else ¬ (p : ℤ_[p]) ^ (n + 5) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆

def kodaira_type_classification (W : WeierstrassCurve ℤ_[p]) : kodaira_type → Prop
  | .kodaira_type_n n => (p : ℤ_[p]) ^ n ∣ W.Δ ∧ ¬ (p : ℤ_[p]) ^ (n + 1) ∣ W.Δ ∧
      (n = 0 ∨ ¬ (p : ℤ_[p]) ∣ W.c₄)
  | .ctor_kodaira_type => p_divides_a3_a4_a6_b2 W ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₆
  | .kodaira_type_2 => p_divides_a3_a4_a6_b2 W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₈
  | .ctor_variant => p_divides_a3_a4_a6_b2 W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ (p : ℤ_[p]) ^ 3 ∣ W.b₈ ∧
      ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₆
  | .kodaira_type_n_2 0 => divisibility_conditions W 1 1 2 2 3 ∧ ¬ (p : ℤ_[p]) ^ 7 ∣ weierstrass_discriminant_expr W
  | .kodaira_type_n_2 (n + 1) => type_n_condition W (n + 1) ∧ nondivisibility_condition_n W (n + 1)
  | .kodaira_type_ctor => divisibility_conditions W 1 2 2 3 4 ∧ ¬ (p : ℤ_[p]) ^ 5 ∣ W.b₆
  | .kodaira_type_intro => divisibility_conditions W 1 2 3 3 5 ∧ ¬ (p : ℤ_[p]) ^ 4 ∣ W.a₄
  | .kodaira_type_variant => divisibility_conditions W 1 2 3 4 5 ∧ ¬ (p : ℤ_[p]) ^ 6 ∣ W.a₆

def isomorphic_over_q_p (W : WeierstrassCurve ℤ_[p]) (E : WeierstrassCurve ℚ_[p]) : Prop :=
  ∃ C : VariableChange ℚ_[p], C • E = W.baseChange ℚ_[p]

def conductor_candidate_set (E : WeierstrassCurve ℚ_[p]) : Set ℕ :=
  {f | ∃ (W : WeierstrassCurve ℤ_[p]) (κ : kodaira_type), isomorphic_over_q_p W E ∧ kodaira_type_classification W κ ∧
    f + κ.kodaira_type_to_nat = W.Δ.valuation + 1}

noncomputable def local_conductor_exponent_weierstrass_curve_modular_arithmetic (E : WeierstrassCurve ℚ_[p]) : ℕ := sInf (conductor_candidate_set E)

noncomputable def global_conductor (E : WeierstrassCurve ℚ) : ℕ :=
  ∏ᶠ p : Nat.Primes,
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    (p : ℕ) ^ local_conductor_exponent_weierstrass_curve_modular_arithmetic (E.baseChange ℚ_[p])

def isomorphism_classes : Type :=
  Quotient (MulAction.orbitRel (VariableChange ℚ) (WeierstrassCurve ℚ))

def iso_class_mk (E : WeierstrassCurve ℚ) : isomorphism_classes := Quotient.mk _ E

def bounded_conductor_set (X : ℝ) : Set isomorphism_classes :=
  {κ | ∃ E : WeierstrassCurve ℚ, iso_class_mk E = κ ∧ E.Δ ≠ 0 ∧ (global_conductor E : ℝ) ≤ X}

def weierstrass_curve_from_int (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

noncomputable def local_conductor_of_pair (p : ℕ) (A B : ℤ) : ℕ :=
  if h : p.Prime then
    haveI : Fact p.Prime := ⟨h⟩
    local_conductor_exponent_weierstrass_curve_modular_arithmetic ((weierstrass_curve_from_int A B).baseChange ℚ_[p])
  else 0

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
