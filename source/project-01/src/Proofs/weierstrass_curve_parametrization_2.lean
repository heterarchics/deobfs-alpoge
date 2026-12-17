import Mathlib
import Proofs.normalized_log_height_2
import Proofs.weierstrass_curve_points
import Proofs.isogeny_rational_function_weierstrass
import Proofs.weierstrass_period_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.U

open Polynomial WeierstrassCurve.Affine UpperHalfPlane ModularForm

noncomputable section

def weierstrass_curve_from_period_pair_weierstrass_curve_parametrization (L : PeriodPair) (c : ℂ) : WeierstrassCurve ℂ :=
  { a₁ := 0, a₂ := c, a₃ := 0, a₄ := c ^ 2 / 3 - L.g₂ / 4,
    a₆ := c ^ 3 / 27 - L.g₂ * c / 12 - L.g₃ / 4 }

def shifted_weierstrass_p_weierstrass_curve_parametrization (L : PeriodPair) (c z : ℂ) : ℂ := PeriodPair.weierstrassP L z - c / 3

def half_deriv_weierstrass_p_weierstrass_curve_parametrization (L : PeriodPair) (z : ℂ) : ℂ := PeriodPair.derivWeierstrassP L z / 2

open scoped Classical in
def weierstrass_parametrization_point (L : PeriodPair) (c : ℂ) (W : WeierstrassCurve ℂ) (z : ℂ) : W.toAffine.Point :=
  if h : z ∉ L.lattice ∧ W.toAffine.Nonsingular (shifted_weierstrass_p_weierstrass_curve_parametrization L c z) (half_deriv_weierstrass_p_weierstrass_curve_parametrization L z) then
    .some (shifted_weierstrass_p_weierstrass_curve_parametrization L c z) (half_deriv_weierstrass_p_weierstrass_curve_parametrization L z) h.2
  else 0

def point_subgroup_from_lattice (L L' : PeriodPair) (c : ℂ) (W : WeierstrassCurve ℂ) : AddSubgroup W.toAffine.Point :=
  AddSubgroup.closure (weierstrass_parametrization_point L c W '' (L'.lattice : Set ℂ))

def e4_cubed_is_discriminant_multiple_weierstrass_curve_parametrization : Prop := ∀ c : ℂ, ∃ τ : ℍ, E₄ τ ^ 3 = c * ModularForm.discriminant τ

def eisenstein_series_lattice_relation_weierstrass_curve_parametrization : Prop :=
  ∀ (L : PeriodPair) (τ : ℍ), L.ω₁ = 1 → L.ω₂ = (τ : ℂ) →
    L.G 4 = 2 * riemannZeta 4 * E₄ τ ∧ L.G 6 = 2 * riemannZeta 6 * E₆ τ

def g_invariants_scaling_weierstrass_curve_parametrization : Prop :=
  ∀ (L L' : PeriodPair) (s : ℂ), s ≠ 0 → L'.ω₁ = s * L.ω₁ → L'.ω₂ = s * L.ω₂ →
    L'.g₂ = s⁻¹ ^ 4 * L.g₂ ∧ L'.g₃ = s⁻¹ ^ 6 * L.g₃

def normalized_lattice_exists_weierstrass_curve_parametrization : Prop :=
  ∀ L : PeriodPair, ∃ L' : PeriodPair, L'.lattice = L.lattice ∧ hermite_reduction_conditions L'

def subfield_containment_prop : Prop :=
  ∀ g2 eta2_over_eta3_cubed : ℂ, g2 ^ 3 ≠ 27 * eta2_over_eta3_cubed ^ 2 → ∃ L : PeriodPair, L.g₂ = g2 ∧ L.g₃ = eta2_over_eta3_cubed ∧ hermite_reduction_conditions L

def modular_parametrization_property : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 → ∃ L : PeriodPair, hermite_reduction_conditions L ∧ shifted_weierstrass_polynomial L (a_le_t_minus_invR_times_J_t_eq_one l) = f l

def derivation_integrality : Prop :=
  ∀ (L : PeriodPair) (c : ℂ),
    (∀ a b : ℂ, weierstrass_parametrization_point L c (weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) (a + b) = weierstrass_parametrization_point L c (weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) a + weierstrass_parametrization_point L c (weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) b) ∧
    (∀ z : ℂ, weierstrass_parametrization_point L c (weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) z = 0 ↔ z ∈ L.lattice) ∧
    Function.Surjective (weierstrass_parametrization_point L c (weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c))

def weierstrass_p_injective_mod_lattice_weierstrass_curve_parametrization : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), a ∉ L.lattice → b ∉ L.lattice →
    PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b →
    PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L b → a - b ∈ L.lattice

def parametrization_addition_formula : Prop :=
  ∀ (L : PeriodPair) (c w z : ℂ), w ∉ L.lattice →
    weierstrass_parametrization_point L c (weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) z + weierstrass_parametrization_point L c (weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) (w - z) = weierstrass_parametrization_point L c (weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) w

def parametrization_additive : Prop :=
  ∀ (L : PeriodPair) (c a b : ℂ),
    weierstrass_parametrization_point L c (weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) (a + b) = weierstrass_parametrization_point L c (weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) a + weierstrass_parametrization_point L c (weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L c) b

def weierstrass_p_surjective_weierstrass_curve_parametrization : Prop :=
  ∀ (L : PeriodPair) (x0 : ℂ), ∃ z : ℂ, z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = x0

def isogeny_p_function_rational_expression : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair), shifted_weierstrass_polynomial L (a_le_t_minus_invR_times_J_t_eq_one l) = f l → L.lattice ≤ L'.lattice →
    Finite (point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l)) ∧
      ∀ z : ℂ, z ∉ L'.lattice →
        PeriodPair.weierstrassP L' z - a_le_t_minus_invR_times_J_t_eq_one l / 3 =
          RatFunc.eval (RingHom.id ℂ) (shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) z) (V.division_polynomial_partial_fractions l (point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l)))

def isogeny_deriv_p_rational_expression : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair), shifted_weierstrass_polynomial L (a_le_t_minus_invR_times_J_t_eq_one l) = f l → L.lattice ≤ L'.lattice →
    ∀ z : ℂ, z ∉ L'.lattice →
      half_deriv_weierstrass_p_weierstrass_curve_parametrization L' z = half_deriv_weierstrass_p_weierstrass_curve_parametrization L z *
        RatFunc.eval (RingHom.id ℂ) (shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) z) (rational_function_derivative_elliptic_torsion_conjecture (V.division_polynomial_partial_fractions l (point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l))))

def lattice_inclusion_period_transfer : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair), shifted_weierstrass_polynomial L (a_le_t_minus_invR_times_J_t_eq_one l) = f l → L.lattice ≤ L'.lattice →
    shifted_weierstrass_polynomial L' (a_le_t_minus_invR_times_J_t_eq_one l) = g l (point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l))

def determinant_period_ratio : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ), shifted_weierstrass_polynomial L (a_le_t_minus_invR_times_J_t_eq_one l) = f l →
    L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂ →
    L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂ →
      to_fin_conversion l (point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l)) = M.det.natAbs

def primitive_period_matrix : Prop :=
  ∀ (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ),
    L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂ →
    L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂ →
    (∃ w ∈ L'.lattice, ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → M.det.natAbs ≤ k) →
      ∀ k : ℕ, (∀ i j, (k : ℤ) ∣ M i j) → k = 1

def unified_hypotheses_bundle : Prop := isogeny_p_function_rational_expression ∧ isogeny_deriv_p_rational_expression ∧ lattice_inclusion_period_transfer ∧ determinant_period_ratio ∧ primitive_period_matrix

def lattice_multiplier_is_integral_weierstrass_curve_parametrization : Prop :=
  ∀ (L : PeriodPair) (β : ℂ), (∀ z ∈ L.lattice, β * z ∈ L.lattice) → IsIntegral ℤ β

def endomorphism_is_rational_map : Prop :=
  ∀ (l : ℂ) (L : PeriodPair), shifted_weierstrass_polynomial L (a_le_t_minus_invR_times_J_t_eq_one l) = f l → ∀ β : ℂ, β ≠ 0 →
    (∀ z ∈ L.lattice, β * z ∈ L.lattice) →
    ∃ φ : (augmented_label l).toAffine.Point →+ (augmented_label l).toAffine.Point,
      (∀ z : ℂ, φ (weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z) = weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) (β * z)) ∧
      ∃ a b : ℂ[X], b ≠ 0 ∧
        ∀ (x y : ℂ) (h : (augmented_label l).toAffine.Nonsingular x y), b.eval x ≠ 0 →
          ∃ (y' : ℂ) (h' : (augmented_label l).toAffine.Nonsingular (a.eval x / b.eval x) y'),
            φ (.some x y h) = .some (a.eval x / b.eval x) y' h'

def algebraic_torsion_coordinates : Prop :=
  ∀ (l : ℂ), IsAlgebraic ℚ l → ∀ (x y : ℂ) (h : (augmented_label l).toAffine.Nonsingular x y),
    addOrderOf (Point.some x y h : (augmented_label l).toAffine.Point) ≠ 0 →
      IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y

def non_integer_endomorphism_implies_property : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (l : AlgebraicClosure K), isomorphic_over_algebraic_closure W l →
    ∀ (ι : AlgebraicClosure K →+* ℂ) (L : PeriodPair), shifted_weierstrass_polynomial L (a_le_t_minus_invR_times_J_t_eq_one (ι l)) = f (ι l) →
    ∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → (∀ n : ℤ, β ≠ n) → has_rational_isogeny W

theorem period_pair_determines_lattice (L : PeriodPair) (l : ℂ) (h : shifted_weierstrass_polynomial L (a_le_t_minus_invR_times_J_t_eq_one l) = f l) :
    weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) = augmented_label l := by
  have h0 := congrArg (Polynomial.eval 0) h
  have h1 := congrArg (Polynomial.eval 1) h
  have hm := congrArg (Polynomial.eval (-1)) h
  simp only [shifted_weierstrass_polynomial, f, a_le_t_minus_invR_times_J_t_eq_one, eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_one] at h0 h1 hm
  simp only [weierstrass_curve_from_period_pair_weierstrass_curve_parametrization, augmented_label, a_le_t_minus_invR_times_J_t_eq_one, WeierstrassCurve.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · linear_combination (h1 - hm) / 2
  · linear_combination h0

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.U
