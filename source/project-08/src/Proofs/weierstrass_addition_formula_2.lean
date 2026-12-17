module

public import Proofs.weierstrass_torsion_height

@[expose] public section

namespace valuation_height_bounds_4

open Real Filter Topology WeierstrassCurve

noncomputable def weierstrass_discriminant_valuation_height_bounds_5 (L : PeriodPair) : ℂ := L.g₂ ^ 3 - 27 * L.g₃ ^ 2

def nonzero_discriminant_and_deriv_zeros : Prop :=
  ∀ L : PeriodPair, weierstrass_discriminant_valuation_height_bounds_5 L ≠ 0 ∧
    ∀ z ∉ L.lattice, (L.derivWeierstrassP z = 0 ↔ 2 * z ∈ L.lattice)

def discriminant_zeros_implication : Prop := weierstrass_p_surjectivity_and_fiber_structure → nonzero_discriminant_and_deriv_zeros

def weierstrass_derivatives_exist : Prop :=
  ∀ L : PeriodPair, ∀ z ∉ L.lattice, HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z ∧
    HasDerivAt L.derivWeierstrassP (6 * L.weierstrassP z ^ 2 - L.g₂ / 2) z

def weierstrass_laar_limits : Prop :=
  ∀ L : PeriodPair, Tendsto (fun z => z ^ 2 * L.weierstrassP z) (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun z => z ^ 3 * L.derivWeierstrassP z) (𝓝[≠] 0) (𝓝 (-2))

noncomputable def weierstrass_addition_slope (L : PeriodPair) (z w : ℂ) : ℂ :=
  (L.derivWeierstrassP z - L.derivWeierstrassP w) / (L.weierstrassP z - L.weierstrassP w)

def weierstrass_addition_formula_valuation_height_bounds_5_2 : Prop :=
  ∀ (L : PeriodPair) (z w : ℂ), z ∉ L.lattice → w ∉ L.lattice →
    L.weierstrassP z ≠ L.weierstrassP w →
      L.weierstrassP (z + w) = weierstrass_addition_slope L z w ^ 2 / 4 - L.weierstrassP z - L.weierstrassP w

def addition_formula_implication : Prop :=
  weierstrass_p_surjectivity_and_fiber_structure → weierstrass_derivatives_exist → weierstrass_laar_limits → weierstrass_addition_formula_valuation_height_bounds_5_2

def deriv_addition_formula : Prop :=
  ∀ (L : PeriodPair) (z w : ℂ), z ∉ L.lattice → w ∉ L.lattice →
    L.weierstrassP z ≠ L.weierstrassP w → L.derivWeierstrassP (z + w) =
      -(L.derivWeierstrassP z + weierstrass_addition_slope L z w * (L.weierstrassP (z + w) - L.weierstrassP z))

def weierstrass_parametrization_main_valuation_height_bounds_5_2 : Prop := weierstrass_derivatives_exist → weierstrass_addition_formula_valuation_height_bounds_5_2 → deriv_addition_formula

noncomputable def weierstrass_x_coord_valuation_height_bounds_5_2 (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  L.weierstrassP z - W.b₂ / 12

noncomputable def weierstrass_y_coord_valuation_height_bounds_5_2 (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  (L.derivWeierstrassP z - W.a₁ * weierstrass_x_coord_valuation_height_bounds_5_2 W L z - W.a₃) / 2

def weierstrass_bijection : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), period_pair_matches_invariants W L →
    (∀ z ∉ L.lattice, W.toAffine.Nonsingular (weierstrass_x_coord_valuation_height_bounds_5_2 W L z) (weierstrass_y_coord_valuation_height_bounds_5_2 W L z)) ∧
    ∀ x y : ℂ, W.toAffine.Equation x y → ∃ z ∉ L.lattice, weierstrass_x_coord_valuation_height_bounds_5_2 W L z = x ∧ weierstrass_y_coord_valuation_height_bounds_5_2 W L z = y

def weierstrass_bijection_from_prereqs_valuation_height_bounds_5_3 : Prop := weierstrass_p_surjectivity_and_fiber_structure → nonzero_discriminant_and_deriv_zeros → weierstrass_bijection

def weierstrass_addition_formula_valuation_height_bounds_5_3 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair) (z w : ℂ), z ∉ L.lattice → w ∉ L.lattice →
    L.weierstrassP z ≠ L.weierstrassP w →
      weierstrass_x_coord_valuation_height_bounds_5_2 W L (z + w) = W.toAffine.addX (weierstrass_x_coord_valuation_height_bounds_5_2 W L z) (weierstrass_x_coord_valuation_height_bounds_5_2 W L w)
        (W.toAffine.slope (weierstrass_x_coord_valuation_height_bounds_5_2 W L z) (weierstrass_x_coord_valuation_height_bounds_5_2 W L w) (weierstrass_y_coord_valuation_height_bounds_5_2 W L z) (weierstrass_y_coord_valuation_height_bounds_5_2 W L w)) ∧
      weierstrass_y_coord_valuation_height_bounds_5_2 W L (z + w) = W.toAffine.addY (weierstrass_x_coord_valuation_height_bounds_5_2 W L z) (weierstrass_x_coord_valuation_height_bounds_5_2 W L w) (weierstrass_y_coord_valuation_height_bounds_5_2 W L z)
        (W.toAffine.slope (weierstrass_x_coord_valuation_height_bounds_5_2 W L z) (weierstrass_x_coord_valuation_height_bounds_5_2 W L w) (weierstrass_y_coord_valuation_height_bounds_5_2 W L z) (weierstrass_y_coord_valuation_height_bounds_5_2 W L w))

def weierstrass_addition_from_prereqs : Prop := weierstrass_addition_formula_valuation_height_bounds_5_2 → deriv_addition_formula → weierstrass_addition_formula_valuation_height_bounds_5_3

def weierstrass_homomorphism_from_prereqs : Prop :=
  weierstrass_p_surjectivity_and_fiber_structure → weierstrass_bijection → weierstrass_addition_formula_valuation_height_bounds_5_3 → weierstrass_parametrization_surjective

def meromorphic_function_comparison_valuation_height_bounds_5_3 : Prop :=
  ∀ (L : PeriodPair) (f g : ℂ → ℂ), Meromorphic f → Meromorphic g →
    (∀ l ∈ L.lattice, ∀ z, f (z + l) = f z) → (∀ l ∈ L.lattice, ∀ z, g (z + l) = g z) →
    (∀ z, meromorphicOrderAt g z ≠ ⊤) → (∀ z, meromorphicOrderAt g z ≤ meromorphicOrderAt f z) →
      ∃ c : ℂ, ∀ z, f =ᶠ[𝓝[≠] z] fun u => c * g u

def deriv_weierstrass_p_pole_orders : Prop :=
  ∀ (L : PeriodPair) (z : ℂ),
    (z ∈ L.lattice → meromorphicOrderAt L.derivWeierstrassP z = ((-3 : ℤ) : WithTop ℤ)) ∧
    (z ∉ L.lattice → 2 * z ∈ L.lattice → meromorphicOrderAt L.derivWeierstrassP z = 1) ∧
    (2 * z ∉ L.lattice → meromorphicOrderAt L.derivWeierstrassP z = 0)

def deriv_weierstrass_p_pole_orders_from_prereqs : Prop := nonzero_discriminant_and_deriv_zeros → weierstrass_derivatives_exist → deriv_weierstrass_p_pole_orders

def lattice_coset_representatives (L L' : PeriodPair) (s : Finset ℂ) : Prop :=
  L.lattice ≤ L'.lattice ∧ (∀ t ∈ s, t ∈ L'.lattice ∧ t ∉ L.lattice) ∧
    (∀ t ∈ s, ∀ t' ∈ s, t - t' ∈ L.lattice → t = t') ∧
    ∀ z ∈ L'.lattice, z ∈ L.lattice ∨ ∃ t ∈ s, z - t ∈ L.lattice

def lattice_index_multiplication : Prop :=
  ∀ (L L' : PeriodPair) (s : Finset ℂ), lattice_coset_representatives L L' s →
    ∀ x ∈ L'.lattice, ((s.card : ℂ) + 1) * x ∈ L.lattice

def deriv_weierstrass_p_lattice_product : Prop :=
  ∀ (L L' : PeriodPair) (s : Finset ℂ), lattice_coset_representatives L L' s → Even s.card → ∀ z ∉ L'.lattice,
    L.derivWeierstrassP z * ∏ t ∈ s, L.derivWeierstrassP (z + t) =
      (∏ t ∈ s, L.derivWeierstrassP t) * L'.derivWeierstrassP z

def deriv_weierstrass_p_lattice_chain : Prop :=
  meromorphic_function_comparison_valuation_height_bounds_5_3 → deriv_weierstrass_p_pole_orders → weierstrass_laar_limits → lattice_index_multiplication → deriv_weierstrass_p_lattice_product

def deriv_weierstrass_p_four_term_identity : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), 2 * a ∈ L.lattice → 2 * b ∈ L.lattice → a ∉ L.lattice →
    b ∉ L.lattice → a + b ∉ L.lattice → ∀ z : ℂ, 2 * z ∉ L.lattice →
      L.derivWeierstrassP z * L.derivWeierstrassP (z + a) * L.derivWeierstrassP (z + b) *
        L.derivWeierstrassP (z + (a + b)) = weierstrass_discriminant_valuation_height_bounds_5 L

def weierstrass_p_lattice_properties : Prop :=
  weierstrass_p_surjectivity_and_fiber_structure → nonzero_discriminant_and_deriv_zeros → weierstrass_derivatives_exist → weierstrass_laar_limits → meromorphic_function_comparison_valuation_height_bounds_5_3 →
    deriv_weierstrass_p_pole_orders → deriv_weierstrass_p_four_term_identity

def lattice_index_discriminant_implication_chain : Prop :=
  lattice_index_multiplication → deriv_weierstrass_p_lattice_product → deriv_weierstrass_p_four_term_identity → lattice_index_discriminant_relation

def lattice_quotient_by_torsion_point : Prop :=
  ∀ (L : PeriodPair) (p : ℕ) (t : ℂ), p.Prime → t ∉ L.lattice → (p : ℂ) * t ∈ L.lattice →
    ∃ L' : PeriodPair, ∀ z, z ∈ L'.lattice ↔ ∃ k : ℤ, z - k * t ∈ L.lattice

def scaled_lattice_discriminant_transform : Prop :=
  ∀ (L : PeriodPair) (c : ℂ), c ≠ 0 → ∃ L' : PeriodPair, (∀ z, z ∈ L'.lattice ↔ c * z ∈ L.lattice) ∧
    weierstrass_discriminant_valuation_height_bounds_5 L' = c ^ 12 * weierstrass_discriminant_valuation_height_bounds_5 L

def p_isogeny_lattice_discriminant_identity : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair) (p : ℕ) (T : W.toAffine.Point), W.Δ ≠ 0 →
    period_pair_matches_invariants W L → p.Prime → 3 ≤ p → addOrderOf T = p →
      ∃ L' : PeriodPair, (∀ ω ∈ L'.lattice, (p : ℂ) * ω ∈ L.lattice) ∧
        weierstrass_discriminant_valuation_height_bounds_5 L' * division_polynomial_product W p T = W.Δ

def weierstrass_main_implication_c : Prop := weierstrass_parametrization_surjective → lattice_index_discriminant_relation → lattice_quotient_by_torsion_point → p_isogeny_lattice_discriminant_identity

def discriminant_lower_bound_valuation_height_bounds_5_3 : Prop :=
  ∃ C : ℝ, ∀ (W : WeierstrassCurve ℂ) (p : ℕ) (T : W.toAffine.Point), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    addOrderOf T = p → 1 ≤ C * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖division_polynomial_product W p T‖

def weierstrass_main_implication_d : Prop :=
  existence_of_period_pair_valuation_height_bounds_5_2 → p_isogeny_lattice_discriminant_identity → discriminant_lower_bound_valuation_height_bounds_5_4 → lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2 → discriminant_lower_bound_valuation_height_bounds_5_3

def p_torsion_product_formula_valuation_height_bounds_5_2 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    ∃ s : Finset W.toAffine.Point, (∀ T, T ∈ s ↔ addOrderOf T = p) ∧ s.card = p ^ 2 - 1 ∧
      (p : ℂ) ^ 12 * ∏ T ∈ s, weierstrass_cubic_polynomial W (T.xRep 0) ^ 2 = W.Δ ^ (p ^ 2 - 1)

def weierstrass_main_implication_e : Prop :=
  existence_of_period_pair_valuation_height_bounds_5_2 → weierstrass_parametrization_surjective → lattice_index_discriminant_relation → scaled_lattice_discriminant_transform → p_torsion_product_formula_valuation_height_bounds_5_2

def weierstrass_main_implication_f : Prop := discriminant_lower_bound_valuation_height_bounds_5_3 → p_torsion_product_formula_valuation_height_bounds_5_2 → p_torsion_product_formula_valuation_height_bounds_5_3

end valuation_height_bounds_4
