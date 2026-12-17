module
public import Proofs.modular_form_existence
public import Proofs.derivative_height_conjectures
public import Proofs.weierstrass_torsion_height
public import Proofs.elliptic_height_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds bounded_height_framework.cross_ratio_and_torsion_bounds Real Module NumberField Height UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

noncomputable def height_bound_expression_valuation_height_bounds_5 (ε K : ℝ) (N : ℕ) : ℝ :=
  6 * (K * (36 * (N : ℝ)) ^ (1 + ε)) ^ (1 / (2 * (1 - 5 * ε)))

def injective_fiber_count_bound : Prop :=
  ∀ (M : ℕ) (w : ℍ → ℂ), 1 ≤ M → has_q_expansion_meromorphic w → (∀ τ : ℍ, w (lower_unipotent_matrix_valuation_height_bounds_5_3 M • τ) = w τ) →
    ∀ (m : ℕ) (γ : Fin m → SL(2, ℤ)), ¬ {τ : ℍ | Function.Injective fun i => w (γ i • τ)}.Countable →
      (m : ℝ) ≤ 200 * (M : ℝ) ^ 2 * log (2 * M)

def l_function_coefficient_existence : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ),
    W.Δ ≠ 0 → period_pair_matches_invariants (W.map (Int.castRingHom ℂ)) L → 1 ≤ M → hecke_recurrence W a →
    coeffs_match_qexpansion f a → ∃ c : ℕ, 1 ≤ c ∧ (c : ℝ) ≤ 200000 * log (2 * M) ∧ period_lattice_condition_valuation_height_bounds_5 (Gamma0 M) a c L

def coefficient_sum_bound_valuation_height_bounds_5 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → coeffs_match_qexpansion f a → divisor_bound_coefficients a →
    peterson_norm_squared f ≤ 10 * M * (1 + log M) ^ 4

def l_function_denominator_bound_valuation_height_bounds_5_2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
    elliptic_cusp_form_setup W L f → ∃ c D : ℕ, 1 ≤ c ∧ period_lattice_condition_valuation_height_bounds_5 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
      period_orbit_count (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
      (D : ℝ) ≤ 10 ^ 14 * M * (1 + log M) ^ 6 * curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)

def height_power_bound_valuation_height_bounds_5 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → abc_inequality ε K → ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    minimal_discriminant W →
      curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) ≤ height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W)

def conditional_l_function_bound : Prop :=
  integral_modular_form_existence → ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → abc_inequality ε K →
    ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → minimal_discriminant W →
      ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), elliptic_cusp_form_setup W L f ∧
        M ∣ 1728 * curve_radical_bound W ∧ 1 ≤ c ∧ period_lattice_condition_valuation_height_bounds_5 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        period_orbit_count (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ 10 ^ 18 * curve_radical_bound W * (9 + log (curve_radical_bound W)) ^ 6 *
          height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W) ^ 2

def iterated_derivative_bound_valuation_height_bounds_5_4 : Prop :=
  ∀ (r M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → coeffs_match_qexpansion f a →
    divisor_bound_coefficients a → analytic_continuation_of_lseries a G → is_period_function f → ‖iteratedDeriv r G 1‖ ≤
      r.factorial * 10 ^ 4 * 4 ^ r * (M : ℝ) ^ (1 / 4 : ℝ) * (1 + log M) ^ (r + 1)

def vertical_strip_growth_bound : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → coeffs_match_qexpansion f a →
    divisor_bound_coefficients a → analytic_continuation_of_lseries a G → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 →
      ‖G s‖ ≤ exp (100 * (1 + |s.im| + log M))

def derivative_coefficient_formula_valuation_height_bounds_5 (r n : ℕ) : ℕ :=
  r.factorial * (1000 * (n + 1)) ^ r * 3 ^ ((10 ^ 20 * (n + 1) ^ 2) ^ (2000 * (n + 1)))

def derivative_bound_via_growth_valuation_height_bounds_5_3 : Prop :=
  ∀ (r n : ℕ) (G : ℂ → ℂ) (m : ℝ), 0 ≤ m → Differentiable ℂ G → (∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    (∀ s : ℂ, 4 ≤ s.re → ‖G s - 1‖ ≤ 1 / 2) →
    (∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ exp (100 * (1 + |s.im| + m))) →
      ‖iteratedDeriv r G 1‖ ≤ derivative_coefficient_formula_valuation_height_bounds_5 r n * exp (m / (n + 1))

def derivative_bound_case {M : ℕ} (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (r : ℕ) (B : ℝ) : Prop :=
  (is_period_function f ∧ B = r.factorial * 10 ^ 4 * 4 ^ r * (M : ℝ) ^ (1 / 4 : ℝ) * (1 + log M) ^ (r + 1)) ∨
    ((∀ s : ℂ, 1 < s.re → G s ≠ 0) ∧ ∃ n : ℕ, B = derivative_coefficient_formula_valuation_height_bounds_5 r n * (M : ℝ) ^ (1 / (n + 1) : ℝ))

def rank_and_height_bound : Prop :=
  ∀ (ε K c : ℝ) (t : ℕ), 0 < ε → ε < 1 / 5 → 1 ≤ K → abc_inequality ε K → 0 < c →
    (∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → no_high_power_divisibility A B → ∀ P : elliptic_curve_points_type A B, ¬ IsOfFinAddOrder P →
      c * log_height_bound_valuation_height_bounds_5_3 A B ≤ canonical_height_valuation_height_bounds_5_3 P) →
    (∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ s : Finset (elliptic_curve_points_type A B), (∀ P ∈ s, IsOfFinAddOrder P) →
      s.card ≤ t) →
    ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ)
      (r k : ℕ) (B : ℝ), elliptic_cusp_form_setup W L f → analytic_continuation_of_lseries (W.baseChange ℚ).LFunction G →
      derivative_bound_case f G r B → ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2 ≤
          3 * (t : ℝ) ^ 2 * (4 / 3) ^ (k * k) * (2 / c) ^ k * B * height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W) *
            real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) * height_pairing_determinant (W.baseChange ℚ) P ∧
        ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
          Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧ ∀ i,
            naive_height_limit (W.baseChange ℚ) (Q i) ≤
              (4 / 3) ^ (k * k) * (2 / c) ^ (k - 1) * height_pairing_determinant (W.baseChange ℚ) P

def rational_multiple_bound : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → abc_inequality ε K →
    ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (B : ℝ),
      elliptic_cusp_form_setup W L f → analytic_continuation_of_lseries (W.baseChange ℚ).LFunction G → derivative_bound_case f G 0 B →
      ∀ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) → ∀ s : ℚ, G 1 = s * Ω → G 1 ≠ 0 →
        |(s.num : ℝ)| ≤ 10 ^ 9 * (1 + log M) ^ 3 * B * height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W)

def torsion_height_bound_valuation_height_bounds_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    ¬ galois_equivariant_torsion_embedding W p → j_point_height (j_invariant_variant W) ≤ 2 / (p + 1) * ht (j_invariant_variant W) + 40

def main_hypothesis_conjunction_valuation_height_bounds_5 : Prop :=
  (∀ (d : ℕ) (A : ℝ), extended_graph_type d (1 / 500) A → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 13 ≤ p → ¬ galois_equivariant_torsion_embedding W p →
      ht (j_invariant_variant W) ≤ 100 * curve_conductor_height W + 50 * |A| * (1 + log |(discr F : ℝ)|) + 3000) ∧
  ∀ K : ℕ, 1 ≤ K → abc_inequality (1 / 500) K → ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 →
    IsCoprime W.Δ W.c₄ → 3 ^ 350 * K ^ 7 ≤ curve_radical_bound W → p.Prime → 13 ≤ p →
      galois_equivariant_torsion_embedding (W.baseChange ℚ) p

def auxiliary_polynomial_height_bound_valuation_height_bounds_5 (d : ℕ) (ε : ℝ) (e H : ℕ) (C : ℝ) : Prop :=
  ∃ (G : MvPolynomial (Fin 5 × Fin 2) ℤ) (e' : ℕ), e' ≤ e ∧ weighted_homogeneous_polynomial_cross_ratio_and_torsion_bounds G e' ∧
    ∑ m ∈ G.support, (G.coeff m).natAbs ≤ H ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin 5 → Fin 2 → F, pairwise_nondegenerate x →
      MvPolynomial.aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (permuted_cross_product_inverse x) ≤ non_unit_prime_height_sum x + ε * log_height_one_sum x + log |(discr F : ℝ)| + C

def main_conclusion_statement_valuation_height_bounds_5 : Prop :=
  ∀ (ε C : ℝ) (e H : ℕ), 0 < ε → ε ≤ 1 / 10 ^ 4 → (∀ d ≤ 24, auxiliary_polynomial_height_bound_valuation_height_bounds_5 d ε e H C) →
    ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ G.IsWeightedHomogeneous ![2, 3, 4] w ∧
      w ≤ 2400 * e ∧ ∑ m ∈ G.support, (G.coeff m).natAbs ≤ (H + 2) ^ 600 * (e + 2) ^ (10 ^ 5 * (e + 1)) ∧
      ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b →
        MvPolynomial.eval ![x, y, a] G ≠ 0 →
          (1 - 6000 * ε) * ((1 / 2) * log (max |(x : ℝ)| 1) +
            (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2))) ≤
            log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + |C| + 200

end valuation_height_bounds_4
