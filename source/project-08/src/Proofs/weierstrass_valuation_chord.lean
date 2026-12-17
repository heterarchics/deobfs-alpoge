module

public import Proofs.weierstrass_torsion_height

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

def weierstrass_chord_product_sq {K : Type} [Field K] (W : WeierstrassCurve K) (x y : K) : K :=
  (x * y) ^ 2 - W.b₄ * (x * y) - W.b₆ * (x + y) - W.b₈

def weierstrass_chord_sum_expr {K : Type} [Field K] (W : WeierstrassCurve K) (x y : K) : K :=
  2 * (x + y) * (x * y) + W.b₂ * (x * y) + W.b₄ * (x + y) + W.b₆

def valuation_addition_general_property_valuation_height_bounds_5_2 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    ∀ (P Q : W.toAffine.Point), P ≠ 0 → Q ≠ 0 → ∀ s t u a b : ℝ,
      s = v (weierstrass_chord_product_sq W (P.xRep 0) (Q.xRep 0)) → t = v (weierstrass_chord_sum_expr W (P.xRep 0) (Q.xRep 0)) →
      u = v (P.xRep 0 - Q.xRep 0) ^ 2 → a = v ((P + Q).xRep 0) → b = v ((P - Q).xRep 0) →
        (∀ r : ℝ, 0 < r → 0 < u → s = r ^ 2 * u → t ≤ r * u → a = r ∧ b = r) ∧
        (∀ r : ℝ, 0 < r → 0 < u → s ≤ r ^ 2 * u → t ≤ r * u → a ≤ r ∧ b ≤ r) ∧
        (0 < u → s * u < t ^ 2 → ({a, b} : Multiset ℝ) = {t / u, s / t}) ∧
        (u = 0 → 0 < t → ({a, b} : Multiset ℝ) = {1, s / t}) ∧
        (0 < s → t ≤ s → u ≤ s → 1 ≤ a ∧ 1 ≤ b)

def valuation_xcoord_multiset_identity {K : Type} [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    (P Q : W.toAffine.Point) : Prop :=
  ({local_height_point v W (P + Q), local_height_point v W (P - Q)} : Multiset ℝ) =
    {min (local_height_point v W P) (local_height_point v W Q) / max (local_height_point v W P) (local_height_point v W Q),
      max (local_height_point v W P * local_height_point v W Q)
        (v W.b₈ / (local_height_point v W P * local_height_point v W Q))}

def valuation_case_large_small : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    minimal_model_condition v W → ∀ P Q : W.toAffine.Point, 1 ≤ v (P.xRep 0) → v (Q.xRep 0) < 1 →
      valuation_xcoord_multiset_identity v W P Q

def valuation_case_small_bounded : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    minimal_model_condition v W → ∀ P Q : W.toAffine.Point, v (P.xRep 0) < 1 → v (Q.xRep 0) ≤ √(v W.b₈) →
      valuation_xcoord_multiset_identity v W P Q

def valuation_case_intermediate : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    minimal_model_condition v W → ∀ P Q : W.toAffine.Point, √(v W.b₈) < v (Q.xRep 0) →
      v (Q.xRep 0) ≤ v (P.xRep 0) → v (P.xRep 0) < 1 → valuation_xcoord_multiset_identity v W P Q

def general_implies_large_small : Prop := valuation_addition_general_property_valuation_height_bounds_5_2 → valuation_case_large_small

def general_implies_small_bounded : Prop := valuation_addition_general_property_valuation_height_bounds_5_2 → valuation_case_small_bounded

def valuation_addition_implies_intermediate_case : Prop := valuation_addition_general_property_valuation_height_bounds_5_2 → valuation_case_intermediate

def implication_three_to_four : Prop := valuation_case_large_small → valuation_case_small_bounded → valuation_case_intermediate → local_height_addition_formula

def additive_sequence_bound : Prop :=
  ∀ (n : ℝ) (p : ℕ) (i : ℕ → ℝ), 0 < n → p.Prime → 3 ≤ p → i 0 = 0 → i p = 0 → 0 ≤ i 1 →
    i 1 ≤ n / 2 → (∀ k, ({i (k + 2), i k} : Multiset ℝ) =
      {|i (k + 1) - i 1|, min (i (k + 1) + i 1) (n - (i (k + 1) + i 1))}) →
      (∀ k, i k = 0) ∨ ((∀ k ∈ Finset.Ico 1 p, 0 < i k ∧ i k < n / 2) ∧
        4 * p * ∑ k ∈ Finset.Ico 1 p, i k = ((p : ℝ) ^ 2 - 1) * n)

def multiplicative_sequence_bound : Prop :=
  ∀ (β : ℝ) (p : ℕ) (f : ℕ → ℝ), 0 < β → β < 1 → p.Prime → 3 ≤ p → f 0 = 1 → f p = 1 →
    (∀ k, √β ≤ f k ∧ f k ≤ 1) → (∀ k, ({f (k + 2), f k} : Multiset ℝ) =
      {min (f (k + 1)) (f 1) / max (f (k + 1)) (f 1),
        max (f (k + 1) * f 1) (β / (f (k + 1) * f 1))}) →
      (∀ k, f k = 1) ∨ ((∀ k ∈ Finset.Ico 1 p, √β < f k ∧ f k < 1) ∧
        (∏ k ∈ Finset.Ico 1 p, f k) ^ (4 * p) = β ^ (p ^ 2 - 1))

def additive_implies_multiplicative : Prop := additive_sequence_bound → multiplicative_sequence_bound

def local_height_and_multiplicative_bound_imply_torsion_height : Prop := local_height_addition_formula → multiplicative_sequence_bound → torsion_local_height_bound

def weierstrass_point_map_commutes_valuation_height_bounds_5_2 : Prop :=
  ∀ (F K K' : Type) [Field F] [Field K] [Field K'] [Algebra F K] [Algebra F K']
    (W : WeierstrassCurve F) (f : K →ₐ[F] K') (p : ℕ) (T : (W.baseChange K).toAffine.Point),
      division_polynomial_product (W.baseChange K') p (Affine.Point.map (W' := W) f T) =
        f (division_polynomial_product (W.baseChange K) p T)

def weierstrass_variable_change_invariance : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (C : VariableChange K),
    ∃ e : (C • W).toAffine.Point ≃+ W.toAffine.Point, ∀ (p : ℕ) (T : (C • W).toAffine.Point),
      p.Prime → addOrderOf T = p → division_polynomial_product W p (e T) = division_polynomial_product (C • W) p T

def x_scaling_implies_variable_change_invariance : Prop := variable_change_x_scaling → weierstrass_variable_change_invariance

def nonarchimedean_valuation_bound_valuation_height_bounds_5_2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K), IsNonarchimedean v → W.Δ ≠ 0 →
    ∀ (p : ℕ) (T : W.toAffine.Point), p.Prime → 3 ≤ p → addOrderOf T = p →
      (v (j_invariant_variant W) ≤ 1 → v 6 ^ (12 * (p - 1)) ≤ v (division_polynomial_product W p T)) ∧
      (1 < v (j_invariant_variant W) → v (j_invariant_variant W) ^ (p - 1) ≤ v (division_polynomial_product W p T) ∨
        v (division_polynomial_product W p T) ^ p * v (j_invariant_variant W) ^ (p - 1) = 1)

def chain_to_valuation_bound_valuation_height_bounds_5 : Prop := weierstrass_variable_change_invariance → torsion_local_height_bound → discriminant_torsion_bound → nonarchimedean_valuation_bound_valuation_height_bounds_5_2

def height_one_spectrum_valuation_power_form : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
    ∃ (v : AbsoluteValue (AlgebraicClosure F) ℝ) (q : ℝ), IsNonarchimedean v ∧ 1 < q ∧
      ∀ x : F, x ≠ 0 → v (algebraMap F (AlgebraicClosure F) x) = q ^ (-local_deficiency w x)

def valuation_bound_rho_in_terms_of_j {F : Type} [Field F] [NumberField F] (p : ℕ) (j ρ : F)
    (w : HeightOneSpectrum (𝓞 F)) : Prop :=
  (0 ≤ local_deficiency w j → local_deficiency w ρ ≤ 12 * (p - 1) * local_deficiency w (6 : F)) ∧
  (local_deficiency w j < 0 → local_deficiency w ρ ≤ (p - 1) * local_deficiency w j ∨ p * local_deficiency w ρ = -(p - 1) * local_deficiency w j)

def weierstrass_abc_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : weierstrass_points_algebraic_closure W)
    (ρ : F), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    algebraMap F (AlgebraicClosure F) ρ = division_polynomial_product (W.baseChange (AlgebraicClosure F)) p T →
      ρ ≠ 0 ∧ ∀ w, valuation_bound_rho_in_terms_of_j p (j_invariant_variant W) ρ w

def chain_to_weierstrass_abc : Prop := height_one_spectrum_valuation_power_form → discriminant_torsion_bound → nonarchimedean_valuation_bound_valuation_height_bounds_5_2 → weierstrass_abc_bound

def functoriality_and_abc_imply_global_torsion_height : Prop := weierstrass_point_map_commutes_valuation_height_bounds_5_2 → weierstrass_abc_bound → global_torsion_height_bound_valuation_height_bounds_5_3

end valuation_height_bounds_4
