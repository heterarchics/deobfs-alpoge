module
public import Proofs.faltings_height_weierstrass

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

section NumberField

variable {F : Type} [Field F] [NumberField F]

abbrev weierstrass_points_algebraic_closure (W : WeierstrassCurve F) : Type :=
  (W.baseChange (AlgebraicClosure F)).toAffine.Point

noncomputable def galois_action_morphism_group (W : WeierstrassCurve F) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    weierstrass_points_algebraic_closure W →+ weierstrass_points_algebraic_closure W :=
  Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

def full_p_torsion_embedding (W : WeierstrassCurve F) (p : ℕ) (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) : Prop :=
  Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range

def galois_equivariant_torsion_embedding (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e, full_p_torsion_embedding W p e ∧ ∀ g : SL(2, ZMod p), ∃ σ, ∀ v,
    galois_action_morphism_group W σ (e v) = e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

noncomputable def j_point_height (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

noncomputable def curve_conductor_height (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : kodaira_type_indicator v W = 2), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

end NumberField

def j_height_bound_conjecture_valuation_height_bounds_5 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    3 ≤ p → ¬ galois_equivariant_torsion_embedding W p → j_point_height (j_invariant_variant W) ≤ 2 / (p + 1) * ht (j_invariant_variant W) + C

def height_bound_by_conductor_valuation_height_bounds_5_3 : Prop :=
  ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 13 ≤ p → ¬ galois_equivariant_torsion_embedding W p →
      ht (j_invariant_variant W) ≤ 85 * curve_conductor_height W + A * (1 + log |(discr F : ℝ)|)

def finiteness_of_good_reduction_j : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))),
    {j : F | ∃ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 ∧ j = j_invariant_variant W ∧ (∀ v ∉ S, kodaira_type_indicator v W ≤ 1) ∧
      p.Prime ∧ 13 ≤ p ∧ ¬ galois_equivariant_torsion_embedding W p}.Finite

def main_consequence_package_valuation_height_bounds_5 : Prop := separating_polynomial_property_bounded_degree_variety_conjectures → height_bound_by_conductor_valuation_height_bounds_5_3 ∧ finiteness_of_good_reduction_j

noncomputable def division_polynomial_product {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : K :=
  (∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial W ((k • T).xRep 0)) ^ 2 / W.Δ ^ (p - 1)

def variable_change_x_scaling : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (C : VariableChange K),
    ∃ e : (C • W).toAffine.Point ≃+ W.toAffine.Point, ∀ P, P ≠ 0 →
      (e P).xRep 0 = (C.u : K) ^ 2 * P.xRep 0 + C.r

noncomputable def local_height_point {K : Type} [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    (P : W.toAffine.Point) : ℝ := max (min (v (P.xRep 0)) 1) √(v W.b₈)

def minimal_model_condition {K : Type} [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) : Prop :=
  v W.b₂ = 1 ∧ v W.b₄ ≤ v W.b₈ ∧ v W.b₆ ≤ v W.b₈ ∧ v W.b₈ < 1 ∧ W.b₈ ≠ 0

def local_height_addition_formula : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    minimal_model_condition v W → ∀ (P Q : W.toAffine.Point) (s t : ℝ), s = local_height_point v W P →
      t = local_height_point v W Q → ({local_height_point v W (P + Q), local_height_point v W (P - Q)} : Multiset ℝ) =
        {min s t / max s t, max (s * t) (v W.b₈ / (s * t))}

def torsion_local_height_bound : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    minimal_model_condition v W → ∀ (p : ℕ) (T : W.toAffine.Point), p.Prime → 3 ≤ p → addOrderOf T = p →
      1 ≤ v (division_polynomial_product W p T) * v W.b₈ ^ (p - 1) ∨ v (division_polynomial_product W p T) ^ p = v W.b₈ ^ (p - 1)

def addition_implies_torsion_bound : Prop := local_height_addition_formula → torsion_local_height_bound

def discriminant_torsion_bound : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    W.Δ ≠ 0 → v W.b₂ ≤ 1 → v W.b₄ ≤ 1 → v W.b₆ ≤ 1 → v W.b₈ ≤ 1 →
    ∀ (p : ℕ) (T : W.toAffine.Point), p.Prime → 3 ≤ p → addOrderOf T = p →
      v W.Δ ^ (p - 1) ≤ v (division_polynomial_product W p T)

def global_torsion_height_bound_valuation_height_bounds_5_3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p → division_polynomial_product W p T ≠ 0 ∧
      ∀ w : HeightOneSpectrum (𝓞 L),
        (0 ≤ valuation_log_at w (j_invariant_variant W) → valuation_log_at w (division_polynomial_product W p T) ≤ 12 * (p - 1) * valuation_log_at w (6 : L)) ∧
        (valuation_log_at w (j_invariant_variant W) < 0 → valuation_log_at w (division_polynomial_product W p T) ≤ (p - 1) * valuation_log_at w (j_invariant_variant W) ∨
          p * valuation_log_at w (division_polynomial_product W p T) = -(p - 1) * valuation_log_at w (j_invariant_variant W))

def main_torsion_implication : Prop := variable_change_x_scaling → torsion_local_height_bound → discriminant_torsion_bound → global_torsion_height_bound_valuation_height_bounds_5_3

def weierstrass_parametrization_surjective : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), period_pair_matches_invariants W L →
    ∃ φ : ℂ →+ W.toAffine.Point, Function.Surjective φ ∧ (∀ z, φ z = 0 ↔ z ∈ L.lattice) ∧
      ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12

def uniformization_from_finiteness_valuation_height_bounds_5_3 : Prop := weierstrass_p_surjectivity_and_fiber_structure → weierstrass_parametrization_surjective

def lattice_index_discriminant_relation : Prop :=
  ∀ (L L' : PeriodPair) (s : Finset ℂ), L.lattice ≤ L'.lattice → Even s.card →
    (∀ t ∈ s, t ∈ L'.lattice ∧ t ∉ L.lattice) → (∀ t ∈ s, ∀ t' ∈ s, t - t' ∈ L.lattice → t = t') →
    (∀ z ∈ L'.lattice, z ∈ L.lattice ∨ ∃ t ∈ s, z - t ∈ L.lattice) →
      (L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2) * (∏ t ∈ s, L.derivWeierstrassP t) ^ 4 =
        (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) ^ (s.card + 1)

def lattice_discriminant_from_finiteness : Prop := weierstrass_p_surjectivity_and_fiber_structure → lattice_index_discriminant_relation

def discriminant_lower_bound_valuation_height_bounds_5_4 : Prop :=
  ∃ C : ℝ, ∀ (L : PeriodPair) (ρ : ℝ), 0 < ρ → (∀ ω ∈ L.lattice, ω ≠ 0 → ρ ≤ ‖ω‖) →
    ‖L.g₂ ^ 3 - 27 * L.g₃ ^ 2‖ ≤ C / ρ ^ 12

def p_torsion_product_formula_valuation_height_bounds_5_3 : Prop :=
  ∃ C : ℝ, ∀ (W : WeierstrassCurve ℂ) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    (∀ T : W.toAffine.Point, addOrderOf T = p →
      1 ≤ C * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖division_polynomial_product W p T‖) ∧
    ∃ s : Finset W.toAffine.Point, (∀ T, T ∈ s ↔ addOrderOf T = p) ∧ s.card = p ^ 2 - 1 ∧
      (p : ℂ) ^ (12 * (p - 1)) * ∏ T ∈ s, division_polynomial_product W p T = 1

def main_torsion_theorem_conditional : Prop :=
  existence_of_period_pair_valuation_height_bounds_5_2 → weierstrass_parametrization_surjective → lattice_index_discriminant_relation → discriminant_lower_bound_valuation_height_bounds_5_4 → lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2 →
    p_torsion_product_formula_valuation_height_bounds_5_3

def p_torsion_product_number_field_valuation_height_bounds_5_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    3 ≤ p → ∃ e, full_p_torsion_embedding W p e ∧ (p : AlgebraicClosure F) ^ (12 * (p - 1)) *
      ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), division_polynomial_product _ p (e v) = 1

def number_field_torsion_from_complex : Prop := p_torsion_product_formula_valuation_height_bounds_5_3 → p_torsion_product_number_field_valuation_height_bounds_5_3

def galois_group_eigenvalue_or_full : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p))), p ∣ Nat.card G →
    (∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ ∀ g ∈ G, ∃ c : ZMod p,
      (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = c • v) ∨
    ∀ g : SL(2, ZMod p), (g : GL (Fin 2) (ZMod p)) ∈ G

def height_bound_galois_stable_torsion : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : weierstrass_points_algebraic_closure W), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    (∀ σ, galois_action_morphism_group W σ T ∈ AddSubgroup.zmultiples T) →
      j_point_height (j_invariant_variant W) ≤ 2 / (p + 1) * ht (j_invariant_variant W) + C

def height_bound_from_torsion_products : Prop := global_torsion_height_bound_valuation_height_bounds_5_3 → p_torsion_product_formula_valuation_height_bounds_5_3 → height_bound_galois_stable_torsion

def height_bound_intermediate_field_valuation_height_bounds_5 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (L : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    FiniteDimensional F L → IsGalois F L → ¬ p ∣ finrank F L →
    (∀ σ ∈ L.fixingSubgroup, ∀ T : weierstrass_points_algebraic_closure W, p • T = 0 → galois_action_morphism_group W σ T = T) →
      j_point_height (j_invariant_variant W) ≤ 1 / p * ht (j_invariant_variant W) + C

def intermediate_field_height_from_number_field_torsion : Prop := global_torsion_height_bound_valuation_height_bounds_5_3 → p_torsion_product_number_field_valuation_height_bounds_5_3 → height_bound_intermediate_field_valuation_height_bounds_5

def main_height_theorem_conditional : Prop :=
  p_torsion_product_number_field_valuation_height_bounds_5_3 → galois_group_eigenvalue_or_full → height_bound_galois_stable_torsion → height_bound_intermediate_field_valuation_height_bounds_5 → j_height_bound_conjecture_valuation_height_bounds_5

def height_decomposition_bound_valuation_height_bounds_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    conductor_height_valuation_height_bounds_5 W ≤ j_point_height (j_invariant_variant W) + 2 * curve_conductor_height W ∧ 0 ≤ curve_conductor_height W

def conjunction_of_height_and_finiteness : Prop :=
  j_height_bound_conjecture_valuation_height_bounds_5 → height_decomposition_bound_valuation_height_bounds_5 → j_invariant_height_bound_valuation_height_bounds_5_2 → height_bound_by_conductor_valuation_height_bounds_5_3 ∧ finiteness_of_good_reduction_j

def uniform_bound_for_weierstrass_property : Prop :=
  ∃ N₁ : ℕ, ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → N₁ ≤ curve_radical_bound W →
    p.Prime → 13 ≤ p → galois_equivariant_torsion_embedding (W.baseChange ℚ) p

def implies_uniform_bound_from_height_and_radical : Prop := j_height_bound_conjecture_valuation_height_bounds_5 → curve_height_bound_by_radical → uniform_bound_for_weierstrass_property

def abc_implies_uniform_bound : Prop := abc_conjecture → uniform_bound_for_weierstrass_property

end valuation_height_bounds_4
