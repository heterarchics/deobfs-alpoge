module
public import Proofs.abc_bounded_height_conjecture
public import Proofs.diophantine_height_bounds_2

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module

def discriminant_radical_bound_valuation_height_bounds_5 (x k : ℤ) : ℕ := ∏ p ∈ k.natAbs.primeFactors, if (p : ℤ) ∣ x then p ^ 2 else p

def minimal_discriminant (W : WeierstrassCurve ℤ) : Prop :=
  ∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
    W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|

def curve_radical_bound (W : WeierstrassCurve ℤ) : ℕ := discriminant_radical_bound_valuation_height_bounds_5 W.c₄ W.Δ

def no_high_power_divisibility (x y : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ x ∧ (p : ℤ) ^ 6 ∣ y)

def abc_conjecture_weak : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 →
    |(x : ℝ)| ≤ C * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (2 + δ)

def fermat_over_q_implies_abc_valuation_height_bounds_5_2 : Prop := full_assumptions_bundle_extended → abc_conjecture_weak

def strong_abc_with_radical : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 → no_high_power_divisibility x y →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ≤
      C * (discriminant_radical_bound_valuation_height_bounds_5 x (x ^ 3 - y ^ 2) : ℝ) ^ (6 + δ)

def fermat_over_q_implies_strong_abc_valuation_height_bounds_5_2 : Prop := full_assumptions_bundle_extended → strong_abc_with_radical

def discriminant_bound_by_radical : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → minimal_discriminant W →
    (|W.Δ| : ℝ) ≤ C * (curve_radical_bound W : ℝ) ^ (6 + δ)

def fermat_over_q_implies_discriminant_bound_valuation_height_bounds_5_3 : Prop := full_assumptions_bundle_extended → discriminant_bound_by_radical

def curve_height_bound_by_radical : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → minimal_discriminant W →
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) ≤ C * (curve_radical_bound W : ℝ) ^ (6 + δ)

def abc_conjecture_implies_curve_height_bound : Prop := full_assumptions_bundle_extended → curve_height_bound_by_radical

def finitely_many_c4_c6_pairs_bounded : Prop :=
  ∀ X : ℕ, {q : ℤ × ℤ | ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ minimal_discriminant W ∧
    curve_radical_bound W ≤ X ∧ q = (W.c₄, W.c₆)}.Finite

section NumberField

variable {F : Type} [Field F] [NumberField F]

def valuation_le_exp_neg_n (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) : Prop :=
  v.valuation F x ≤ WithZero.exp (-(n : ℤ))

noncomputable def local_deficiency (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ := -WithZero.log (v.valuation F x)

def minimal_at_v (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  valuation_le_exp_neg_n v W.a₁ 0 ∧ valuation_le_exp_neg_n v W.a₂ 0 ∧ valuation_le_exp_neg_n v W.a₃ 0 ∧ valuation_le_exp_neg_n v W.a₄ 0 ∧ valuation_le_exp_neg_n v W.a₆ 0

def minimal_model_at_v_valuation_height_bounds_5 (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F) : Prop :=
  (∃ C : WeierstrassCurve.VariableChange F, W' = C • W) ∧ minimal_at_v v W'

noncomputable def reduction_level (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  sInf {n : ℕ | ∃ W', minimal_model_at_v_valuation_height_bounds_5 v W W' ∧ ¬ valuation_le_exp_neg_n v W'.Δ (n + 1)}

open scoped Classical in
noncomputable def reduction_type_at_v (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  if reduction_level v W = 0 then 0
  else if ∃ W', minimal_model_at_v_valuation_height_bounds_5 v W W' ∧ ¬ valuation_le_exp_neg_n v W'.Δ (reduction_level v W + 1) ∧ ¬ valuation_le_exp_neg_n v W'.c₄ 1 then 1
  else 2

noncomputable def naive_height (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (reduction_level v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

noncomputable def conductor_height_valuation_height_bounds_5 (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (reduction_type_at_v v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

def j_invariant_variant (W : WeierstrassCurve F) : F := W.c₄ ^ 3 / W.Δ

end NumberField

def height_bound_with_delta : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naive_height W ≤ (6 + δ) * conductor_height_valuation_height_bounds_5 W + A * (1 + log |(discr F : ℝ)|)

def main_theorem_parametrization_implies_height_bound : Prop := separating_polynomial_property_bounded_degree_variety_conjectures → height_bound_with_delta

def height_bound_normalized : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naive_height W ≤ (6 + δ) * (conductor_height_valuation_height_bounds_5 W + log |(discr F : ℝ)| / d) + C

def normalized_bound_implies_uniform_height_bound : Prop := uniform_height_bound_exists_diophantine_approximation_height_bounds → height_bound_normalized

def j_invariant_height_bound_valuation_height_bounds_5_2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (j_invariant_variant W) ≤ (6 + δ) * conductor_height_valuation_height_bounds_5 W + A * (1 + log |(discr F : ℝ)|)

def conjecture_a_implies_finite_sum_equivalence : Prop := separating_polynomial_property_bounded_degree_variety_conjectures → j_invariant_height_bound_valuation_height_bounds_5_2

def height_bound_on_weierstrass_curves : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (j_invariant_variant W) ≤ (6 + δ) * (conductor_height_valuation_height_bounds_5 W + log |(discr F : ℝ)| / d) + C

def uniform_bound_implies_weierstrass_height_bound : Prop := uniform_height_bound_exists_diophantine_approximation_height_bounds → height_bound_on_weierstrass_curves

def finite_j_invariants_with_good_reduction : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))),
    {j : F | ∃ W : WeierstrassCurve F, W.Δ ≠ 0 ∧ j = j_invariant_variant W ∧ ∀ v ∉ S, reduction_level v W = 0}.Finite

def j_invariant_bound_implies_finiteness : Prop := j_invariant_height_bound_valuation_height_bounds_5_2 → finite_j_invariants_with_good_reduction

def abc_inequality_variant (ε K : ℝ) : Prop :=
  ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b = c →
    ((max (max |a| |b|) |c| : ℤ) : ℝ) ≤ K * (Int.gcd a b : ℝ) *
      (radical_diophantine_approximation_height_bounds ((a / (Int.gcd a b : ℤ)) * (b / (Int.gcd a b : ℤ)) * (c / (Int.gcd a b : ℤ))).natAbs : ℝ) ^ (1 + ε)

def abc_inequality_implies_abc_variant : Prop := ∀ ε K : ℝ, abc_inequality ε K → abc_inequality_variant ε K

def hall_conjecture_inequality_valuation_height_bounds_5_3 (ε K : ℝ) : Prop :=
  ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ^ ((1 - 5 * ε) / 6) ≤
      K * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (1 + ε)

def abc_implies_hall : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → abc_inequality_variant ε K → hall_conjecture_inequality_valuation_height_bounds_5_3 ε K

def hall_conjecture_implies_abc_weak : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∃ K : ℝ, hall_conjecture_inequality_valuation_height_bounds_5_3 ε K) → abc_conjecture_weak

def hall_conjecture_with_radical_inequality (ε K : ℝ) : Prop :=
  ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 → no_high_power_divisibility x y →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ^ ((1 - 5 * ε) / 6) ≤
      K * (discriminant_radical_bound_valuation_height_bounds_5 x (x ^ 3 - y ^ 2) : ℝ) ^ (1 + ε)

def abc_implies_hall_with_radical : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → abc_inequality_variant ε K → hall_conjecture_with_radical_inequality ε K

def hall_radical_implies_opaque_strong_abc : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∃ K : ℝ, hall_conjecture_with_radical_inequality ε K) → strong_abc_with_radical

def bounded_sixth_power_divisor : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → minimal_discriminant W → ∀ u : ℕ, 0 < u →
    (u : ℤ) ^ 4 ∣ W.c₄ → (u : ℤ) ^ 6 ∣ W.c₆ → u ≤ 6

def curve_coefficient_bound_via_hall (ε K : ℝ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → minimal_discriminant W →
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤
      6 ^ 12 * (K * (36 * (curve_radical_bound W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε))

def hall_implies_curve_bound_valuation_height_bounds_5_2 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → bounded_sixth_power_divisor → hall_conjecture_with_radical_inequality ε K → curve_coefficient_bound_via_hall ε K

def epsilon_approximation_implies_curve_height_bound_valuation_height_bounds_5_2 : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∃ K : ℝ, curve_coefficient_bound_via_hall ε K) → curve_height_bound_by_radical

def main_implies_conclusion_a : Prop := curve_height_bound_by_radical → discriminant_bound_by_radical

def main_implies_conclusion_b : Prop := curve_height_bound_by_radical → finitely_many_c4_c6_pairs_bounded

section section_name_48

variable {F : Type} [Field F] [NumberField F]

noncomputable def normalized_valuation_delta (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  (local_deficiency v W.Δ - reduction_level v W) / 12

noncomputable def adjusted_c4_valuation (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  local_deficiency v W.c₄ - 4 * normalized_valuation_delta v W

noncomputable def adjusted_c6_valuation (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  local_deficiency v W.c₆ - 6 * normalized_valuation_delta v W

noncomputable def local_height_bound_valuation_height_bounds_5 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  min (3 * adjusted_c4_valuation v W) (min (2 * adjusted_c6_valuation v W) (reduction_level v W + local_deficiency v (1728 : F)))

end section_name_48

def valuation_divisibility_condition_valuation_height_bounds_5_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F),
    W.Δ ≠ 0 → minimal_model_at_v_valuation_height_bounds_5 v W W' → ¬ valuation_le_exp_neg_n v W'.Δ (reduction_level v W + 1) → ∀ t : ℕ,
      valuation_le_exp_neg_n v W'.c₄ (4 * t) → valuation_le_exp_neg_n v W'.c₆ (6 * t) → valuation_le_exp_neg_n v (6 : F) t

open scoped Classical in
def local_bound_inequality : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F),
    W.Δ ≠ 0 → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
      local_height_bound_valuation_height_bounds_5 v W + (if v.valuation F (j_invariant_variant W / 1728) ≠ 1 ∨
          v.valuation F (j_invariant_variant W / 1728 - 1) ≠ 1 then 1 else 0) ≤
        adjusted_c4_valuation v W + adjusted_c6_valuation v W + reduction_type_at_v v W + 4 * local_deficiency v (6 : F)

def divisibility_implies_local_bound : Prop := valuation_divisibility_condition_valuation_height_bounds_5_2 → local_bound_inequality

def global_height_bounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
    naive_height W ≤ ht (j_invariant_variant W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (local_height_bound_valuation_height_bounds_5 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ∧
    3 * ((∑ᶠ v : HeightOneSpectrum (𝓞 F), (adjusted_c4_valuation v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F) ≤ ht (j_invariant_variant W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (local_height_bound_valuation_height_bounds_5 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ∧
    2 * ((∑ᶠ v : HeightOneSpectrum (𝓞 F), (adjusted_c6_valuation v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F) ≤ ht (j_invariant_variant W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (local_height_bound_valuation_height_bounds_5 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F + log 2

def degenerate_curve_height_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → (W.c₄ = 0 ∨ W.c₆ = 0) →
    naive_height W ≤ 5 * conductor_height_valuation_height_bounds_5 W + 12 * log 6

def height_bound_with_error_term_valuation_height_bounds_5 (d : ℕ) (ε A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
    (1 - 5 * ε) / 6 * max (naive_height W) (ht (j_invariant_variant W) - log 1728) ≤
      (1 + ε) * (conductor_height_valuation_height_bounds_5 W + 8) + A * (1 + log |(discr F : ℝ)|)

def epsilon_bound_derivation : Prop :=
  ∀ (d : ℕ) (ε A : ℝ), 0 < ε → ε < 1 / 5 → tale_point_data d ε A → local_bound_inequality → global_height_bounds → degenerate_curve_height_bound →
    height_bound_with_error_term_valuation_height_bounds_5 d ε A

def height_bound_with_constant_valuation_height_bounds_5 (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
    (1 - 5 * ε) / 6 * max (naive_height W) (ht (j_invariant_variant W) - log 1728) ≤
      (1 + ε) * (conductor_height_valuation_height_bounds_5 W + 8 + log |(discr F : ℝ)| / d) + C

def constant_bound_derivation : Prop :=
  ∀ (d : ℕ) (ε C : ℝ), 0 < ε → ε < 1 / 5 → height_bound_property_diophantine_approximation_height_bounds d ε C → local_bound_inequality → global_height_bounds →
    degenerate_curve_height_bound → height_bound_with_constant_valuation_height_bounds_5 d ε C

def epsilon_approximation_implies_height_and_j_invariant_bounds : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∀ d : ℕ, ∃ A : ℝ, height_bound_with_error_term_valuation_height_bounds_5 d ε A) → height_bound_with_delta ∧ j_invariant_height_bound_valuation_height_bounds_5_2

def epsilon_approximation_implies_normalized_and_weierstrass_height_bounds : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∀ d : ℕ, ∃ C : ℝ, height_bound_with_constant_valuation_height_bounds_5 d ε C) →
    height_bound_normalized ∧ height_bound_on_weierstrass_curves

end valuation_height_bounds_3
