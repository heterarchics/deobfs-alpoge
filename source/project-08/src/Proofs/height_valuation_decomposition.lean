module
public import Proofs.log_height_valuation

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_valuation_decomposition

open NumberField IsDedekindDomain Real Module diophantine_approximation_height_bounds Height

open scoped Classical

def valuation_le_iff_val_ge_zero_height_valuation_decomposition_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F), x ≠ 0 →
    (v.valuation F x ≤ 1 ↔ 0 ≤ local_deficiency v x) ∧ (v.valuation F x = 1 ↔ local_deficiency v x = 0) ∧
      (v.valuation F x < 1 ↔ 0 < local_deficiency v x)

def valuation_multiplicative_height_valuation_decomposition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F), x ≠ 0 → y ≠ 0 →
    local_deficiency v (x * y) = local_deficiency v x + local_deficiency v y

def valuation_ultrametric : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F), x ≠ 0 → y ≠ 0 →
    x ≠ y → min (local_deficiency v x) (local_deficiency v y) ≤ local_deficiency v (x - y) ∧
      (local_deficiency v x ≠ local_deficiency v y → local_deficiency v (x - y) = min (local_deficiency v x) (local_deficiency v y))

def good_reduction_coefficients : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F),
    minimal_at_v v W → v.valuation F W.c₄ ≤ 1 ∧ v.valuation F W.c₆ ≤ 1 ∧ v.valuation F W.Δ ≤ 1

def j_invariant_formulas_height_valuation_decomposition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    W.j / 1728 = W.c₄ ^ 3 / (1728 * W.Δ) ∧ W.j / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ)

def triple_product_vanishes_height_valuation_decomposition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    [W.IsElliptic], good_reduction_at_v_height_valuation_decomposition v W → v.valuation F (6 : F) = 1 → W.j ≠ 0 → W.j ≠ 1728 →
      local_point_contribution (1 / 3) (1 / 2) 0 v (W.j / 1728) = 0

def sum_heights_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), (if v.valuation F (6 : F) < 1 then 1 else 0) * local_height_weight v) ≤
      finrank ℚ F * log 6

def finite_exceptional_height_spectrum : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    {v : HeightOneSpectrum (𝓞 F) | ¬ good_reduction_at_v_height_valuation_decomposition v W}.Finite

def j_invariant_height_bound_height_valuation_decomposition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    W.j ≠ 0 → W.j ≠ 1728 → naive_height_function (1 / 3) (1 / 2) 0 (W.j / 1728) ≤ conductor_height_height_valuation_decomposition W + log 6

def height_div_1728_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), ht y ≤ ht (y / 1728) + log 1728

def implication_chain_one_height_valuation_decomposition : Prop :=
  valuation_le_iff_val_ge_zero_height_valuation_decomposition_2 → valuation_multiplicative_height_valuation_decomposition → good_reduction_coefficients → j_invariant_formulas_height_valuation_decomposition → triple_product_vanishes_height_valuation_decomposition

def implication_chain_two_height_valuation_decomposition : Prop := valuation_le_iff_val_ge_zero_height_valuation_decomposition_2 → positive_part_log_height_bound → log_height_of_rational_integer → sum_heights_bound

def implication_chain_3_height_valuation_decomposition : Prop :=
  valuation_le_iff_val_ge_zero_height_valuation_decomposition_2 → finite_nonzero_valuations → finite_exceptional_height_spectrum

def implication_chain_4_height_valuation_decomposition : Prop :=
  valuation_le_iff_val_ge_zero_height_valuation_decomposition_2 → finite_nonzero_valuations → triple_product_vanishes_height_valuation_decomposition → sum_heights_bound → finite_exceptional_height_spectrum → j_invariant_height_bound_height_valuation_decomposition

def implication_chain_5_height_valuation_decomposition : Prop := log_height_of_rational_integer → height_div_1728_bound

def implication_chain_six_height_valuation_decomposition : Prop :=
  j_invariant_height_bound_height_valuation_decomposition → height_div_1728_bound → log_height_of_rational_integer → height_bound_with_discriminant_term → elliptic_curve_j_height_bound

def elliptic_curve_height_bound_implication_chain : Prop :=
  j_invariant_height_bound_height_valuation_decomposition → height_div_1728_bound → log_height_of_rational_integer → height_bound_with_multiplicative_constant → elliptic_curve_j_height_bound_multiplicative

end bounded_height_framework.height_valuation_decomposition
