module
public import Proofs.hecke_period_lattice

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

noncomputable def squared_norm_integral (g : ℍ → ℂ) (s : Set ℍ) : ℝ≥0∞ :=
  ∫⁻ z in ((↑) : ℍ → ℂ) '' s, ‖g (ofComplex z)‖ₑ ^ 2

def horizon_strip_region (h Y : ℝ) : Set ℍ := {τ | 0 ≤ τ.re ∧ τ.re < h ∧ Y ≤ τ.im}

def sl2z_action_invariance_valuation_height_bounds_5_3 : Prop :=
  ∀ (g : ℍ → ℂ) (γ : SL(2, ℤ)) (s : Set ℍ), MeasurableSet (((↑) : ℍ → ℂ) '' s) →
    squared_norm_integral (g ∣[(2 : ℤ)] γ) s = squared_norm_integral g ((fun τ => γ • τ) '' s)

def fourier_series_integral_formula_valuation_height_bounds_5_3 : Prop :=
  ∀ (g : ℍ → ℂ) (h Y : ℝ) (b : ℕ → ℂ), 0 < h → 0 < Y → b 0 = 0 →
    (∀ τ : ℍ, HasSum (fun n : ℕ => b n * Function.Periodic.qParam h τ ^ n) (g τ)) →
      squared_norm_integral g (horizon_strip_region h Y) =
        ∑' n : ℕ, ENNReal.ofReal (h ^ 2 * ‖b n‖ ^ 2 * exp (-4 * π * n * Y / h) / (4 * π * n)) ∧
      squared_norm_integral g (horizon_strip_region h Y) ≠ ⊤

def dirichlet_kernel_interpolation : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M →
    coeffs_match_qexpansion f a → divisor_bound_coefficients a → ∀ Y : ℝ, 0 < Y →
      squared_norm_integral f (horizon_strip_region 1 Y) ≤ ENNReal.ofReal (C * Y ^ (-1 - δ))

def main_theorem_path_a_valuation_height_bounds_5_2 : Prop := fourier_series_integral_formula_valuation_height_bounds_5_3 → prime_power_epsilon_bounds → dirichlet_kernel_interpolation

def product_measure_concentration : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2), 1 ≤ M →
    ENNReal.ofReal (peterson_norm_squared f) =
      ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, squared_norm_integral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd ∧
    ENNReal.ofReal (peterson_norm_squared f) ≤ 2 * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      squared_norm_integral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M})

def main_theorem_path_b : Prop := fourier_series_integral_formula_valuation_height_bounds_5_3 → sl2z_action_invariance_valuation_height_bounds_5_3 → product_measure_concentration

def lattice_point_existence_valuation_height_bounds_5 : Prop :=
  ∀ (M : ℕ) (τ : ℍ) (c₀ d₀ : ℤ), 1 ≤ M → 1 / 2 ≤ τ.im → τ.im ≤ 2 * M →
    ∃ s : Finset (ℤ × ℤ), 2 * M ≤ s.card ∧ ∀ v ∈ s, v ≠ 0 ∧ v.1 ≡ c₀ [ZMOD M] ∧ v.2 ≡ d₀ [ZMOD M] ∧
      ‖(v.1 : ℂ) * τ + v.2‖ ^ 2 ≤ 8 * (M : ℝ) ^ 3 * τ.im

def coset_integral_bound : Prop :=
  ∀ (g : ℍ → ℂ) (Y : ℝ) (s : Set SL(2, ℤ)), Continuous g → (∀ τ : ℍ, g (ModularGroup.T • τ) = g τ) →
    (∀ γ ∈ s, ∀ γ' ∈ s, γ 1 = γ' 1 → γ = γ') →
      ∑' γ : s, squared_norm_integral (g ∣[(2 : ℤ)] (γ : SL(2, ℤ)))
        (ModularGroup.fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) ≤ 2 * squared_norm_integral g (horizon_strip_region 1 Y)

def invariance_implies_coset_bound : Prop := sl2z_action_invariance_valuation_height_bounds_5_3 → coset_integral_bound

def truncated_integral_inequality_valuation_height_bounds_5_3 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2), 1 ≤ M →
    (M.totient * (2 * M) : ℝ≥0∞) * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      squared_norm_integral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M}) ≤
      2 * ∑' k : ℕ, squared_norm_integral f (horizon_strip_region 1 (((k : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3)))

def lattice_bound_path : Prop := lattice_point_existence_valuation_height_bounds_5 → coset_integral_bound → truncated_integral_inequality_valuation_height_bounds_5_3

def main_theorem_path_c_2 : Prop := dirichlet_kernel_interpolation → product_measure_concentration → truncated_integral_inequality_valuation_height_bounds_5_3 → prime_power_epsilon_bounds → norm_subconvexity_bound_valuation_height_bounds_5_3

def distinct_orbit_condition (M : ℕ) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) (k : ℕ) (w : ℂ) : Prop :=
  ∃ τ : Fin k → ℍ, (∀ i, c * period_function a (τ i) - w ∈ L.lattice) ∧
    ∀ i j, ∀ γ ∈ Gamma0 M, γ • τ i = τ j → i = j

def orbit_set_is_open : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) (k : ℕ), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → coeffs_match_qexpansion f a → IsOpen {w | distinct_orbit_condition M a c L k w}

def hypothesis_a_implies_b_valuation_height_bounds_5 : Prop := cusp_form_analyticity → orbit_set_is_open

def countable_closure_of_period_sets : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → coeffs_match_qexpansion f a → period_lattice_condition_valuation_height_bounds_5 (Gamma0 M) a c L → ∃ B : Set ℂ, B.Countable ∧
      ∀ k : ℕ, closure {w | distinct_orbit_condition M a c L k w} ⊆ B ∪ {w | distinct_orbit_condition M a c L k w}

def hypothesis_a_implies_countable_closure : Prop := cusp_form_analyticity → countable_closure_of_period_sets

def area_formula_fiber_cardinality_valuation_height_bounds_5_2 : Prop :=
  ∀ (g : ℂ → ℂ) (U s : Set ℂ), IsOpen U → DifferentiableOn ℂ g U → s ⊆ U → MeasurableSet s →
    {z ∈ U | deriv g z = 0}.Countable →
      AEMeasurable (fun w : ℂ => ((s ∩ g ⁻¹' {w}).encard : ℝ≥0∞)) ∧
      ∫⁻ w : ℂ, ((s ∩ g ⁻¹' {w}).encard : ℝ≥0∞) = ∫⁻ z in s, ‖deriv g z‖ₑ ^ 2

def lattice_sum_integral_bounds : Prop :=
  ∀ (L : PeriodPair) (n : ℂ → ℝ≥0∞) (k : ℝ≥0∞), AEMeasurable n →
    ((∀ᵐ w : ℂ, k ≤ ∑' l : L.lattice, n (w + l)) → k * ENNReal.ofReal (period_lattice_covolume L) ≤ ∫⁻ w, n w) ∧
    ((∀ᵐ w : ℂ, ∑' l : L.lattice, n (w + l) ≤ k) → ∫⁻ w, n w ≤ k * ENNReal.ofReal (period_lattice_covolume L)) ∧
    0 < period_lattice_covolume L

def main_chain_to_valuation_height_bounds_5_2 : Prop :=
  cusp_form_analyticity → orbit_set_is_open → countable_closure_of_period_sets → area_formula_fiber_cardinality_valuation_height_bounds_5_2 → lattice_sum_integral_bounds → product_measure_concentration → period_lfunction_inequality_valuation_height_bounds_5_3

def main_chain_to_valuation_height_bounds_5_3 : Prop :=
  cusp_form_analyticity → area_formula_fiber_cardinality_valuation_height_bounds_5_2 → lattice_sum_integral_bounds → product_measure_concentration → period_lfunction_inequality_valuation_height_bounds_5_3 → period_lfunction_equality_valuation_height_bounds_5_3

def slash_two_invariance_under_beta_translates_valuation_height_bounds_5_3 : Prop :=
  ∀ (N p : ℕ) (g : ℍ → ℂ) (β : SL(2, ℤ)), p.Prime → β 0 0 = 1 → β 1 0 = -N → (p : ℤ) ∣ β 1 1 →
    (∀ γ ∈ Gamma0 (p * N), g ∣[(2 : ℤ)] γ = g) → ∀ γ ∈ Gamma0 N,
      (g + ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j)) ∣[(2 : ℤ)] γ =
        g + ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j)

def fourier_coefficient_divisibility : Prop :=
  ∀ (M p : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (e : ℤ), p.Prime → coeffs_match_qexpansion f a → a 1 ≠ 0 →
    (∀ n, a (p * n) = e * a n) → p ∣ M

def slash_invariance_implies_coefficient_divisibility : Prop := slash_two_invariance_under_beta_translates_valuation_height_bounds_5_3 → fourier_coefficient_divisibility

def vanishing_coefficients_implies_p2_divides_M : Prop :=
  ∀ (M p : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), p.Prime → coeffs_match_qexpansion f a → a 1 ≠ 0 →
    (∀ n, a (p * n) = 0) → p ^ 2 ∣ M

def slash_invariance_implies_p2_divisibility : Prop := slash_two_invariance_under_beta_translates_valuation_height_bounds_5_3 → fourier_coefficient_divisibility → vanishing_coefficients_implies_p2_divides_M

def chain_to_valuation_height_bounds_5_2 : Prop := hasse_bound_local → fourier_coefficient_divisibility → vanishing_coefficients_implies_p2_divides_M → conductor_divides_level_valuation_height_bounds_5_3

def gamma0_conjugation_mod_pk : Prop :=
  ∀ (N p k : ℕ), p.Prime → p ∣ N → ∀ γ ∈ Gamma0 N, ∃ (ρ : Equiv.Perm (Fin (p ^ k)))
    (δ : Fin (p ^ k) → SL(2, ℤ)), ∀ i, δ i * γ⁻¹ ∈ Gamma1 N ∧
      !![1, ((i : ℕ) : ℤ); 0, (p : ℤ) ^ k] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (δ i : Matrix (Fin 2) (Fin 2) ℤ) * !![1, ((ρ i : ℕ) : ℤ); 0, (p : ℤ) ^ k]

def chain_to_valuation_height_bounds_5_3 : Prop := cusp_form_analyticity → gamma0_conjugation_mod_pk → hasse_bound_local → cusp_form_multiplier_property_valuation_height_bounds_5_3

end valuation_height_bounds_4
