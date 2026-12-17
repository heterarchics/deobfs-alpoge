module
public import Mathlib

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve

structure bump_function_properties_additive_combinatorics_sieve (η : ℝ) (e : ℝ → ℝ) : Prop where
  supp : ∀ x, e x ≠ 0 → x ∈ Set.Ioo (1 - η / 4) (1 + η / 2)
  nonneg : ∀ x, 0 ≤ e x
  bump_bounded_by_half : ∀ x, e x ≤ 1 / 2
  minimizer_stability : ∀ x y, |e x - e y| ≤ (2 / η + 1) * |x - y|
  low : ∀ x ∈ Set.Icc (1 - η / 8) (1 + η / 8), 1 / 8 ≤ e x

def eval_at_exp_scale (e : ℝ → ℝ) (h : ℝ) (r : ℤ) : ℝ := e (Real.exp (r * h))

def ceil_eta_over_h (η h : ℝ) : ℕ := ⌈η / h⌉₊

def geometric_sum (e : ℝ → ℝ) (η h : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc (-(ceil_eta_over_h η h : ℤ)) (ceil_eta_over_h η h), eval_at_exp_scale e h r

def normalized_partial_sum (e : ℝ → ℝ) (η h : ℝ) (j₁ j₂ t : ℤ) : ℝ :=
  (∑ j ∈ Finset.Ico j₁ j₂, eval_at_exp_scale e h (t - j)) / geometric_sum e η h

def weighted_average_with_threshold (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) (μ : ℝ) : ℝ :=
  if 0 < μ then normalized_partial_sum e η h j₁ j₂ ⌊Real.log (μ / β) / h⌋ else 0

def triangular_ramp_function (η x : ℝ) : ℝ := max 0 (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) / η

end additive_combinatorics_sieve
