module

public import Proofs.generalized_rh_nonvanishing
public import Proofs.smooth_cutoff_prime_sum
public import Mathlib.RingTheory.Frobenius
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter NumberField

section h_section_62

variable {Γ : Type*} [Fintype Γ]

def valid_smoothing_weights (sh : Γ → ℕ → ℝ) : Prop :=
  (∀ c p, 0 ≤ sh c p) ∧ (∀ p, ∑ c, sh c p ≤ 1) ∧
    {p : ℕ | p.Prime ∧ ∑ c, sh c p ≠ 1}.Finite

open scoped Classical in
def set_has_positive_density_lower_bound (𝒬 : Set ℕ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    c ≤ ∑ q ∈ Finset.Icc ⌈x ^ A⌉₊ ⌊x ^ B⌋₊ with q ∈ 𝒬, (1 : ℝ) / q

def sieve_inequality_with_arbitrary_subset (sh : Γ → ℕ → ℝ) (𝒬 : Set ℕ) (δ : ℝ) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∀ q ∈ 𝒬, x ^ A ≤ q → (q : ℝ) ≤ x ^ B →
    ∀ c : Γ, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∑ p ∈ S, sh c p * Real.log p *
          (integrated_cutoff_function (x / p) / x - integrated_cutoff_function (q * x / p) / (q * x)) ≤
        4 / Fintype.card Γ * Real.log q + C * x ^ (-δ)

def sieve_inequality_with_initial_segment (sh : Γ → ℕ → ℝ) (𝒬 : Set ℕ) (δ : ℝ) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∀ q ∈ 𝒬, x ^ A ≤ q → (q : ℝ) ≤ x ^ B →
    ∀ c : Γ, ∃ Z ≥ ((q : ℝ) * x) ^ 2, ∃ x' : ℝ, q * x * (1 - x ^ (-δ)) ≤ x' ∧ x' ≤ q * x ∧
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh c p * Real.log p *
          (integrated_cutoff_function (x / p) / x - integrated_cutoff_function (x' / p) / x') ≤
        4 / Fintype.card Γ * Real.log q + C * x ^ (-δ)

end h_section_62

section Frobenius

variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

noncomputable def splitting_count_number_field (K : Type*) [Field K] [NumberField K] (p : ℕ) : ℕ :=
  Nat.card {P : Ideal (𝓞 K) // P.IsPrime ∧ Ideal.absNorm P = p}

noncomputable def arith_frob_density (c : L ≃ₐ[ℚ] L) (p : ℕ) : ℝ :=
  if p.Prime ∧ ¬ (p : ℤ) ∣ discr L then
    (Nat.card {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ c P} : ℝ) /
      Nat.card {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L)}
  else 0

def totally_split_primes_set : Set ℕ :=
  {p : ℕ | p.Prime ∧ arith_frob_density L 1 p = 1}

end Frobenius

section Weighted

noncomputable def weighted_log_sum_additive_combinatorics_sieve (a : ℕ → ℝ) (X : ℝ) : ℝ :=
  ∑ p ∈ Finset.Ioc 0 ⌊X⌋₊ with p.Prime, a p * Real.log p * Real.log (X / p)

noncomputable def smoothed_log_integral (a : ℕ → ℝ) (α : ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, (weighted_log_sum_additive_combinatorics_sieve a (rexp u) * rexp (-u) - α)

noncomputable def third_order_smoothed_derivative (a : ℕ → ℝ) (α : ℝ) : ℝ → ℝ :=
  exponential_sum_integral_transform ![12, -24, 12] ![1, 2, 3] (smoothed_log_integral a α)

end Weighted

end additive_combinatorics_sieve
