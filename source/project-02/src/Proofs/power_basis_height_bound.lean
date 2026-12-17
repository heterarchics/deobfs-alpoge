module
public import Proofs.lattice_reduction_bounds

@[expose] public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition

open NumberField Module
open scoped nonZeroDivisors

def exists_power_of_two_generator_bound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ θ : 𝓞 K,
    IntermediateField.adjoin ℚ {(θ : K)} = ⊤ ∧
      house (θ : K) ≤ 2 ^ (finrank ℚ K + 1) * ((discr K).natAbs : ℝ)

def embeddings_span_power_basis : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (θ : K), IntermediateField.adjoin ℚ {θ} = ⊤ →
    ∀ z : InfinitePlace K → ℂ, (∀ w, w.IsReal → (z w).im = 0) →
    ∃ r : Fin (finrank ℚ K) → ℝ, ∀ w, z w = ∑ i, (r i : ℂ) * w.embedding θ ^ (i : ℕ)

def height_bound_implies_lattice_bound : Prop :=
  embeddings_span_power_basis → ∀ (K : Type) [Field K] [NumberField K] (θ : 𝓞 K) (H : ℝ),
    IntermediateField.adjoin ℚ {(θ : K)} = ⊤ → house (θ : K) ≤ H →
    approximation_property_quotient_norm_decomposition K (1 + ∑ i ∈ Finset.range (finrank ℚ K), H ^ i)

def height_bound_implies_pow_bound : Prop :=
  embeddings_span_power_basis → ∀ (K : Type) [Field K] [NumberField K] (θ : 𝓞 K) (H : ℝ),
    IntermediateField.adjoin ℚ {(θ : K)} = ⊤ → house (θ : K) ≤ H →
    bounded_denominator_approximation_quotient_norm_decomposition K (⌈8 * (1 + ∑ i ∈ Finset.range (finrank ℚ K), H ^ i)⌉₊ ^ finrank ℚ K)

def lattice_bound_implies_minkowski_bound_quotient_norm_decomposition_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (κ : ℝ), approximation_property_quotient_norm_decomposition K κ → bounded_house_approximation K κ

def geometric_sum_polynomial_bound : Prop :=
  ∀ d : ℕ, ∃ c : ℕ, ∀ D : ℕ, 1 ≤ D →
    1 + ∑ i ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * D) ^ i ≤ c * (D : ℝ) ^ c

def integral_clearing_denominator_quotient_norm_decomposition_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : Type) [AddCommGroup E] [Module K E] [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E]
    (M : Submodule (𝓞 K) E) {ι : Type} (b : Basis ι K E),
    M.FG → ∃ n : ℕ, 1 ≤ n ∧ ∀ s ∈ M, ∀ a, IsIntegral ℤ ((n : K) * b.repr s a)

def exists_minimal_vector_norm_bound : Prop :=
  integral_clearing_denominator_quotient_norm_decomposition_2 → ∀ (K : Type) [Field K] [NumberField K] (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E] (N : norm_structure_quotient_norm_decomposition K E) (M : Submodule (𝓞 K) E),
    M.FG → Submodule.span K (M : Set E) = ⊤ → Nontrivial E →
    ∃ f ∈ M, f ≠ 0 ∧ ∃ lam : ℝ, 0 < lam ∧ (∀ w, N.toFun w f ≤ lam) ∧
      ∀ s ∈ M, s ≠ 0 → ∃ w, lam ≤ 2 * N.toFun w s

def fractional_ideal_integrality_quotient_norm_decomposition_2 : Prop :=
  integral_clearing_denominator_quotient_norm_decomposition_2 → ∀ (K : Type) [Field K] [NumberField K] (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E] (M : Submodule (𝓞 K) E) (f : E), M.FG → f ∈ M → f ≠ 0 →
    ∃ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (I₁ : ℕ),
      (∀ a : K, a ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ↔ a • f ∈ M) ∧ 1 ≤ I₁ ∧
      (I₁ : ℚ) * FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) = 1 ∧
      ∀ a ∈ (I : FractionalIdeal (𝓞 K)⁰ K), IsIntegral ℤ ((I₁ : K) * a)

def norm_bound_from_fractional_ideal_quotient_norm_decomposition_2 : Prop :=
  minkowski_type_existence_statement → ∀ (K : Type) [Field K] [NumberField K] (E : Type) [AddCommGroup E] [Module K E] [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E]
    (N : norm_structure_quotient_norm_decomposition K E) (M : Submodule (𝓞 K) E) (f : E) (lam : ℝ)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (I₁ : ℕ), f ≠ 0 → 0 < lam →
    (∀ a : K, a ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ↔ a • f ∈ M) →
    (I₁ : ℚ) * FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) = 1 →
    (∀ w, N.toFun w f ≤ lam) → (∀ s ∈ M, s ≠ 0 → ∃ w, lam ≤ 2 * N.toFun w s) →
    (I₁ : ℝ) ≤ 2 ^ finrank ℚ K * (discr K).natAbs ∧
      ∀ w, lam ≤ 2 ^ finrank ℚ K * (discr K).natAbs * N.toFun w f

def quotient_norm_decomposition_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : Type) [AddCommGroup E] [Module K E] (N : norm_structure_quotient_norm_decomposition K E) (f : E),
    ∃ N' : norm_structure_quotient_norm_decomposition K (E ⧸ Submodule.span K {f}),
      (∀ w s, N'.toFun w ((Submodule.span K {f}).mkQ s) ≤ N.toFun w s) ∧
      ∀ w s, ∃ t : K, N.toFun w (s - t • f) ≤ 2 * N'.toFun w ((Submodule.span K {f}).mkQ s)

def inductive_step_norm_bound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : Type) [AddCommGroup E] [Module K E] [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E]
    (N : norm_structure_quotient_norm_decomposition K E) (M : Submodule (𝓞 K) E) (Q : ℕ) (f : E) (lam : ℝ),
    bounded_denominator_approximation_quotient_norm_decomposition K Q → f ∈ M → (∀ w, N.toFun w f ≤ lam) →
    (∀ s ∈ M, s ≠ 0 → ∃ w, lam ≤ 2 * N.toFun w s) →
    ∀ s ∈ M, s ∉ Submodule.span K {f} → ∀ t : InfinitePlace K → K,
      ∃ w, lam ≤ 4 * Q * N.toFun w (s - t w • f)

def algebraicity_preservation_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : Type) [AddCommGroup E] [Module K E] [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E]
    (N : norm_structure_quotient_norm_decomposition K E) (M : Submodule (𝓞 K) E) (f : E) (κ : ℝ)
    (N' : norm_structure_quotient_norm_decomposition K (E ⧸ Submodule.span K {f})) {ι : Type}
    (b' : Basis ι K (E ⧸ Submodule.span K {f})), approximation_property_quotient_norm_decomposition K κ → f ∈ M → f ≠ 0 →
    (∀ w s, ∃ t : K, N.toFun w (s - t • f) ≤ 2 * N'.toFun w ((Submodule.span K {f}).mkQ s)) →
    (∀ a, b' a ∈ quotient_submodule_map M f) →
    ∃ b : Basis (Option ι) K E, b none = f ∧
      (∀ a, (Submodule.span K {f}).mkQ (b (some a)) = b' a) ∧ (∀ o, b o ∈ M) ∧
      ∀ a w, N.toFun w (b (some a)) ≤ 2 * N'.toFun w (b' a) + κ * N.toFun w f

def coefficient_bound_from_basis : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : Type) [AddCommGroup E] [Module K E]
    (N : norm_structure_quotient_norm_decomposition K E) {ι : Type} [Fintype ι] (b : Basis (Option ι) K E)
    (N' : norm_structure_quotient_norm_decomposition K (E ⧸ Submodule.span K {b none}))
    (b' : Basis ι K (E ⧸ Submodule.span K {b none})) (h_poly_witness : ι → ℝ) (lam δ C' C'' : ℝ),
    (∀ w s, N'.toFun w ((Submodule.span K {b none}).mkQ s) ≤ N.toFun w s) →
    (∀ a, (Submodule.span K {b none}).mkQ (b (some a)) = b' a) →
    (∀ a, 0 < h_poly_witness a) → 0 < lam → 0 ≤ C' → 0 ≤ C'' →
    (∀ a w s, w (b'.repr s a) ≤ C' * N'.toFun w s / h_poly_witness a) →
    (∀ w, lam ≤ δ * N.toFun w (b none)) → (∀ a w, N.toFun w (b (some a)) ≤ C'' * h_poly_witness a) →
    ∀ w s, w (b.repr s none) ≤ δ * (1 + Fintype.card ι * C' * C'') * N.toFun w s / lam ∧
      ∀ a, w (b.repr s (some a)) ≤ C' * N.toFun w s / h_poly_witness a

def product_integrality_from_factors_quotient_norm_decomposition_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : Type) [AddCommGroup E] [Module K E] [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E]
    (M : Submodule (𝓞 K) E) {ι : Type} [Fintype ι] (b : Basis (Option ι) K E)
    (b' : Basis ι K (E ⧸ Submodule.span K {b none})) (I₁ I' : ℕ),
    (∀ o, b o ∈ M) → (∀ a, (Submodule.span K {b none}).mkQ (b (some a)) = b' a) →
    (∀ a : K, a • b none ∈ M → IsIntegral ℤ ((I₁ : K) * a)) →
    (∀ s ∈ quotient_submodule_map M (b none), ∀ a, IsIntegral ℤ ((I' : K) * b'.repr s a)) →
    ∀ s ∈ M, ∀ o, IsIntegral ℤ (((I₁ * I' : ℕ) : K) * b.repr s o)

def uniform_polynomial_bound_existence_quotient_norm_decomposition : Prop :=
  ∀ d m obtain_pair_2 c' : ℕ, ∃ c : ℕ, ∀ D : ℕ, 1 ≤ D → ∀ κ C' : ℝ, 1 ≤ κ → κ ≤ obtain_pair_2 * (D : ℝ) ^ obtain_pair_2 →
    1 ≤ C' → C' ≤ c' * (D : ℝ) ^ c' →
    (2 ^ d * D : ℝ) * (1 + m * C' * ((2 + 8 * (⌈8 * κ⌉₊ ^ d : ℕ) * κ) * C')) ≤ c * (D : ℝ) ^ c ∧
      (2 ^ d * D : ℝ) * (c' * (D : ℝ) ^ c') ≤ c * (D : ℝ) ^ c

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition
