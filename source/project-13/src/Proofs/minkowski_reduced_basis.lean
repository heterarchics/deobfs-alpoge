import Proofs.normalized_log_discriminant

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module
open scoped nonZeroDivisors InnerProductSpace

def integer_pairing_with_lattice {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : Submodule ℤ E)
    (y : E) : Prop :=
  ∀ x ∈ L, ∃ m : ℤ, ⟪y, x⟫_ℝ = m

def minkowski_lattice_point_existence_algebraic_number_theory_minkowski : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), 0 < d →
      LinearIndependent ℝ b →
    ∃ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 ∧ ‖x‖ ^ d ≤ √d ^ d * ∏ i,
        ‖InnerProductSpace.gramSchmidt ℝ b i‖

def reduced_basis_condition_algebraic_number_theory_minkowski {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}
    (b : Fin d → E) : Prop :=
  ∀ i, ∀ x ∈ Submodule.span ℤ (Set.range b), x ∉ Submodule.span ℝ (b '' Set.Iio i) →
    ∀ y ∈ Submodule.span ℝ (b '' Set.Iio i), ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ ‖x - y‖

def existence_of_reduced_basis : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E),
      LinearIndependent ℝ b →
    ∃ b' : Fin d → E, LinearIndependent ℝ b' ∧ Submodule.span ℤ (Set.range b') =
        Submodule.span ℤ (Set.range b) ∧
      reduced_basis_condition_algebraic_number_theory_minkowski b'

def gram_schmidt_bound_via_rho_algebraic_number_theory_minkowski_3 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E) (ρ : ℝ),
      LinearIndependent ℝ b →
    reduced_basis_condition_algebraic_number_theory_minkowski b → (∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 →
      integer_pairing_with_lattice (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖) →
    ∀ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ d * ρ

def gram_schmidt_ratio_bound_algebraic_number_theory_minkowski_4 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E),
      LinearIndependent ℝ b →
    reduced_basis_condition_algebraic_number_theory_minkowski b → ∀ i j, i ≤ j → ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤
      Real.exp (Real.log d * (1 + Real.log d / 2)) * ‖InnerProductSpace.gramSchmidt ℝ b j‖

def lattice_approximation_bound_algebraic_number_theory_minkowski_3 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E),
      LinearIndependent ℝ b →
    ∀ y ∈ Submodule.span ℝ (Set.range b), ∃ x ∈ Submodule.span ℤ (Set.range b),
      ‖y - x‖ ^ 2 ≤ (∑ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ^ 2) / 4

def upper_triangular_ones {R : Type} [Zero R] [One R] {d : ℕ} (N : Matrix (Fin d) (Fin d) R) : Prop :=
  (∀ i, N i i = 1) ∧ ∀ i j, i < j → N i j = 0

def integer_matrix_unimodular_bound : Prop :=
  ∀ (d : ℕ) (N : Matrix (Fin d) (Fin d) ℝ), upper_triangular_ones N → ∃ U : Matrix (Fin d) (Fin d) ℤ,
      upper_triangular_ones U ∧
    ∀ i j, |(U.map (Int.cast : ℤ → ℝ) * N) i j| ≤ (d : ℝ) ^ Nat.clog 2 d ∧
      |(U.map (Int.cast : ℤ → ℝ) * N)⁻¹ i j| ≤ (d : ℝ) ^ Nat.clog 2 d

section Field
variable (F : Type) [Field F] [NumberField F]

def approximation_constant : ℝ := 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)

def house_bound_algebraic_number_theory_minkowski : ℝ := Real.exp (4 * (1 + Real.log (finrank ℚ F)) ^ 2)

structure good_basis (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) : Prop where
  house_bounded_by_infinite_places_place_valuation_product_bounds : ∀ j, house ((ω j : 𝓞 F) : F) ≤ house_bound_algebraic_number_theory_minkowski F * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)
  repr_coeff_bound : ∀ (a : 𝓞 F) i, |(ω.repr a i : ℝ)| ≤ house_bound_algebraic_number_theory_minkowski F * house (a : F)
end Field

def number_field_mixed_embedding_approximation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ),
      I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult → ∀ x : mixedEmbedding.mixedSpace F,
        ∃ u ∈ I,
      ∀ w, mixedEmbedding.normAtPlace w (x - mixedEmbedding F u) ≤ approximation_constant F * N w

def number_field_ideal_element_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ),
      I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, approximation_constant F * N w ≤ w u ∧ w u ≤ 3 * approximation_constant F * N w

def division_approximation_property_algebraic_number_theory_minkowski : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 →
    ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ approximation_constant F * w (u : F)

def good_basis_exists : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ ω, good_basis F ω

def subset_product_x {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (I J : Finset (Fin r)) : R :=
  if I ⊆ J then ∏ i ∈ J \ I, s i else 0

abbrev small_finset (n r : ℕ) : Type := {I : Finset (Fin r) // 1 ≤ I.card ∧ I.card < n}

end bounded_height_framework.algebraic_number_theory_minkowski
