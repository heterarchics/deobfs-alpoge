import Proofs.uniform_height_bounds

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module
open scoped nonZeroDivisors InnerProductSpace

def integer_inner_product {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : Submodule ℤ E) (y : E) : Prop :=
  ∀ x ∈ L, ∃ m : ℤ, ⟪y, x⟫_ℝ = m

def minkowski_bound_exists_algebraic_number_theory_minkowski_3 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), 0 < d → LinearIndependent ℝ b →
    ∃ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 ∧ ‖x‖ ^ d ≤ √d ^ d * ∏ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖

def reduced_basis {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ} (b : Fin d → E) : Prop :=
  ∀ i, ∀ x ∈ Submodule.span ℤ (Set.range b), x ∉ Submodule.span ℝ (b '' Set.Iio i) →
    ∀ y ∈ Submodule.span ℝ (b '' Set.Iio i), ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ ‖x - y‖

def reduced_basis_exists : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), LinearIndependent ℝ b →
    ∃ b' : Fin d → E, LinearIndependent ℝ b' ∧ Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b) ∧
      reduced_basis b'

def gram_schmidt_bound_via_rho_algebraic_number_theory_minkowski_2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E) (ρ : ℝ), LinearIndependent ℝ b →
    reduced_basis b → (∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 →
      integer_inner_product (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖) →
    ∀ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ d * ρ

def gram_schmidt_ratio_bound_algebraic_number_theory_minkowski_2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), LinearIndependent ℝ b →
    reduced_basis b → ∀ i j, i ≤ j → ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤
      Real.exp (Real.log d * (1 + Real.log d / 2)) * ‖InnerProductSpace.gramSchmidt ℝ b j‖

def lattice_approximation_bound_algebraic_number_theory_minkowski_2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), LinearIndependent ℝ b →
    ∀ y ∈ Submodule.span ℝ (Set.range b), ∃ x ∈ Submodule.span ℤ (Set.range b),
      ‖y - x‖ ^ 2 ≤ (∑ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ^ 2) / 4

def upper_triangular_ones {R : Type} [Zero R] [One R] {d : ℕ} (N : Matrix (Fin d) (Fin d) R) : Prop :=
  (∀ i, N i i = 1) ∧ ∀ i j, i < j → N i j = 0

def unitriangular_integer_factorization_algebraic_number_theory_minkowski_3 : Prop :=
  ∀ (d : ℕ) (N : Matrix (Fin d) (Fin d) ℝ), upper_triangular_ones N → ∃ U : Matrix (Fin d) (Fin d) ℤ, upper_triangular_ones U ∧
    ∀ i j, |(U.map (Int.cast : ℤ → ℝ) * N) i j| ≤ (d : ℝ) ^ Nat.clog 2 d ∧
      |(U.map (Int.cast : ℤ → ℝ) * N)⁻¹ i j| ≤ (d : ℝ) ^ Nat.clog 2 d

section Field
variable (F : Type) [Field F] [NumberField F]

def approximation_constant : ℝ := 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)

def house_bound_algebraic_number_theory_minkowski : ℝ := Real.exp (4 * (1 + Real.log (finrank ℚ F)) ^ 2)

structure good_basis (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) : Prop where
  house_bound_by_infinite_places_place_valuation_product_bounds : ∀ j, house ((ω j : 𝓞 F) : F) ≤ house_bound_algebraic_number_theory_minkowski F * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)
  repr_coeff_bound : ∀ (a : 𝓞 F) i, |(ω.repr a i : ℝ)| ≤ house_bound_algebraic_number_theory_minkowski F * house (a : F)
end Field

def approximation_property_algebraic_number_theory_minkowski : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ), I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult → ∀ x : mixedEmbedding.mixedSpace F, ∃ u ∈ I,
      ∀ w, mixedEmbedding.normAtPlace w (x - mixedEmbedding F u) ≤ approximation_constant F * N w

def bounded_approximation_property_algebraic_number_theory_minkowski : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ), I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, approximation_constant F * N w ≤ w u ∧ w u ≤ 3 * approximation_constant F * N w

def division_approximation_property_algebraic_number_theory_minkowski : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 →
    ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ approximation_constant F * w (u : F)

def good_basis_exists : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ ω, good_basis F ω

def subset_product_x {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (I J : Finset (Fin r)) : R :=
  if I ⊆ J then ∏ i ∈ J \ I, s i else 0

abbrev small_finset (n r : ℕ) : Type := {I : Finset (Fin r) // 1 ≤ I.card ∧ I.card < n}

structure auxiliary_structure_algebraic_number_theory_minkowski (F : Type) [Field F] [NumberField F] (n K : ℕ) (H : ℝ) where
  r : ℕ
  r_le : (r : ℝ) ≤ 20 * n ^ 2 * (1 + Real.log (finrank ℚ F))
  s : Fin r → 𝓞 F
  house_bound_by_infinite_places_place_valuation_product_bounds : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp H
  off : ∀ i (w : InfinitePlace F), 2 * (K : ℝ) + 4 ≤ w (s i)
  rel : small_finset n r → Finset (Fin r) → ℤ
  main_auxiliary_estimate_scaled_filtration_estimates : ∀ A J, |(rel A J : ℝ)| ≤ Real.exp H
  resultant_scalar_vanishes : ∀ A, ∑ J, (rel A J : 𝓞 F) * subset_product_x s ∅ J = 0
  dual_basis_matrix_det_nonzero_derivation_dual_basis_valuation : (Matrix.of fun I A : small_finset n r => ∑ J, (rel A J : 𝓞 F) * subset_product_x s I.1 J).det ≠ 0
  small_set_annihilator_2 : ∀ (Λ : Type) [Fintype Λ] (z : Λ → 𝓞 F), ∃ (m : 𝓞 F) (c : Λ → Finset (Fin r) → ℤ), m ≠ 0 ∧
    house (m : F) ≤ Real.exp ((Fintype.card Λ + 1) * H) ∧
    ∀ l, m * z l = ∑ J, (c l J : 𝓞 F) * subset_product_x s ∅ J ∧ (z l = 0 → c l = 0) ∧
      ∀ J, |(c l J : ℝ)| ≤ Real.exp ((Fintype.card Λ + 1) * H) * max 1 (house ((z l : 𝓞 F) : F))

def height_bound_algebraic_number_theory_minkowski_3 (F : Type) [Field F] [NumberField F] (n K : ℕ) : ℝ :=
  400 * n ^ 4 * (1 + Real.log (finrank ℚ F)) ^ 3 * (1 + normalized_log_discriminant_algebraic_number_theory_minkowski F + Real.log (K + 1))

def separated_sets_existence : Prop := ∀ n r d : ℕ, d * (r + 1) ^ (2 * n - 2) ≤ 2 ^ r →
  ∃ v : Fin d → Finset (Fin r), Pairwise fun a b => 2 * n - 1 ≤ (symmDiff (v a) (v b)).card

def separated_sets_linear_independence : Prop := ∀ (n r d : ℕ) (v : Fin d → Finset (Fin r)),
  (Pairwise fun a b => 2 * n - 1 ≤ (symmDiff (v a) (v b)).card) →
  LinearIndependent ℂ fun (x : Fin d × {I : Finset (Fin r) // I.card < n}) (J : Finset (Fin r)) =>
    subset_product_x (fun i => if i ∈ v x.1 then (1 : ℂ) else 0) x.2.1 J

def spanning_property {F : Type} [Field F] [NumberField F] (n : ℕ) {r : ℕ} (s : Fin r → 𝓞 F) : Prop :=
  ∀ y : {I : Finset (Fin r) // I.card < n} → F, ∃ c : Finset (Fin r) → ℚ,
    ∀ I, ∑ J, (c J : F) * ((subset_product_x s I.1 J : 𝓞 F) : F) = y I

def bounded_spanning_existence : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n r : ℕ) (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)),
    finrank ℚ F * (r + 1) ^ (2 * n - 2) ≤ 2 ^ r → ∃ s : Fin r → 𝓞 F, spanning_property n s ∧
      ∀ i j, |ω.repr (s i) j| ≤ (finrank ℚ F * (r + 1) ^ n : ℕ)

def shift_invariance_algebraic_number_theory_minkowski : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n r : ℕ) (s : Fin r → 𝓞 F) (c : ℤ), spanning_property n s → spanning_property n fun i => s i + (c : 𝓞 F)

def number_field_finiteness_conjecture : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n K : ℕ), 0 < n → Nonempty (auxiliary_structure_algebraic_number_theory_minkowski F n K (height_bound_algebraic_number_theory_minkowski_3 F n K))

end bounded_height_framework.algebraic_number_theory_minkowski
