module
public import Proofs.height_function_places
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers

@[expose] public section

noncomputable section
namespace bounded_height_framework.periodic_points_height_bound.reduction_data_lie_adjugation_intertwining
open bounded_height_framework.periodic_points_height_bound Module Real NumberField NumberField.mixedEmbedding NumberField.InfinitePlace MeasureTheory Matrix
open scoped nonZeroDivisors Classical

def finite_place_norm {K : Type} [Field K] [NumberField K] (w : FinitePlace K) : ℝ :=
  (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

def bounded_set_by_exponents {K : Type} [Field K] [NumberField K] {n : ℕ} (e : FinitePlace K → Fin n → ℤ) : Set (Fin n → K) :=
  {x | ∀ w j, size (.inr w) (x j) ≤ finite_place_norm w ^ (-e w j)}

def mixed_embedding_map {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K) : Fin n → mixedSpace K :=
  fun j => mixedEmbedding K (x j)

def infinite_place_norm_bound_set {K : Type} [Field K] [NumberField K] {n : ℕ} (M : InfinitePlace K → Matrix (Fin n) (Fin n) K)
    (ρ : InfinitePlace K → Fin n → ℝ) : Set (Fin n → mixedSpace K) :=
  {z | ∀ v j, normAtPlace v (∑ i, mixedEmbedding K (M v j i) * z i) ≤ ρ v j}

def block_triangularization_property : Prop := ∀ (K : Type) [Field K] (f : AbsoluteValue K ℝ) (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
  (y : Fin n → ℝ), A.det ≠ 0 → ∃ U : Matrix (Fin n) (Fin n) K, U.BlockTriangular id ∧ (∀ i, U i i = 1) ∧
    ∏ j, (⨆ i, f ((A * U) i j) * exp (y i)) = f A.det * exp (∑ i, y i)

def approximation_by_ring_integers : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Finset (FinitePlace K))
  (t : FinitePlace K → K), ∀ ε > (0 : ℝ), ∃ a : K, (∀ w ∈ S, size (.inr w) (a - t w) ≤ ε) ∧
    ∀ w ∉ S, size (.inr w) a ≤ 1

def nonarchimedean_supremum_stability : Prop := ∀ (K : Type) [Field K] (f : AbsoluteValue K ℝ), IsNonarchimedean f →
  ∀ (m : ℕ) (b c : Fin m → K) (y : Fin m → ℝ), (∀ i, f (c i) * exp (y i) < ⨆ i, f (b i) * exp (y i)) →
    ⨆ i, f (b i + c i) * exp (y i) = ⨆ i, f (b i) * exp (y i)

def lattice_reduction_bound_minkowski_lattice_approximation : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (g : subadditive_monotone_functional K n),
  ∃ (U : Matrix (Fin n) (Fin n) K) (e : FinitePlace K → Fin n → ℤ), U.det = 1 ∧ (Function.support e).Finite ∧
    (∀ x ∈ bounded_set_by_exponents e, ∀ w j, size (.inr w) (((g.A (.inr w) * U) *ᵥ x) j) * exp (g.y (.inr w) j) ≤ 1) ∧
    ∑ᶠ w, ∑ j, (e w j : ℝ) * log (finite_place_norm w) ≤
      ∑ᶠ w : FinitePlace K, (log (size (.inr w) (g.A (.inr w)).det) + ∑ j, g.y (.inr w) j) +
        n * ∑ᶠ (w : FinitePlace K) (_ : g.y (.inr w) ≠ 0), log (finite_place_norm w)

def fractional_ideal_units : Prop := ∀ (K : Type) [Field K] [NumberField K] (e : FinitePlace K → ℤ),
  (Function.support e).Finite → ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
    (∀ a : K, a ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ↔ ∀ w, size (.inr w) a ≤ finite_place_norm w ^ (-e w)) ∧
    (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) = exp (∑ᶠ w, (e w : ℝ) * log (finite_place_norm w))

def minkowski_lattice_volume_equality : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (I : Fin n → (FractionalIdeal (𝓞 K)⁰ K)ˣ),
  ∃ (L : AddSubgroup (Fin n → mixedSpace K)) (F : Set (Fin n → mixedSpace K)),
    (L : Set (Fin n → mixedSpace K)) = mixed_embedding_map '' {x | ∀ j, x j ∈ (I j : FractionalIdeal (𝓞 K)⁰ K)} ∧
    IsAddFundamentalDomain L F volume ∧
    volume F = ENNReal.ofReal ((2 ^ (-(nrComplexPlaces K : ℤ)) * √|(discr K : ℝ)|) ^ n *
      ∏ j, (FractionalIdeal.absNorm (I j : FractionalIdeal (𝓞 K)⁰ K) : ℝ))

def minkowski_lattice_volume_inequality : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (e : FinitePlace K → Fin n → ℤ),
  (Function.support e).Finite → ∃ (L : AddSubgroup (Fin n → mixedSpace K)) (F : Set (Fin n → mixedSpace K)),
    (L : Set (Fin n → mixedSpace K)) = mixed_embedding_map '' bounded_set_by_exponents e ∧ IsAddFundamentalDomain L F volume ∧
    volume F ≤ ENNReal.ofReal ((2 ^ (-(nrComplexPlaces K : ℤ)) * √|(discr K : ℝ)|) ^ n *
      exp (∑ᶠ w, ∑ j, (e w j : ℝ) * log (finite_place_norm w)))

def real_box_volume_formula : Prop := ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (ρ : Fin n → ℝ), M.det ≠ 0 → (∀ j, 0 < ρ j) →
  volume {z : Fin n → ℝ | ∀ j, |(M *ᵥ z) j| ≤ ρ j} = ENNReal.ofReal (|M.det|⁻¹ * ∏ j, 2 * ρ j)

def complex_box_volume_formula : Prop := ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (ρ : Fin n → ℝ), M.det ≠ 0 →
  (∀ j, 0 < ρ j) → volume {z : Fin n → ℂ | ∀ j, ‖(M *ᵥ z) j‖ ≤ ρ j} =
    ENNReal.ofReal ((‖M.det‖ ^ 2)⁻¹ * ∏ j, π * ρ j ^ 2)

def infinite_place_convex_body_properties : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (M : InfinitePlace K → Matrix (Fin n) (Fin n) K)
  (ρ : InfinitePlace K → Fin n → ℝ), (∀ v, (M v).det ≠ 0) →
    IsCompact (infinite_place_norm_bound_set M ρ) ∧ Convex ℝ (infinite_place_norm_bound_set M ρ) ∧ ∀ z ∈ infinite_place_norm_bound_set M ρ, -z ∈ infinite_place_norm_bound_set M ρ

def infinite_place_volume_formula : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (M : InfinitePlace K → Matrix (Fin n) (Fin n) K)
  (ρ : InfinitePlace K → Fin n → ℝ), (∀ v, (M v).det ≠ 0) → (∀ v j, 0 < ρ v j) →
    volume (infinite_place_norm_bound_set M ρ) = ENNReal.ofReal (∏ v, (size (.inl v) (M v).det)⁻¹ *
      ∏ j, if v.IsReal then 2 * ρ v j else π * ρ v j ^ 2)

def main_theorem_implication_chain_1_minkowski_lattice_approximation : Prop := block_triangularization_property → approximation_by_ring_integers → nonarchimedean_supremum_stability → lattice_reduction_bound_minkowski_lattice_approximation
def main_theorem_implication_chain_2_minkowski_lattice_approximation : Prop := fractional_ideal_units → minkowski_lattice_volume_equality → minkowski_lattice_volume_inequality
def main_theorem_implication_chain_3_minkowski_lattice_approximation : Prop := real_box_volume_formula → complex_box_volume_formula → infinite_place_volume_formula
def main_theorem_implication_chain_4_minkowski_lattice_approximation : Prop := lattice_reduction_bound_minkowski_lattice_approximation → minkowski_lattice_volume_inequality → infinite_place_convex_body_properties → infinite_place_volume_formula → basic_height_inequality

end bounded_height_framework.periodic_points_height_bound.reduction_data_lie_adjugation_intertwining
