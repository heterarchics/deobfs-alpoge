import Proofs.scaled_integral_points
import Proofs.matrix_reduction_bundle

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Module Matrix
open bounded_height_framework_2.One (lead)
open bounded_height_framework_2.algebraic_number_theory_minkowski (height_bound_constant_def height_discriminant_bounds)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s : ℕ}

def range_of_embedding (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F) :
    Set (Fin s → F) :=
  {a | ∀ (w : FinitePlace F) l, w (((Φ w * V) *ᵥ a) l) ≤ 1}

def infinite_place_sup_norm_witt_vector_valuation_filtration_3 (V : Matrix ι (Fin s) F) (a : Fin s → F) : ℝ :=
  ⨆ (w : InfinitePlace F) (l : ι), w ((V *ᵥ a) l)

def admissibility_condition_witt_vector_valuation_filtration_3 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) : Prop :=
  Function.Injective V.mulVec ∧ ∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1)

def reduced_basis_condition_witt_vector_valuation_filtration_3_3 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (C : Matrix (Fin s) (Fin s) F) : Prop :=
  C.det ≠ 0 ∧ ∀ k, (fun i => C i k) ∈ range_of_embedding V Φ ∧ ∀ a ∈ range_of_embedding V Φ,
    a ∉ Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) →
      infinite_place_sup_norm_witt_vector_valuation_filtration_3 V (fun i => C i k) ≤ infinite_place_sup_norm_witt_vector_valuation_filtration_3 V a
end Defs

def integrality_statement : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), admissibility_condition_witt_vector_valuation_filtration_3 V Φ S →
  ∃ N : ℕ, 0 < N ∧ ∀ a ∈ range_of_embedding V Φ, ∀ k, IsIntegral ℤ ((N : F) * a k)

def finiteness_statement : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), admissibility_condition_witt_vector_valuation_filtration_3 V Φ S →
  ∀ R : ℝ, {a | a ∈ range_of_embedding V Φ ∧ infinite_place_sup_norm_witt_vector_valuation_filtration_3 V a ≤ R}.Finite

def reduced_basis_existence_statement : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), admissibility_condition_witt_vector_valuation_filtration_3 V Φ S → ∃ C, reduced_basis_condition_witt_vector_valuation_filtration_3_3 V Φ C

def infinite_place_norm_bounds : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (a : Fin s → F),
  (∀ (w : InfinitePlace F) l, w ((V *ᵥ a) l) ≤ infinite_place_sup_norm_witt_vector_valuation_filtration_3 V a) ∧
    (Function.Injective V.mulVec → a ≠ 0 → 0 < infinite_place_sup_norm_witt_vector_valuation_filtration_3 V a)

def reduced_basis_monotonicity_statement : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (C : Matrix (Fin s) (Fin s) F), reduced_basis_condition_witt_vector_valuation_filtration_3_3 V Φ C →
  Monotone fun k => infinite_place_sup_norm_witt_vector_valuation_filtration_3 V (fun i => C i k)

def reduced_basis_upper_bound_statement : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), admissibility_condition_witt_vector_valuation_filtration_3 V Φ S → ∀ C, reduced_basis_condition_witt_vector_valuation_filtration_3_3 V Φ C → ∀ k,
  infinite_place_sup_norm_witt_vector_valuation_filtration_3 V (fun i => C i k) ≤ Real.exp (∑ l, ∑ a, ht (V l a) + 2 * height_bound_constant_def F)

def matrix_valuation_unit_ball : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), admissibility_condition_witt_vector_valuation_filtration_3 V Φ S → ∀ C, reduced_basis_condition_witt_vector_valuation_filtration_3_3 V Φ C →
  ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
    (o' : InfinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ, w (lead (Φ w * (V * C)) τ j) ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) τ, w (lead (V * C) τ j) ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k : Fin s with k.val < j.val, Real.log (infinite_place_sup_norm_witt_vector_valuation_filtration_3 V (fun i => C i k)) ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * height_bound_constant_def F)

def matrix_place_valuation_bounds : Prop := integrality_statement → finiteness_statement
def integral_element_submodule_escape : Prop := finiteness_statement → reduced_basis_existence_statement
def place_height_bounds : Prop := height_discriminant_bounds → reduced_basis_upper_bound_statement

end bounded_height_framework_2.witt_vector_valuation_filtration
