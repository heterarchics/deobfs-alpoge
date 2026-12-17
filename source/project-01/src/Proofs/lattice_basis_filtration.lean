import Proofs.witt_vector_filtration_22
import Proofs.gram_matrix_height

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Module Matrix
open bounded_height_framework_2.algebraic_number_theory_minkowski (height_bound_constant_def)
open bounded_height_framework_2.diophantine_approximation_bounds_2.height_and_lattice_definitions (map_matrix_entries)
open Fintype (card)
open scoped Classical

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s n : ℕ}

def matrix_submatrix_truncation (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    Matrix ι (Fin j) F :=
  (V * C).submatrix id (Fin.castLE j.is_le)

def reduced_basis_condition_witt_vector_valuation_filtration_3_2 (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F) : Prop :=
  ∀ k : Fin n, Pi.single k 1 ∈ range_of_embedding M Φ ∧ ∀ a ∈ range_of_embedding M Φ,
    a ∉ Submodule.span F ((fun k' => (Pi.single k' 1 : Fin n → F)) '' {k' | k' < k}) →
      infinite_place_sup_norm_witt_vector_valuation_filtration_3 M (Pi.single k 1) ≤ infinite_place_sup_norm_witt_vector_valuation_filtration_3 M a

def tower_bound_b (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (z : Fin n → F) : ℝ :=
  ⨆ (w : InfinitePlace F) (r : Fin n), w ((G w *ᵥ z) r)

def mixed_embedding_to_infinite_place : mixedEmbedding.index F → InfinitePlace F
  | Sum.inl w => w.1
  | Sum.inr w => w.1.1

variable (F n) in
def integral_vectors_add_subgroup : AddSubgroup (Fin n → F) where
  carrier := {a | ∀ k, IsIntegral ℤ (a k)}
  add_mem' ha hb k := (ha k).add (hb k)
  zero_mem' _ := isIntegral_zero
  neg_mem' ha k := (ha k).neg

def bounded_set_for_places (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
    (T : Finset (FinitePlace F)) : Set (Fin n → F) :=
  {a | (∀ w ∈ T, ∀ l, w (((Φ w * M) *ᵥ a) l) ≤ 1) ∧ ∀ w ∉ T, ∀ k, w (a k) ≤ 1}
end Defs

def finite_place_valuation_properties : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (T : Finset (FinitePlace F)),
  (∃ G : AddSubgroup (Fin n → F), (G : Set (Fin n → F)) = range_of_embedding M Φ) ∧
    ∃ G : AddSubgroup (Fin n → F), (G : Set (Fin n → F)) = bounded_set_for_places M Φ T

def column_extension_property : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), admissibility_condition_witt_vector_valuation_filtration_3 V Φ S → ∀ C, reduced_basis_condition_witt_vector_valuation_filtration_3_3 V Φ C →
  ∀ j : Fin (s + 1), admissibility_condition_witt_vector_valuation_filtration_3 (matrix_submatrix_truncation V C j) Φ S ∧ reduced_basis_condition_witt_vector_valuation_filtration_3_2 (matrix_submatrix_truncation V C j) Φ ∧
    ∀ k : Fin j, infinite_place_sup_norm_witt_vector_valuation_filtration_3 (matrix_submatrix_truncation V C j) (Pi.single k 1) =
      infinite_place_sup_norm_witt_vector_valuation_filtration_3 V (fun i => C i (Fin.castLE j.is_le k))

def height_bound_main_witt_vector_valuation_filtration_3 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), admissibility_condition_witt_vector_valuation_filtration_3 M Φ S → reduced_basis_condition_witt_vector_valuation_filtration_3_2 M Φ →
  ∀ (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) (τ : Fin n → ι), w (M.submatrix τ id).det ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k, Real.log (infinite_place_sup_norm_witt_vector_valuation_filtration_3 M (Pi.single k 1)) ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * height_bound_constant_def F)

def injective_matrix_row_span : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] [DecidableEq ι] (n : ℕ)
  (M : Matrix ι (Fin n) L), Function.Injective M.mulVec →
  ∃ τ : Fin n → ι, (M.submatrix τ id).det ≠ 0

def cramer_rule_submatrix : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] [DecidableEq ι]
  (w : AbsoluteValue L ℝ) (n : ℕ) (M : Matrix ι (Fin n) L),
  (∃ τ : Fin n → ι, (M.submatrix τ id).det ≠ 0) → ∃ τ : Fin n → ι,
    (M.submatrix τ id).det ≠ 0 ∧
    (∀ τ' : Fin n → ι, w (M.submatrix τ' id).det ≤ w (M.submatrix τ id).det) ∧
    ∀ l, ∃ c : Fin n → L, (∀ r, w (c r) ≤ 1) ∧ ∀ k, M l k = ∑ r, c r * M (τ r) k

def real_matrix_approximation : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (G : InfinitePlace F → Matrix (Fin n) (Fin n) F),
  ∃ Ψ : Matrix (mixedEmbedding.index F × Fin n) (mixedEmbedding.index F × Fin n) ℝ,
    |Ψ.det| ≤ ∏ w : InfinitePlace F, w (G w).det ^ w.mult ∧
    ∀ (z : Fin n → F) (w : InfinitePlace F) (r : Fin n) (ρ : ℝ),
      (∀ p : mixedEmbedding.index F, mixed_embedding_to_infinite_place p = w → |(Ψ *ᵥ map_matrix_entries F n z) (p, r)| < ρ) →
        w ((G w *ᵥ z) r) < 2 * ρ

def successive_minima_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (Λ : Set (Fin n → F))
  (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (x : Fin n → Fin n → F) (lam : Fin n → ℝ)
  (L : Submodule ℤ (mixedEmbedding.index F × Fin n → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L],
  0 < n → (∀ w, (G w).det ≠ 0) → LinearIndependent F x → Monotone lam → (∀ k, 0 ≤ lam k) →
  (∀ k, ∀ z ∈ Λ, z ∉ Submodule.span F (x '' {i | i < k}) → lam k ≤ tower_bound_b G z) →
  (∀ y ∈ L, ∃ z ∈ Λ, y = map_matrix_entries F n z) →
  (∏ k, lam k / (2 * n * 2 ^ n)) ^ finrank ℚ F ≤
    (∏ w : InfinitePlace F, w (G w).det ^ w.mult) * ZLattice.covolume L

def lattice_construction_from_module : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), admissibility_condition_witt_vector_valuation_filtration_3 M Φ S → (∀ k, Pi.single k 1 ∈ range_of_embedding M Φ) →
  ∀ (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
    ∃ (L : Submodule ℤ (mixedEmbedding.index F × Fin n → ℝ)) (_ : DiscreteTopology L)
      (_ : IsZLattice ℝ L), (∀ y ∈ L, ∃ z ∈ range_of_embedding M Φ, y = map_matrix_entries F n z) ∧
      ZLattice.covolume (E := mixedEmbedding.index F × Fin n → ℝ) L ≤
        Real.sqrt |(NumberField.discr F : ℝ)| ^ n * Real.exp (∑ w ∈ T, o w)

def integral_lattice_basis_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (Λ : AddSubgroup (Fin n → F)) (N : ℕ), 0 < N → integral_vectors_add_subgroup F n ≤ Λ →
  (∀ a ∈ Λ, ∀ k, IsIntegral ℤ ((N : F) * a k)) →
  ∃ (L : Submodule ℤ (mixedEmbedding.index F × Fin n → ℝ)) (_ : DiscreteTopology L)
    (_ : IsZLattice ℝ L), (∀ y ∈ L, ∃ z ∈ Λ, y = map_matrix_entries F n z) ∧
    ZLattice.covolume (E := mixedEmbedding.index F × Fin n → ℝ) L *
      ((integral_vectors_add_subgroup F n).addSubgroupOf Λ).index ≤
      Real.sqrt |(NumberField.discr F : ℝ)| ^ n

def index_lower_bound_from_place_witt_vector_valuation_filtration_3_2 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (G : AddSubgroup (Fin n → F)) (w : FinitePlace F) (o : ℝ),
  (G : Set (Fin n → F)) = bounded_set_for_places M Φ {w} → Function.Injective M.mulVec → (Φ w).det ≠ 0 →
  (∀ i l, w ((Φ w * M) i l) ≤ 1) →
  (∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o)) →
  Real.exp (-o) ≤ ((integral_vectors_add_subgroup F n).addSubgroupOf G).index

def index_multiplicativity : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (T : Finset (FinitePlace F)) (w : FinitePlace F) (G₁ G₂ G₃ : AddSubgroup (Fin n → F)),
  w ∉ T → (∀ v ∈ insert w T, ∀ i l, v ((Φ v * M) i l) ≤ 1) →
  (G₁ : Set (Fin n → F)) = bounded_set_for_places M Φ T → (G₂ : Set (Fin n → F)) = bounded_set_for_places M Φ {w} →
  (G₃ : Set (Fin n → F)) = bounded_set_for_places M Φ (insert w T) →
  ((integral_vectors_add_subgroup F n).addSubgroupOf G₃).index ≠ 0 →
  ((integral_vectors_add_subgroup F n).addSubgroupOf G₁).index * ((integral_vectors_add_subgroup F n).addSubgroupOf G₂).index ≤
    ((integral_vectors_add_subgroup F n).addSubgroupOf G₃).index

def subgroup_chain_property : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S T : Finset (FinitePlace F)) (G G' : AddSubgroup (Fin n → F)),
  admissibility_condition_witt_vector_valuation_filtration_3 M Φ S → (∀ k, Pi.single k 1 ∈ range_of_embedding M Φ) →
  (G : Set (Fin n → F)) = range_of_embedding M Φ → (G' : Set (Fin n → F)) = bounded_set_for_places M Φ T →
  integral_vectors_add_subgroup F n ≤ G' ∧ G' ≤ G ∧ ((integral_vectors_add_subgroup F n).addSubgroupOf G).index ≠ 0

def dimension_discriminant_inequality : Prop := ∀ (F : Type) [Field F] [NumberField F] (n m : ℕ), 0 < n → n ≤ m →
  n / 2 * Real.log |(NumberField.discr F : ℝ)| + finrank ℚ F * n * Real.log (2 * n * n * 2 ^ n) ≤
    finrank ℚ F * (2 * (m + 1) ^ 2 * height_bound_constant_def F)

def matrix_submatrix_reindex : Prop := column_extension_property → height_bound_main_witt_vector_valuation_filtration_3 → matrix_valuation_unit_ball
def matrix_height_bounds : Prop := infinite_place_norm_bounds → injective_matrix_row_span → cramer_rule_submatrix → successive_minima_bound →
  lattice_construction_from_module → dimension_discriminant_inequality → height_bound_main_witt_vector_valuation_filtration_3
def mixed_embedding_lattice : Prop := real_matrix_approximation → successive_minima_bound
def subgroup_index_valuation_bound : Prop := integrality_statement → finite_place_valuation_properties →
  subgroup_chain_property → index_lower_bound_from_place_witt_vector_valuation_filtration_3_2 → index_multiplicativity → integral_lattice_basis_2 →
  lattice_construction_from_module

end bounded_height_framework_2.witt_vector_valuation_filtration
