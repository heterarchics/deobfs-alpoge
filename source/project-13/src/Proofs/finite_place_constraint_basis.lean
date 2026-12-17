import Proofs.denominator_clearing_bound
import Proofs.hermite_bound_matrix_data
import Proofs.ascending_submodule_chain

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Module Matrix
open bounded_height_framework.One (lead)
open bounded_height_framework.algebraic_number_theory_minkowski (height_offset den_clearing_bound)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s : ℕ}

def finite_place_constraint_set (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F) :
    Set (Fin s → F) :=
  {a | ∀ (w : FinitePlace F) l, w (((Φ w * V) *ᵥ a) l) ≤ 1}

def infinite_place_sup_norm_witt_vector_valuation_filtration_3 (V : Matrix ι (Fin s) F) (a : Fin s → F) : ℝ :=
  ⨆ (w : InfinitePlace F) (l : ι), w ((V *ᵥ a) l)

def admissibility_condition_witt_vector_valuation_filtration_3 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) : Prop :=
  Function.Injective V.mulVec ∧ ∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1)

def reduced_basis_condition_witt_vector_valuation_filtration_3_3 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (C : Matrix (Fin s) (Fin s) F) : Prop :=
  C.det ≠ 0 ∧ ∀ k, (fun i => C i k) ∈ finite_place_constraint_set V Φ ∧ ∀ a ∈ finite_place_constraint_set V Φ,
    a ∉ Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) →
      infinite_place_sup_norm_witt_vector_valuation_filtration_3 V (fun i => C i k) ≤ infinite_place_sup_norm_witt_vector_valuation_filtration_3 V a
end Defs

def integrality_statement : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), admissibility_condition_witt_vector_valuation_filtration_3 V Φ S →
  ∃ N : ℕ, 0 < N ∧ ∀ a ∈ finite_place_constraint_set V Φ, ∀ k, IsIntegral ℤ ((N : F) * a k)

def finiteness_statement : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), admissibility_condition_witt_vector_valuation_filtration_3 V Φ S →
  ∀ R : ℝ, {a | a ∈ finite_place_constraint_set V Φ ∧ infinite_place_sup_norm_witt_vector_valuation_filtration_3 V a ≤ R}.Finite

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
  infinite_place_sup_norm_witt_vector_valuation_filtration_3 V (fun i => C i k) ≤ Real.exp (∑ l, ∑ a, ht (V l a) + 2 * height_offset F)

def matrix_valuation_unit_ball : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), admissibility_condition_witt_vector_valuation_filtration_3 V Φ S → ∀ C, reduced_basis_condition_witt_vector_valuation_filtration_3_3 V Φ C →
  ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
    (o' : InfinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ, w (lead (Φ w * (V * C)) τ j) ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) τ, w (lead (V * C) τ j) ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k : Fin s with k.val < j.val, Real.log (infinite_place_sup_norm_witt_vector_valuation_filtration_3 V (fun i => C i k)) ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * height_offset F)

def matrix_place_valuation_bounds : Prop := integrality_statement → finiteness_statement
def integral_element_submodule_escape : Prop := finiteness_statement → reduced_basis_existence_statement
def place_height_bounds : Prop := den_clearing_bound → reduced_basis_upper_bound_statement

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Module Matrix
open bounded_height_framework.algebraic_number_theory_minkowski (height_offset)
open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions (mixed_embedding_additive_map)
open Fintype (card)
open scoped Classical

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s n : ℕ}

def matrix_submatrix_truncation (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    Matrix ι (Fin j) F :=
  (V * C).submatrix id (Fin.castLE j.is_le)

def reduced_basis_condition_witt_vector_valuation_filtration_3_2 (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F) : Prop :=
  ∀ k : Fin n, Pi.single k 1 ∈ finite_place_constraint_set M Φ ∧ ∀ a ∈ finite_place_constraint_set M Φ,
    a ∉ Submodule.span F ((fun k' => (Pi.single k' 1 : Fin n → F)) '' {k' | k' < k}) →
      infinite_place_sup_norm_witt_vector_valuation_filtration_3 M (Pi.single k 1) ≤ infinite_place_sup_norm_witt_vector_valuation_filtration_3 M a

def supremum_of_place_evaluations (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (z : Fin n → F) : ℝ :=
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
  (∃ G : AddSubgroup (Fin n → F), (G : Set (Fin n → F)) = finite_place_constraint_set M Φ) ∧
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
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * height_offset F)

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
      (∀ p : mixedEmbedding.index F, mixed_embedding_to_infinite_place p = w → |(Ψ *ᵥ mixed_embedding_additive_map F n z) (p, r)| < ρ) →
        w ((G w *ᵥ z) r) < 2 * ρ

def successive_minima_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (Λ : Set (Fin n → F))
  (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (x : Fin n → Fin n → F) (lam : Fin n → ℝ)
  (L : Submodule ℤ (mixedEmbedding.index F × Fin n → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L],
  0 < n → (∀ w, (G w).det ≠ 0) → LinearIndependent F x → Monotone lam → (∀ k, 0 ≤ lam k) →
  (∀ k, ∀ z ∈ Λ, z ∉ Submodule.span F (x '' {i | i < k}) → lam k ≤ supremum_of_place_evaluations G z) →
  (∀ y ∈ L, ∃ z ∈ Λ, y = mixed_embedding_additive_map F n z) →
  (∏ k, lam k / (2 * n * 2 ^ n)) ^ finrank ℚ F ≤
    (∏ w : InfinitePlace F, w (G w).det ^ w.mult) * ZLattice.covolume L

def lattice_construction_from_module : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), admissibility_condition_witt_vector_valuation_filtration_3 M Φ S → (∀ k, Pi.single k 1 ∈ finite_place_constraint_set M Φ) →
  ∀ (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
    ∃ (L : Submodule ℤ (mixedEmbedding.index F × Fin n → ℝ)) (_ : DiscreteTopology L)
      (_ : IsZLattice ℝ L), (∀ y ∈ L, ∃ z ∈ finite_place_constraint_set M Φ, y = mixed_embedding_additive_map F n z) ∧
      ZLattice.covolume (E := mixedEmbedding.index F × Fin n → ℝ) L ≤
        Real.sqrt |(NumberField.discr F : ℝ)| ^ n * Real.exp (∑ w ∈ T, o w)

def integral_lattice_basis_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (Λ : AddSubgroup (Fin n → F)) (N : ℕ), 0 < N → integral_vectors_add_subgroup F n ≤ Λ →
  (∀ a ∈ Λ, ∀ k, IsIntegral ℤ ((N : F) * a k)) →
  ∃ (L : Submodule ℤ (mixedEmbedding.index F × Fin n → ℝ)) (_ : DiscreteTopology L)
    (_ : IsZLattice ℝ L), (∀ y ∈ L, ∃ z ∈ Λ, y = mixed_embedding_additive_map F n z) ∧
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
  admissibility_condition_witt_vector_valuation_filtration_3 M Φ S → (∀ k, Pi.single k 1 ∈ finite_place_constraint_set M Φ) →
  (G : Set (Fin n → F)) = finite_place_constraint_set M Φ → (G' : Set (Fin n → F)) = bounded_set_for_places M Φ T →
  integral_vectors_add_subgroup F n ≤ G' ∧ G' ≤ G ∧ ((integral_vectors_add_subgroup F n).addSubgroupOf G).index ≠ 0

def dimension_discriminant_inequality : Prop := ∀ (F : Type) [Field F] [NumberField F] (n m : ℕ), 0 < n → n ≤ m →
  n / 2 * Real.log |(NumberField.discr F : ℝ)| + finrank ℚ F * n * Real.log (2 * n * n * 2 ^ n) ≤
    finrank ℚ F * (2 * (m + 1) ^ 2 * height_offset F)

def matrix_submatrix_reindex : Prop := column_extension_property → height_bound_main_witt_vector_valuation_filtration_3 → matrix_valuation_unit_ball
def matrix_height_bounds : Prop := infinite_place_norm_bounds → injective_matrix_row_span → cramer_rule_submatrix → successive_minima_bound →
  lattice_construction_from_module → dimension_discriminant_inequality → height_bound_main_witt_vector_valuation_filtration_3
def mixed_embedding_lattice : Prop := real_matrix_approximation → successive_minima_bound
def subgroup_index_valuation_bound : Prop := integrality_statement → finite_place_valuation_properties →
  subgroup_chain_property → index_lower_bound_from_place_witt_vector_valuation_filtration_3_2 → index_multiplicativity → integral_lattice_basis_2 →
  lattice_construction_from_module

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Module Matrix
open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions (mixed_embedding_additive_map)
open scoped Classical

section Defs
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

variable (n) in
def valuation_unit_ball_addsubgroup (w : FinitePlace F) : AddSubgroup (Fin n → F) where
  carrier := {a | ∀ k, w (a k) ≤ 1}
  add_mem' ha hb k := (FinitePlace.add_le w _ _).trans (max_le (ha k) (hb k))
  zero_mem' k := by simp
  neg_mem' ha k := by simpa using ha k

def valuation_ball_comap_matrix (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) : AddSubgroup (Fin n → F) :=
  (valuation_unit_ball_addsubgroup n w).comap (Matrix.mulVecLin B).toAddMonoidHom

def valuation_index_witt_vector_valuation_filtration_3 (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) : ℕ :=
  ((valuation_unit_ball_addsubgroup n w).addSubgroupOf (valuation_ball_comap_matrix w B)).index

def is_integral_matrix (w : FinitePlace F) (U : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i k, w (U i k) ≤ 1) ∧ w U.det = 1

def block_diagonal_extend (d : F) (B : Matrix (Fin n) (Fin n) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of (Fin.cons (Fin.cons d 0 : Fin (n + 1) → F)
    (fun i => (Fin.cons 0 (B i) : Fin (n + 1) → F)))
end Defs

def weak_approximation_property_witt_vector_valuation_filtration_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F)
  (x : F), ∃ a : F, w (x - a) ≤ 1 ∧ ∀ v : FinitePlace F, v ≠ w → v a ≤ 1

def index_one_dim_formula : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F)
  (d : F), d ≠ 0 → w d ≤ 1 → (valuation_index_witt_vector_valuation_filtration_3 w !![d] : ℝ) = (w d)⁻¹

def index_mul_integral_eq : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (w : FinitePlace F) (U B : Matrix (Fin n) (Fin n) F), is_integral_matrix w U →
  valuation_index_witt_vector_valuation_filtration_3 w (U * B) = valuation_index_witt_vector_valuation_filtration_3 w B ∧ valuation_index_witt_vector_valuation_filtration_3 w (B * U) = valuation_index_witt_vector_valuation_filtration_3 w B

def valuation_mul_diagonal_scalar : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (w : FinitePlace F)
  (d : F) (B : Matrix (Fin n) (Fin n) F),
  valuation_index_witt_vector_valuation_filtration_3 w (block_diagonal_extend d B) = valuation_index_witt_vector_valuation_filtration_3 w !![d] * valuation_index_witt_vector_valuation_filtration_3 w B

def integral_matrix_smith_normal_form : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (w : FinitePlace F)
  (B : Matrix (Fin (n + 1)) (Fin (n + 1)) F), (∀ i k, w (B i k) ≤ 1) →
  ∃ (U V : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (d : F) (B' : Matrix (Fin n) (Fin n) F),
    is_integral_matrix w U ∧ is_integral_matrix w V ∧ U * B * V = block_diagonal_extend d B' ∧
      ∀ i k, w (B' i k) ≤ 1

def valuation_det_inverse_for_integral_matrix : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F), B.det ≠ 0 → (∀ i k, w (B i k) ≤ 1) →
  (valuation_index_witt_vector_valuation_filtration_3 w B : ℝ) = (w B.det)⁻¹

def valuation_det_bound_subgroup_index : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (B : Matrix (Fin n) (Fin n) F) (w : FinitePlace F) (G : AddSubgroup (Fin n → F)),
  (G : Set (Fin n → F)) = {a | (∀ r, w ((B *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1} →
  B.det ≠ 0 → (∀ i k, w (B i k) ≤ 1) →
  (w B.det)⁻¹ ≤ ((integral_vectors_add_subgroup F n).addSubgroupOf G).index

def submatrix_determinant_maximization_characterization : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (w : FinitePlace F), Function.Injective M.mulVec → (Φ w).det ≠ 0 →
  (∀ i l, w ((Φ w * M) i l) ≤ 1) → ∃ τ : Fin n → ι,
    ((Φ w * M).submatrix τ id).det ≠ 0 ∧
    (∀ τ' : Fin n → ι, w ((Φ w * M).submatrix τ' id).det ≤ w ((Φ w * M).submatrix τ id).det) ∧
    bounded_set_for_places M Φ {w} =
      {a | (∀ r, w (((Φ w * M).submatrix τ id *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1}

def archimedean_approximation_matrix_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (G : InfinitePlace F → Matrix (Fin n) (Fin n) F),
  ∃ Ψ : Matrix (mixedEmbedding.index F × Fin n) (mixedEmbedding.index F × Fin n) ℝ,
    |Ψ.det| ≤ ∏ w : InfinitePlace F, w (G w).det ^ w.mult ∧
    ((∀ w, (G w).det ≠ 0) → Ψ.det ≠ 0) ∧
    ∀ (z : Fin n → F) (w : InfinitePlace F) (r : Fin n) (ρ : ℝ),
      (∀ p : mixedEmbedding.index F, mixed_embedding_to_infinite_place p = w → |(Ψ *ᵥ mixed_embedding_additive_map F n z) (p, r)| < ρ) →
        w ((G w *ᵥ z) r) < 2 * ρ

def archimedean_implies_main_result : Prop := archimedean_approximation_matrix_bound → successive_minima_bound
def matrix_determinant_valuation : Prop := index_one_dim_formula → index_mul_integral_eq → valuation_mul_diagonal_scalar →
  integral_matrix_smith_normal_form → valuation_det_inverse_for_integral_matrix
def det_valuation_implies_subgroup_bound : Prop := weak_approximation_property_witt_vector_valuation_filtration_3 → valuation_det_inverse_for_integral_matrix → valuation_det_bound_subgroup_index
def place_valuation_row_bound : Prop := injective_matrix_row_span → cramer_rule_submatrix → submatrix_determinant_maximization_characterization
def submatrix_and_subgroup_implies_final : Prop := submatrix_determinant_maximization_characterization → valuation_det_bound_subgroup_index → index_lower_bound_from_place_witt_vector_valuation_filtration_3_2

end bounded_height_framework.witt_vector_valuation_filtration

end

namespace bounded_height_framework.witt_vector_valuation_filtration

theorem index_lower_bound_from_place_witt_vector_valuation_filtration_3_3 (hA : weak_approximation_property_witt_vector_valuation_filtration_3) (hP : index_one_dim_formula)
    (hU : index_mul_integral_eq) (hB : valuation_mul_diagonal_scalar) (hE : integral_matrix_smith_normal_form)
    (h_local_bound : matrix_determinant_valuation) (h_bilinear_bound_2 : det_valuation_implies_subgroup_bound) (hIM : injective_matrix_row_span)
    (cone_element_from_finset : cramer_rule_submatrix) (h_lv_zero : place_valuation_row_bound) (h_finrank_le_s : submatrix_and_subgroup_implies_final) :
    index_lower_bound_from_place_witt_vector_valuation_filtration_3_2 :=
  h_finrank_le_s (h_lv_zero hIM cone_element_from_finset) (h_bilinear_bound_2 hA (h_local_bound hP hU hB hE))

theorem approximation_implies_successive_minima_witt_vector_valuation_filtration_3_3 (hF : archimedean_approximation_matrix_bound) (hB : archimedean_implies_main_result) :
    mixed_embedding_lattice :=
  fun _ => hB hF

end bounded_height_framework.witt_vector_valuation_filtration
