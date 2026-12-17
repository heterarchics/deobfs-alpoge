import Proofs.lattice_basis_filtration

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Module Matrix
open bounded_height_framework_2.diophantine_approximation_bounds_2.height_and_lattice_definitions (map_matrix_entries)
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

def infinite_place_index (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) : ℕ :=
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
  (d : F), d ≠ 0 → w d ≤ 1 → (infinite_place_index w !![d] : ℝ) = (w d)⁻¹

def index_mul_integral_eq : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (w : FinitePlace F) (U B : Matrix (Fin n) (Fin n) F), is_integral_matrix w U →
  infinite_place_index w (U * B) = infinite_place_index w B ∧ infinite_place_index w (B * U) = infinite_place_index w B

def valuation_mul_diagonal_scalar : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (w : FinitePlace F)
  (d : F) (B : Matrix (Fin n) (Fin n) F),
  infinite_place_index w (block_diagonal_extend d B) = infinite_place_index w !![d] * infinite_place_index w B

def integral_matrix_smith_normal_form : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (w : FinitePlace F)
  (B : Matrix (Fin (n + 1)) (Fin (n + 1)) F), (∀ i k, w (B i k) ≤ 1) →
  ∃ (U V : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (d : F) (B' : Matrix (Fin n) (Fin n) F),
    is_integral_matrix w U ∧ is_integral_matrix w V ∧ U * B * V = block_diagonal_extend d B' ∧
      ∀ i k, w (B' i k) ≤ 1

def valuation_det_inverse_for_integral_matrix : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F), B.det ≠ 0 → (∀ i k, w (B i k) ≤ 1) →
  (infinite_place_index w B : ℝ) = (w B.det)⁻¹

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
      (∀ p : mixedEmbedding.index F, mixed_embedding_to_infinite_place p = w → |(Ψ *ᵥ map_matrix_entries F n z) (p, r)| < ρ) →
        w ((G w *ᵥ z) r) < 2 * ρ

def archimedean_implies_main_result : Prop := archimedean_approximation_matrix_bound → successive_minima_bound
def matrix_determinant_valuation : Prop := index_one_dim_formula → index_mul_integral_eq → valuation_mul_diagonal_scalar →
  integral_matrix_smith_normal_form → valuation_det_inverse_for_integral_matrix
def det_valuation_implies_subgroup_bound : Prop := weak_approximation_property_witt_vector_valuation_filtration_3 → valuation_det_inverse_for_integral_matrix → valuation_det_bound_subgroup_index
def place_valuation_row_bound : Prop := injective_matrix_row_span → cramer_rule_submatrix → submatrix_determinant_maximization_characterization
def submatrix_and_subgroup_implies_final : Prop := submatrix_determinant_maximization_characterization → valuation_det_bound_subgroup_index → index_lower_bound_from_place_witt_vector_valuation_filtration_3_2

end bounded_height_framework_2.witt_vector_valuation_filtration
