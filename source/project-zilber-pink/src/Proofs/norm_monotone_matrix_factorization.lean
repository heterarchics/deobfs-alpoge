module

public import Proofs.indexed_norm_entropy_tag
public import Proofs.indicator_matrix_lattice

@[expose] public section

open Matrix
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.valuation_matrix_order

variable {C R : Type} [Preorder C] [Preorder R] (r : matrix_norm_structure_indexed_norm_entropy_fiber C R)
  {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem matrix_mul_span_mem {b : κ → R} {b' : κ' → R} {a : ι → C} {a' : ι' → C} {m : Matrix κ ι ℚ}
    {m' : Matrix κ' ι' ℚ} (p : Matrix κ' κ ℚ) (q : Matrix ι ι' ℚ)
    (hp : ∀ k' k, p k' k ≠ 0 → b k ≤ b' k') (hq : ∀ i i', q i i' ≠ 0 → a' i' ≤ a i)
    (h : p * (m * q) = m') : r.N b' a' m' ≤ r.N b a m := by
  subst h; exact (r.row _ _ _ _ p hp).trans (r.col _ _ _ _ q hq)

theorem norm_monotone_under_index_map {b : κ → R} {b' : κ' → R} {a : ι → C} {a' : ι' → C} {m : Matrix κ ι ℚ}
    {m' : Matrix κ' ι' ℚ} (f : κ' → κ) (e : ι' → ι) (hb : ∀ k, b (f k) ≤ b' k)
    (ha : ∀ i, a' i ≤ a (e i)) (hm : ∀ k i, m' k i = m (f k) (e i)) :
    r.N b' a' m' ≤ r.N b a m := by
  refine matrix_mul_span_mem r (indicator_matrix_entropy_decomposition_determinant_3 ℚ f) (indicator_matrix_entropy_decomposition_determinant_3 ℚ e)ᵀ (fun k' k h => ?_) (fun i i' h => ?_) ?_
  · obtain rfl : k = f k' := by simpa [indicator_matrix_entropy_decomposition_determinant_3] using h
    exact hb k'
  · obtain rfl : i = e i' := by simpa [indicator_matrix_entropy_decomposition_determinant_3] using h
    exact ha i'
  · rw [← Matrix.mul_assoc, indicator_matrix_mul_submatrix_entropy_decomposition_determinant_3, ← transpose_transpose (m.submatrix f id), ← transpose_mul,
      indicator_matrix_mul_submatrix_entropy_decomposition_determinant_3]
    ext; simp [hm]

theorem equality_under_bijection {b : κ → R} {b' : κ' → R} {a : ι → C} {a' : ι' → C} {m : Matrix κ ι ℚ}
    {m' : Matrix κ' ι' ℚ} (f : κ' ≃ κ) (e : ι' ≃ ι) (hb : ∀ k, b' k = b (f k))
    (ha : ∀ i, a' i = a (e i)) (hm : ∀ k i, m' k i = m (f k) (e i)) :
    r.N b' a' m' = r.N b a m :=
  le_antisymm (norm_monotone_under_index_map r f e (fun k => (hb k).ge) (fun i => (ha i).le) hm)
    (norm_monotone_under_index_map r f.symm e.symm (by simp [hb]) (by simp [ha]) (by simp [hm]))

theorem norm_monotone_in_rows (c : κ → R) (d : μ → R) (a : ι → C) (p : Matrix κ ι ℚ) (m : Matrix μ ι ℚ) :
    r.N c a p ≤ r.N (Sum.elim c d) a (fromRows p m) :=
  norm_monotone_under_index_map r Sum.inl id (fun _ => le_rfl) (fun _ => le_rfl) fun _ _ => rfl

theorem norm_subadditivity_under_commutation {a : ι → C} {a' : ι' → C} {c : κ → R} {c' : κ' → R} (d : μ → R)
    {p : Matrix κ ι ℚ} {p' : Matrix κ' ι' ℚ} (m : Matrix μ ι' ℚ) (f : Matrix ι' ι ℚ)
    (g : Matrix κ' κ ℚ) (hf : ∀ i' i, f i' i ≠ 0 → a i ≤ a' i')
    (hg : ∀ k' k, g k' k ≠ 0 → c k ≤ c' k') (h : p' * f = g * p) :
    r.N (Sum.elim c d) a (fromRows p (m * f)) + r.N c' a' p' ≤
      r.N c a p + r.N (Sum.elim c' d) a' (fromRows p' m) := by
  classical
  calc _ ≤ r.N (Sum.elim (Sum.elim c d) c') (Sum.elim a a')
        (fromBlocks (fromRows p (m * f)) (fromRows 0 m) 0 p') := (r.block _ _ _ _ _ _ _).2
    _ ≤ r.N (Sum.elim c (Sum.elim c' d)) (Sum.elim a a') (fromBlocks p 0 0 (fromRows p' m)) :=
      matrix_mul_span_mem r (fromBlocks (fromRows 1 0) (fromRows 0 (fromCols 0 1)) (-g) (fromCols 1 0))
        (fromBlocks 1 0 f 1) ?_ ?_ ?_
    _ = _ := (r.block _ _ _ _ _ _ 0).1
  · rintro ((k | u) | k') (k | k | u) h <;> simp_all [Matrix.one_apply]
  · rintro (i | i') (j | j') h <;> simp_all [Matrix.one_apply]
  · simp [fromBlocks_multiply, fromRows_mul, fromCols_mul_fromRows, h]
    ext (_ | _) <;> simp

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.valuation_matrix_order
