import Proofs.paired_basis_norm_bounds

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair.orthogonal_family_matrix_transform

open Module
open scoped NNReal

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {b : Valuation Ω ℝ≥0} {r : ℕ} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {f : Fin r → V} {f' : Fin r → V'} {w : Ω}

def pair_matrix_def (r : ℕ) (w : Ω) : Matrix (Fin (r + r)) (Fin (r + r)) Ω :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 1 0 (w • 1))

theorem det_of_matrix_eq_pow (w : Ω) : (pair_matrix_def r w).det = w ^ r := by
  simp [pair_matrix_def, Matrix.det_fromBlocks_zero₂₁]

theorem as_linear_combination (f : Fin r → V) (f' : Fin r → V') (w : Ω) (k : Fin (r + r)) :
    pair_append_scaled f f' w k = ∑ l, pair_matrix_def r w k l • pair_append_split f f' l := by
  rw [pair_split_linear_comb_formula]
  induction k using Fin.addCases with
  | left i =>
    simp only [pair_append_scaled, pair_matrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Fin.append_left,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
    simp [Matrix.one_apply]
  | right i =>
    simp only [pair_append_scaled, pair_matrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Fin.append_right,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    simp [Matrix.one_apply]

theorem valuation_difference_on_product_span (hN : valuation_lattice_structure Ω (V × V') (V × V') b) {μ : V × V' → ℝ≥0}
    (h_witness_3 : orthogonal_basis b μ (pair_append_scaled f f' w)) (hf : orthogonal_basis b ν f) (hf' : orthogonal_basis b ν' f') (hw0 : w ≠ 0) (n : ℕ)
    (u : Fin n → V × V') (hu : LinearIndependent Ω u)
    (hmem : ∀ i, u i ∈ Submodule.span Ω (Set.range (pair_append_scaled f f' w))) (hn : n = r + r) :
    neg_log (atom_2 Ω (fun p : V × V' => ν p.1 ⊔ ν' p.2) u) - neg_log (atom_2 Ω μ u) = r * neg_log (b w) := by
  subst hn
  choose M hM using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp (hmem i)
  have hu' : u = fun i => ∑ k, M i k • pair_append_scaled f f' w k := funext fun i => (hM i).symm
  have h1 : atom_2 Ω μ u = b (Matrix.of M).det := by
    rw [hu', ← hN.det_divided_formula μ (r + r) _ (Matrix.of M) h_witness_3]
    rfl
  have h2 : atom_2 Ω (fun p : V × V' => ν p.1 ⊔ ν' p.2) u = b (Matrix.of M * pair_matrix_def r w).det := by
    rw [← hN.det_divided_formula _ (r + r) _ _ (pair_split_preserves_norm_bound hf hf')]
    congr 1
    rw [hu']
    funext i
    simp only [as_linear_combination, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul, Matrix.of_apply]
    exact Finset.sum_comm
  have det_bound_divisibility : (Matrix.of M).det ≠ 0 := by
    intro h
    obtain ⟨v, cons_le_sum_pairs, frame_derivative_formula⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
    apply cons_le_sum_pairs
    funext i
    refine Fintype.linearIndependent_iff.mp hu v ?_ i
    rw [hu']
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := congrFun frame_derivative_formula k
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    rw [this, zero_smul]
  rw [h1, h2, Matrix.det_mul, det_of_matrix_eq_pow, map_mul, map_pow,
    log_mul_nonneg ((b.ne_zero_iff).mpr det_bound_divisibility) (pow_ne_zero _ ((b.ne_zero_iff).mpr hw0)), log_pow_nonneg]
  ring

theorem span_and_valuation_bounds_on_product (hG : subadditive_monotone_functional) (hN : valuation_lattice_structure Ω (V × V') (V × V') b) (hf : orthogonal_basis b ν f)
    (hf' : orthogonal_basis b ν' f') (hw0 : w ≠ 0) (hw : b w ≤ 1) {A : Set (V × V')}
    (hA₁ : ∀ k, pair_append_scaled f f' w k ∈ A)
    (hA₂ : A ⊆ (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')))
    (dense_in : ∀ p ∈ A, ∃ a x : Fin r → Ω, p = (∑ i, a i • f i, ∑ i, x i • f' i) ∧
      ∀ i, b (x i) ≤ 1 ∧ b (a i - x i) ≤ b w) :
    Submodule.span Ω A = (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')) ∧
      has_orthogonal_basis b (norm_closure b A) ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) ∧
      drop (fun p : V × V' => ν p.1 ⊔ ν' p.2) (norm_closure b A)
        ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) = r * neg_log (b w) ∧
      ∀ p ∈ (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')),
        ν p.1 ⊔ ν' p.2 ≤ norm_closure b A p ∧ b w * norm_closure b A p ≤ ν p.1 ⊔ ν' p.2 := by
  have h_witness_3 := pair_basis_norm_bound hG hf hf' hw0 hA₁ dense_in
  have h_deformation := pair_span_product_decomposition f f' hw0
  rw [← h_deformation]
  refine ⟨le_antisymm ((Submodule.span_le.mpr hA₂).trans h_deformation.ge)
    (Submodule.span_mono (Set.range_subset_iff.mpr hA₁)), ⟨r + r, _, rfl, h_witness_3⟩, ?_, ?_⟩
  · have : FiniteDimensional Ω (Submodule.span Ω (Set.range (pair_append_scaled f f' w))) :=
      FiniteDimensional.span_of_finite Ω (Set.finite_range _)
    unfold drop
    exact valuation_difference_on_product_span hN h_witness_3 hf hf' hw0 _ _ (basis_linear_independent_and_spans _).1 (basis_element_in_submodule _) (has_orthogonal_basis.finrank_eq_span_dim h_witness_3 rfl)
  · intro p hp
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp
    exact pair_norm_two_sided_bound h_witness_3 hf hf' hw c

end bounded_height_framework.reduced_basis_valuation.Pair.orthogonal_family_matrix_transform
