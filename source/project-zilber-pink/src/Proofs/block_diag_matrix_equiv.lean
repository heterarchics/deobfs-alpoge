import Proofs.block_matrix_sum_equiv

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.LT.block_matrix_bilinear
open Matrix Complex matrix_quadratic_form_bounds

variable {g₁ r₁ g r : ℕ}

def sum_sum_comm_equiv_block_matrix_bilinear_3 (g₁ r₁ g r : ℕ) : fin_g_coproduct (g₁ + r₁) ⊕ fin_g_coproduct (g + r) ≃ fin_g_coproduct ((g₁ + g) + (r₁ + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((box_add_rearrangement g₁ r₁ g r).sumCongr (box_add_rearrangement g₁ r₁ g r))

theorem blockDiag_eq_reindex_fromBlocks {R : Type} [Zero R] (A : matrix_over (g₁ + r₁) R) (B : matrix_over (g + r) R) :
    map_finset_sum_matrix A B = reindex (sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r) (sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r) (fromBlocks A 0 0 B) := rfl

theorem blockDiag_apply_eq_fromBlocks {R : Type} [Zero R] (A : matrix_over (g₁ + r₁) R) (B : matrix_over (g + r) R) (u v) :
    map_finset_sum_matrix A B (sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r u) (sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r v) = fromBlocks A 0 0 B u v := by
  simp [blockDiag_eq_reindex_fromBlocks, reindex_apply]

theorem sumSumComm_inl_inl (a : Fin (g₁ + r₁)) : sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r (.inl (.inl a)) = .inl (box_add_rearrangement g₁ r₁ g r (.inl a)) := by
  simp [sum_sum_comm_equiv_block_matrix_bilinear_3, Equiv.sumSumSumComm]
theorem sumSumComm_inl_inr (a : Fin (g₁ + r₁)) : sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r (.inl (.inr a)) = .inr (box_add_rearrangement g₁ r₁ g r (.inl a)) := by
  simp [sum_sum_comm_equiv_block_matrix_bilinear_3, Equiv.sumSumSumComm]
theorem sumSumComm_inr_inl (b : Fin (g + r)) : sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r (.inr (.inl b)) = .inl (box_add_rearrangement g₁ r₁ g r (.inr b)) := by
  simp [sum_sum_comm_equiv_block_matrix_bilinear_3, Equiv.sumSumSumComm]
theorem sumSumComm_inr_inr (b : Fin (g + r)) : sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r (.inr (.inr b)) = .inr (box_add_rearrangement g₁ r₁ g r (.inr b)) := by
  simp [sum_sum_comm_equiv_block_matrix_bilinear_3, Equiv.sumSumSumComm]

theorem blockDiag_mul_block_matrix_bilinear {R : Type} [Semiring R] (A A' : matrix_over (g₁ + r₁) R) (B B' : matrix_over (g + r) R) :
    map_finset_sum_matrix A B * map_finset_sum_matrix A' B' = map_finset_sum_matrix (A * A') (B * B') := by
  rw [blockDiag_eq_reindex_fromBlocks, blockDiag_eq_reindex_fromBlocks, blockDiag_eq_reindex_fromBlocks, reindex_apply, reindex_apply, reindex_apply,
    submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem blockDiag_transpose_block_matrix_bilinear {R : Type} [Zero R] (A : matrix_over (g₁ + r₁) R) (B : matrix_over (g + r) R) :
    (map_finset_sum_matrix A B)ᵀ = map_finset_sum_matrix Aᵀ Bᵀ := by
  rw [blockDiag_eq_reindex_fromBlocks, blockDiag_eq_reindex_fromBlocks, transpose_reindex, fromBlocks_transpose]
  simp

theorem blockDiag_map_block_matrix_bilinear {R S : Type} [Zero R] [Zero S] (f : R → S) (hf : f 0 = 0)
    (A : matrix_over (g₁ + r₁) R) (B : matrix_over (g + r) R) : (map_finset_sum_matrix A B).map f = map_finset_sum_matrix (A.map f) (B.map f) := by
  ext x y
  obtain ⟨u, rfl⟩ := (sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r).surjective x
  obtain ⟨v, rfl⟩ := (sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r).surjective y
  simp only [map_apply, blockDiag_apply_eq_fromBlocks]
  rcases u with u | u <;> rcases v with v | v <;> simp [hf]

theorem all_ones_blockDiag : (J (Fin ((g₁ + g) + (r₁ + r))) ℤ) = map_finset_sum_matrix (J (Fin (g₁ + r₁)) ℤ) (J (Fin (g + r)) ℤ) := by
  ext x y
  obtain ⟨u, rfl⟩ := (sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r).surjective x
  obtain ⟨v, rfl⟩ := (sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r).surjective y
  rw [blockDiag_apply_eq_fromBlocks]
  rcases u with ((a | a) | (a | a)) <;> rcases v with ((b | b) | (b | b)) <;>
    simp [sumSumComm_inl_inl, sumSumComm_inl_inr, sumSumComm_inr_inl, sumSumComm_inr_inr, Matrix.J, one_apply, (box_add_rearrangement g₁ r₁ g r).injective.eq_iff]

theorem blockDiag_symplectic (γ₁ : multiplicative_submultiplicative (g₁ + r₁)) (γ : multiplicative_submultiplicative (g + r)) :
    map_finset_sum_matrix γ₁.1 γ.1 ∈ symplecticGroup (Fin ((g₁ + g) + (r₁ + r))) ℤ := by
  rw [SymplecticGroup.mem_iff, all_ones_blockDiag (g₁ := g₁) (r₁ := r₁) (g := g) (r := r), blockDiag_transpose_block_matrix_bilinear, blockDiag_mul_block_matrix_bilinear,
    blockDiag_mul_block_matrix_bilinear, SymplecticGroup.mem_iff.1 γ₁.2, SymplecticGroup.mem_iff.1 γ.2]

theorem symplectic_fixes_low {g r : ℕ} (γ : matrix_over (g + r) ℤ) (hγ : ∀ j, γ *ᵥ low ℤ g j = low ℤ g j) (j : Fin r) (y) :
    γ y (.inl (Fin.natAdd g j)) = if y = .inl (Fin.natAdd g j) then 1 else 0 := by
  have := congrFun (hγ j) y
  simpa [mulVec, dotProduct, low, Pi.single_apply] using this

theorem blockDiag_fixes_low (γ₁ : multiplicative_submultiplicative (g₁ + r₁)) (γ : multiplicative_submultiplicative (g + r)) (h₁ : fixes_low_vectors γ₁) (h : fixes_low_vectors γ) (j : Fin (r₁ + r)) :
    map_finset_sum_matrix γ₁.1 γ.1 *ᵥ low ℤ (g₁ + g) j = low ℤ (g₁ + g) j := by
  ext x
  obtain ⟨u, rfl⟩ := (sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r).surjective x
  have hc : ∀ k, (map_finset_sum_matrix γ₁.1 γ.1 *ᵥ Pi.single k 1) (sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r u) = map_finset_sum_matrix γ₁.1 γ.1 (sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r u) k := by
    intro k; simp [mulVec, dotProduct, Pi.single_apply]
  simp only [low]
  induction j using Fin.addCases with
  | left j₁ =>
    have hk : (.inl (Fin.natAdd (g₁ + g) (Fin.castAdd r j₁)) : fin_g_coproduct ((g₁ + g) + (r₁ + r))) =
        sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r (.inl (.inl (Fin.natAdd g₁ j₁))) := by rw [sumSumComm_inl_inl, sum_inl_natAdd_eq_natAdd_castAdd]
    rw [hk, hc, blockDiag_apply_eq_fromBlocks]; simp only [Pi.single_apply, (sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r).injective.eq_iff]
    rcases u with y | y
    · simpa using symplectic_fixes_low γ₁.1 h₁ j₁ y
    · simp
  | right j₂ =>
    have hk : (.inl (Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j₂)) : fin_g_coproduct ((g₁ + g) + (r₁ + r))) =
        sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r (.inr (.inl (Fin.natAdd g j₂))) := by rw [sumSumComm_inr_inl, sum_inr_natAdd_eq_natAdd_natAdd]
    rw [hk, hc, blockDiag_apply_eq_fromBlocks]; simp only [Pi.single_apply, (sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r).injective.eq_iff]
    rcases u with y | y
    · simp
    · simpa using symplectic_fixes_low γ.1 h j₂ y

theorem blockDiag_toBlocks (M : matrix_over (g₁ + r₁) ℂ) (N : matrix_over (g + r) ℂ) :
    (map_finset_sum_matrix M N).toBlocks₁₁ = combine_integrals M.toBlocks₁₁ N.toBlocks₁₁ ∧ (map_finset_sum_matrix M N).toBlocks₁₂ = combine_integrals M.toBlocks₁₂ N.toBlocks₁₂ ∧
    (map_finset_sum_matrix M N).toBlocks₂₁ = combine_integrals M.toBlocks₂₁ N.toBlocks₂₁ ∧ (map_finset_sum_matrix M N).toBlocks₂₂ = combine_integrals M.toBlocks₂₂ N.toBlocks₂₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext x y
    obtain ⟨a, rfl⟩ := (box_add_rearrangement g₁ r₁ g r).surjective x
    obtain ⟨b, rfl⟩ := (box_add_rearrangement g₁ r₁ g r).surjective y
    rw [blockMatrix_equiv_fromBlocks]
    simp only [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, of_apply]
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [← sumSumComm_inl_inl, ← sumSumComm_inl_inr, ← sumSumComm_inr_inl, ← sumSumComm_inr_inr, blockDiag_apply_eq_fromBlocks] <;> simp

theorem block_matrix_reindex_from_blocks (s : triplet_structure (g₁ + r₁)) (T : triplet_structure (g + r)) :
    combine_integrals s T = reindex (box_add_rearrangement g₁ r₁ g r) (box_add_rearrangement g₁ r₁ g r) (fromBlocks s 0 0 T) := rfl

theorem multiplicative_block_matrix_bilinear (A A' : triplet_structure (g₁ + r₁)) (B B' : triplet_structure (g + r)) : combine_integrals A B * combine_integrals A' B' = combine_integrals (A * A') (B * B') := by
  rw [block_matrix_reindex_from_blocks, block_matrix_reindex_from_blocks, block_matrix_reindex_from_blocks, reindex_apply, reindex_apply, reindex_apply,
    submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem additive_block_matrix_bilinear (A A' : triplet_structure (g₁ + r₁)) (B B' : triplet_structure (g + r)) : combine_integrals A B + combine_integrals A' B' = combine_integrals (A + A') (B + B') := by
  ext x y
  obtain ⟨a, rfl⟩ := (box_add_rearrangement g₁ r₁ g r).surjective x
  obtain ⟨b, rfl⟩ := (box_add_rearrangement g₁ r₁ g r).surjective y
  simp only [Matrix.add_apply, blockMatrix_equiv_fromBlocks]
  rcases a with a | a <;> rcases b with b | b <;> simp

theorem preserves_one_block_matrix_bilinear : combine_integrals (1 : triplet_structure (g₁ + r₁)) (1 : triplet_structure (g + r)) = 1 := by
  rw [block_matrix_reindex_from_blocks, fromBlocks_one, reindex_apply, submatrix_one_equiv]

theorem invertible_inverse (A : triplet_structure (g₁ + r₁)) (B : triplet_structure (g + r)) (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (combine_integrals A B)⁻¹ = combine_integrals A⁻¹ B⁻¹ := by
  apply inv_eq_left_inv
  rw [multiplicative_block_matrix_bilinear, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA), nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hB),
    preserves_one_block_matrix_bilinear]

theorem den_commutes_with (γ₁ : matrix_over (g₁ + r₁) ℤ) (γ : matrix_over (g + r) ℤ) (s : triplet_structure (g₁ + r₁)) (T : triplet_structure (g + r)) :
    den (map_finset_sum_matrix γ₁ γ) (combine_integrals s T) = combine_integrals (den γ₁ s) (den γ T) := by
  simp only [den, blockDiag_map_block_matrix_bilinear _ Int.cast_zero, (blockDiag_toBlocks _ _).2.2.1, (blockDiag_toBlocks _ _).2.2.2, multiplicative_block_matrix_bilinear, additive_block_matrix_bilinear]

theorem numerator_commutes_with (γ₁ : matrix_over (g₁ + r₁) ℤ) (γ : matrix_over (g + r) ℤ) (s : triplet_structure (g₁ + r₁)) (T : triplet_structure (g + r))
    (hs : (den γ₁ s).det ≠ 0) (hT : (den γ T).det ≠ 0) :
    multiplicative_action_instance (map_finset_sum_matrix γ₁ γ) (combine_integrals s T) = combine_integrals (multiplicative_action_instance γ₁ s) (multiplicative_action_instance γ T) := by
  have hd := den_commutes_with γ₁ γ s T
  unfold multiplicative_action_instance
  rw [hd, invertible_inverse _ _ hs hT]
  simp only [blockDiag_map_block_matrix_bilinear _ Int.cast_zero, (blockDiag_toBlocks _ _).1, (blockDiag_toBlocks _ _).2.1, multiplicative_block_matrix_bilinear, additive_block_matrix_bilinear]

theorem den_det_nonzero_block_matrix_bilinear (hL2 : matrix_quadratic_form_bounds.symplectic_action_axiom) (h2 : symplectic_embedding_axioms) (h3 : orbit_decomposition_axioms) {g r : ℕ} (γ : multiplicative_submultiplicative (g + r)) (hγ : fixes_low_vectors γ)
    (T : triplet_structure (g + r)) (hT : T ∈ extended_siegel_domain g r) : (den γ.1 T).det ≠ 0 := by
  rw [(h3 g r).2.2.1 γ hγ T]
  obtain ⟨_, γ₀, b, c, h0, _⟩ := (h2 g r).2.2.1 γ hγ
  rw [← h0]
  exact (((hL2 g).2.1 γ₀).2 (delta_i T) hT.2).1

theorem exists_combined_lattice_with_numerator_property (hL2 : matrix_quadratic_form_bounds.symplectic_action_axiom) (h2 : symplectic_embedding_axioms) (h3 : orbit_decomposition_axioms) (γ₁ : multiplicative_submultiplicative (g₁ + r₁)) (γ : multiplicative_submultiplicative (g + r)) (h₁ : fixes_low_vectors γ₁) (h : fixes_low_vectors γ) :
    ∃ δ : multiplicative_submultiplicative ((g₁ + g) + (r₁ + r)), fixes_low_vectors δ ∧ δ.1 = map_finset_sum_matrix γ₁.1 γ.1 ∧
      ∀ s ∈ extended_siegel_domain g₁ r₁, ∀ T ∈ extended_siegel_domain g r, multiplicative_action_instance δ.1 (combine_integrals s T) = combine_integrals (multiplicative_action_instance γ₁.1 s) (multiplicative_action_instance γ.1 T) := by
  refine ⟨⟨map_finset_sum_matrix γ₁.1 γ.1, blockDiag_symplectic γ₁ γ⟩, fun j => blockDiag_fixes_low γ₁ γ h₁ h j, rfl, ?_⟩
  intro s hs T hT
  exact numerator_commutes_with _ _ _ _ (den_det_nonzero_block_matrix_bilinear hL2 h2 h3 γ₁ h₁ s hs) (den_det_nonzero_block_matrix_bilinear hL2 h2 h3 γ h T hT)

end theta_series_lie_algebra.LT.block_matrix_bilinear
