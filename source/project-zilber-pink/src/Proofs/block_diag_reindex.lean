import Proofs.block_matrix_sum_equiv

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.LT.block_matrix_bilinear
open Matrix Complex matrix_quadratic_form_bounds

variable {g₁ r₁ g r : ℕ}

def sum_sum_comm_equiv_block_matrix_bilinear_2 (g₁ r₁ g r : ℕ) : fin_g_coproduct (g₁ + r₁) ⊕ fin_g_coproduct (g + r) ≃ fin_g_coproduct ((g₁ + g) + (r₁ + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((box_add_rearrangement g₁ r₁ g r).sumCongr (box_add_rearrangement g₁ r₁ g r))

theorem blockDiag_fromBlocks_reindex {R : Type} [Zero R] (A : matrix_over (g₁ + r₁) R) (B : matrix_over (g + r) R) :
    map_finset_sum_matrix A B = reindex (sum_sum_comm_equiv_block_matrix_bilinear_2 g₁ r₁ g r) (sum_sum_comm_equiv_block_matrix_bilinear_2 g₁ r₁ g r) (fromBlocks A 0 0 B) := rfl

@[simp] theorem sum_sum_comm_equiv_inl_inl (a : Fin (g₁ + r₁)) :
    sum_sum_comm_equiv_block_matrix_bilinear_2 g₁ r₁ g r (.inl (.inl a)) = .inl (box_add_rearrangement g₁ r₁ g r (.inl a)) := by
  simp [sum_sum_comm_equiv_block_matrix_bilinear_2, Equiv.sumSumSumComm]
@[simp] theorem sum_sum_comm_equiv_inl_inr (a : Fin (g₁ + r₁)) :
    sum_sum_comm_equiv_block_matrix_bilinear_2 g₁ r₁ g r (.inl (.inr a)) = .inr (box_add_rearrangement g₁ r₁ g r (.inl a)) := by
  simp [sum_sum_comm_equiv_block_matrix_bilinear_2, Equiv.sumSumSumComm]
@[simp] theorem sum_sum_comm_equiv_inr_inl (b : Fin (g + r)) :
    sum_sum_comm_equiv_block_matrix_bilinear_2 g₁ r₁ g r (.inr (.inl b)) = .inl (box_add_rearrangement g₁ r₁ g r (.inr b)) := by
  simp [sum_sum_comm_equiv_block_matrix_bilinear_2, Equiv.sumSumSumComm]
@[simp] theorem sum_sum_comm_equiv_inr_inr (b : Fin (g + r)) :
    sum_sum_comm_equiv_block_matrix_bilinear_2 g₁ r₁ g r (.inr (.inr b)) = .inr (box_add_rearrangement g₁ r₁ g r (.inr b)) := by
  simp [sum_sum_comm_equiv_block_matrix_bilinear_2, Equiv.sumSumSumComm]

theorem fromRows_blockDiag_eq_reindex_fromBlocks (s : triplet_structure (g₁ + r₁)) (T : triplet_structure (g + r)) :
    fromRows (combine_integrals s T) (1 : triplet_structure ((g₁ + g) + (r₁ + r))) =
      reindex (sum_sum_comm_equiv_block_matrix_bilinear_2 g₁ r₁ g r) (box_add_rearrangement g₁ r₁ g r)
        (fromBlocks (fromRows s (1 : triplet_structure (g₁ + r₁))) 0 0 (fromRows T (1 : triplet_structure (g + r)))) := by
  ext p c
  obtain ⟨q, rfl⟩ := (sum_sum_comm_equiv_block_matrix_bilinear_2 g₁ r₁ g r).surjective p
  obtain ⟨d, rfl⟩ := (box_add_rearrangement g₁ r₁ g r).surjective c
  rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases q with (a | a) | (b | b) <;> rcases d with d | d <;>
    simp [blockMatrix_equiv_fromBlocks, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, one_apply]

theorem blockDiag_eigenvalue_product {A : matrix_over (g₁ + r₁) ℂ} {B : matrix_over (g + r) ℂ} {s : triplet_structure (g₁ + r₁)} {T : triplet_structure (g + r)}
    (hA : A * fromRows s (1 : triplet_structure (g₁ + r₁)) = I • fromRows s (1 : triplet_structure (g₁ + r₁)))
    (hB : B * fromRows T (1 : triplet_structure (g + r)) = I • fromRows T (1 : triplet_structure (g + r))) :
    map_finset_sum_matrix A B * fromRows (combine_integrals s T) (1 : triplet_structure ((g₁ + g) + (r₁ + r))) =
      I • fromRows (combine_integrals s T) (1 : triplet_structure ((g₁ + g) + (r₁ + r))) := by
  rw [fromRows_blockDiag_eq_reindex_fromBlocks, blockDiag_fromBlocks_reindex, reindex_apply, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hA, hB]
  have hfb : (fromBlocks (I • fromRows s (1 : triplet_structure (g₁ + r₁))) 0 0 (I • fromRows T (1 : triplet_structure (g + r))) :
      Matrix (fin_g_coproduct (g₁ + r₁) ⊕ fin_g_coproduct (g + r)) (Fin (g₁ + r₁) ⊕ Fin (g + r)) ℂ) =
      I • fromBlocks (fromRows s (1 : triplet_structure (g₁ + r₁))) 0 0 (fromRows T (1 : triplet_structure (g + r))) := by
    simp only [fromBlocks_smul, smul_zero]
  rw [hfb]
  rfl

theorem blockDiag_eigenvec_reindex {A : matrix_over (g₁ + r₁) ℂ} {B : matrix_over (g + r) ℂ} {μ : ℂ} {w : fin_g_coproduct (g₁ + r₁) ⊕ fin_g_coproduct (g + r) → ℂ}
    (h : fromBlocks A 0 0 B *ᵥ w = μ • w) :
    map_finset_sum_matrix A B *ᵥ (w ∘ (sum_sum_comm_equiv_block_matrix_bilinear_2 g₁ r₁ g r).symm) = μ • (w ∘ (sum_sum_comm_equiv_block_matrix_bilinear_2 g₁ r₁ g r).symm) := by
  rw [blockDiag_fromBlocks_reindex, reindex_apply, submatrix_mulVec_equiv]
  have hw : (w ∘ ⇑(sum_sum_comm_equiv_block_matrix_bilinear_2 g₁ r₁ g r).symm) ∘ ⇑(sum_sum_comm_equiv_block_matrix_bilinear_2 g₁ r₁ g r).symm.symm = w := by
    funext x; simp
  rw [hw, h]
  rfl

theorem blockDiag_mul_elim_left {m n : Type} [Fintype m] [Fintype n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) (u : m → ℂ) :
    fromBlocks A 0 0 B *ᵥ Sum.elim u (0 : n → ℂ) = Sum.elim (A *ᵥ u) (0 : n → ℂ) := by
  ext x; rcases x with x | x <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]
theorem blockDiag_mul_elim_right {m n : Type} [Fintype m] [Fintype n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) (u : n → ℂ) :
    fromBlocks A 0 0 B *ᵥ Sum.elim (0 : m → ℂ) u = Sum.elim (0 : m → ℂ) (B *ᵥ u) := by
  ext x; rcases x with x | x <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]
theorem smul_elim_left_commutes {m n : Type} (μ : ℂ) (u : m → ℂ) : Sum.elim (μ • u) (0 : n → ℂ) = μ • Sum.elim u (0 : n → ℂ) := by
  ext x; rcases x with x | x <;> simp
theorem smul_elim_right_commutes {m n : Type} (μ : ℂ) (u : n → ℂ) : Sum.elim (0 : m → ℂ) (μ • u) = μ • Sum.elim (0 : m → ℂ) u := by
  ext x; rcases x with x | x <;> simp

theorem star_fromRows_blockDiag_eq_fromBlocks (s : triplet_structure (g₁ + r₁)) (T : triplet_structure (g + r)) (d : Fin (g₁ + r₁) ⊕ Fin (g + r)) :
    (star fun a => fromRows (combine_integrals s T) (1 : triplet_structure ((g₁ + g) + (r₁ + r))) a (box_add_rearrangement g₁ r₁ g r d)) =
      (star fun k => fromBlocks (fromRows s (1 : triplet_structure (g₁ + r₁))) 0 0 (fromRows T (1 : triplet_structure (g + r))) k d) ∘
        (sum_sum_comm_equiv_block_matrix_bilinear_2 g₁ r₁ g r).symm := by
  funext a
  simp [fromRows_blockDiag_eq_reindex_fromBlocks, reindex_apply]

theorem star_fromBlocks_inl_col {m n a b : Type} (X : Matrix m a ℂ) (Y : Matrix n b ℂ) (d : a) :
    (star fun k => fromBlocks X 0 0 Y k (Sum.inl d)) = Sum.elim (star fun k => X k d) (0 : n → ℂ) := by
  funext k; rcases k with k | k <;> simp
theorem star_fromBlocks_inr_eq_sum_elim {m n a b : Type} (X : Matrix m a ℂ) (Y : Matrix n b ℂ) (d : b) :
    (star fun k => fromBlocks X 0 0 Y k (Sum.inr d)) = Sum.elim (0 : m → ℂ) (star fun k => Y k d) := by
  funext k; rcases k with k | k <;> simp

theorem pi_single_equiv_comp_symm {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β) (k : α) :
    (Pi.single (e k) (1 : ℂ) : β → ℂ) = (Pi.single k (1 : ℂ) : α → ℂ) ∘ e.symm := by
  funext x; simp [Pi.single_apply, Equiv.symm_apply_eq]
theorem pi_single_inl_eq_sum_elim {m n : Type} [DecidableEq m] [DecidableEq n] (x : m) :
    (Pi.single (Sum.inl x) (1 : ℂ) : m ⊕ n → ℂ) = Sum.elim (Pi.single x (1 : ℂ)) (0 : n → ℂ) := by
  funext k; rcases k with k | k <;> simp [Pi.single_apply]
theorem pi_single_inr_eq_sum_elim {m n : Type} [DecidableEq m] [DecidableEq n] (x : n) :
    (Pi.single (Sum.inr x) (1 : ℂ) : m ⊕ n → ℂ) = Sum.elim (0 : m → ℂ) (Pi.single x (1 : ℂ)) := by
  funext k; rcases k with k | k <;> simp [Pi.single_apply]

theorem prod_preserved {s : triplet_structure (g₁ + r₁)} {T : triplet_structure (g + r)} {A : matrix_over (g₁ + r₁) ℂ} {B : matrix_over (g + r) ℂ}
    (hA : almost_complex_structure_condition s A) (hB : almost_complex_structure_condition T B) : almost_complex_structure_condition (combine_integrals s T) (map_finset_sum_matrix A B) := by
  refine ⟨blockDiag_eigenvalue_product hA.1 hB.1, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i_two_ge_one =>
      rw [← sum_inl_castAdd_eq_castAdd_castAdd (r := r), star_fromRows_blockDiag_eq_fromBlocks, star_fromBlocks_inl_col]
      exact blockDiag_eigenvec_reindex (by rw [blockDiag_mul_elim_left, hA.2.1 i_two_ge_one, smul_elim_left_commutes])
    | right inv_gamma_mul_eq_one =>
      rw [← sum_inr_castAdd_eq_castAdd_natAdd (r₁ := r₁), star_fromRows_blockDiag_eq_fromBlocks, star_fromBlocks_inr_eq_sum_elim]
      exact blockDiag_eigenvec_reindex (by rw [blockDiag_mul_elim_right, hB.2.1 inv_gamma_mul_eq_one, smul_elim_right_commutes])
  · intro j
    induction j using Fin.addCases with
    | left delta_x_expansion_sum =>
      have h3 := hA.2.2 delta_x_expansion_sum
      simp only [low] at h3 ⊢
      rw [← sum_inl_natAdd_eq_natAdd_castAdd (g := g), ← sum_sum_comm_equiv_inl_inl (g := g) (r := r), pi_single_equiv_comp_symm, pi_single_inl_eq_sum_elim]
      exact blockDiag_eigenvec_reindex (by rw [blockDiag_mul_elim_left, h3, smul_elim_left_commutes])
    | right delta_eq_difference =>
      have h3 := hB.2.2 delta_eq_difference
      simp only [low] at h3 ⊢
      rw [← sum_inr_natAdd_eq_natAdd_natAdd (g₁ := g₁), ← sum_sum_comm_equiv_inr_inl (g₁ := g₁) (r₁ := r₁), pi_single_equiv_comp_symm, pi_single_inr_eq_sum_elim]
      exact blockDiag_eigenvec_reindex (by rw [blockDiag_mul_elim_right, h3, smul_elim_right_commutes])

theorem prod_additive (h4 : complex_conjugation_axioms) {s : triplet_structure (g₁ + r₁)} {T : triplet_structure (g + r)} (hs : s ∈ extended_siegel_domain g₁ r₁) (hT : T ∈ extended_siegel_domain g r)
    (hX : combine_integrals s T ∈ extended_siegel_domain (g₁ + g) (r₁ + r)) : to_onnf_abbrev (combine_integrals s T) = map_finset_sum_matrix (to_onnf_abbrev s) (to_onnf_abbrev T) := by
  have hA : almost_complex_structure_condition s (to_onnf_abbrev s) := ((h4 g₁ r₁ s hs).2.1 _).2 rfl
  have hB : almost_complex_structure_condition T (to_onnf_abbrev T) := ((h4 g r T hT).2.1 _).2 rfl
  exact (((h4 (g₁ + g) (r₁ + r) (combine_integrals s T) hX).2.1 _).1 (prod_preserved hA hB)).symm

end theta_series_lie_algebra.LT.block_matrix_bilinear
