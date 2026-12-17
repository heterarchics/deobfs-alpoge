import Proofs.matrix_conjugation_transfer
set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.saturation_subalgebra
open Matrix Complex matrix_quadratic_form_bounds
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r G : ℕ}

def unitary_embedding (g r : ℕ) : Matrix (Fin (g + r)) (Fin g) ℂ := (1 : triplet_structure (g + r)).submatrix (Equiv.refl _) (Fin.castAdd r)
theorem unitary_embedding_mul_submatrix {κ : Type} (A : Matrix κ (Fin (g + r)) ℂ) : A * unitary_embedding g r = A.submatrix id (Fin.castAdd r) :=
  mul_submatrix_one _ _ _
theorem unitary_embedding_congruence (T : triplet_structure (g + r)) : (unitary_embedding g r)ᵀ * T * unitary_embedding g r = T.submatrix (Fin.castAdd r) (Fin.castAdd r) := by
  rw [unitary_embedding_mul_submatrix, ← transpose_transpose T, ← transpose_mul, unitary_embedding_mul_submatrix]; rfl
theorem unitary_embedding_isometry : (unitary_embedding g r)ᵀ * unitary_embedding g r = 1 := by
  rw [← Matrix.mul_one (unitary_embedding g r)ᵀ, unitary_embedding_congruence, submatrix_one _ (Fin.castAdd_injective _ _)]
theorem map_star_ring_end_eq_self : (unitary_embedding g r).map (starRingEnd ℂ) = unitary_embedding g r := congrArg (submatrix · _ _) (map_one (monotone_sub (n := Fin (g + r))))
theorem eq_integer_lift (T : triplet_structure (g + r)) (Q : Matrix (fin_g_coproduct (g + r)) (Fin (g + r)) ℂ)
    (h1 : ∀ a i, Q a (Fin.castAdd r i) = star (extract_row_from_torus T a (Fin.castAdd r i)))
    (h2 : ∀ a j, Q a (Fin.natAdd g j) = (Pi.single (.inl (Fin.natAdd g j)) 1 : fin_g_coproduct (g + r) → ℂ) a) :
    fromCols (extract_row_from_torus T) Q = apply_group_element_at_index (unitary_embedding g r * (unitary_embedding g r)ᵀ) T := by
  have a : ∀ (A : triplet_structure (g + r)) i j, (A * (unitary_embedding g r * (unitary_embedding g r)ᵀ)) i (Fin.castAdd r j) = A i (Fin.castAdd r j) := fun A i j =>
    congrFun₂ ((unitary_embedding_mul_submatrix (A * (unitary_embedding g r * (unitary_embedding g r)ᵀ))).symm.trans (Eq.trans (by rw [Matrix.mul_assoc, Matrix.mul_assoc, unitary_embedding_isometry, Matrix.mul_one]) (unitary_embedding_mul_submatrix A))) i j
  have b : ∀ (A : triplet_structure (g + r)) i j, (A * (unitary_embedding g r * (unitary_embedding g r)ᵀ)) i (Fin.natAdd g j) = 0 := fun A i j => by
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (one_apply_ne (i := Fin.natAdd g j) (j := Fin.castAdd r k)
      (Fin.ne_of_val_ne (by simp; omega)))
  have a1 := a 1
  have bound_iterated := b 1
  rw [one_mul] at a1 bound_iterated
  ext (i | i) (j | j)
  · rfl
  · induction j using Fin.addCases <;> simp [apply_group_element_at_index, h1, h2, a, b, a1, bound_iterated, extract_row_from_torus, Matrix.one_apply, Pi.single_apply]
  · rfl
  · induction j using Fin.addCases <;> simp [apply_group_element_at_index, h1, h2, a1, bound_iterated, extract_row_from_torus, Matrix.one_apply]
theorem full_rank_square_matrix_invertible {F : matrix_over G ℂ} (h : F.det ≠ 0) : (-I • (F * fromBlocks (I • 1) 0 0 (-I • 1) * F⁻¹)) * F = F * quotient_ker_one_minus_sigma_mod_range := by
  rw [smul_mul_assoc, nonsing_inv_mul_cancel_right _ _ h.isUnit, ← mul_smul_comm, fromBlocks_smul]
  simp [smul_smul]

abbrev le_pow_base_bound : matrix_over G ℚ →+* matrix_over G ℂ := (Rat.castHom ℂ).mapMatrix
abbrev closure_transfer_across_spans (𝔨 : Lie G) : Submodule ℂ (matrix_over G ℂ) := Submodule.span ℂ (le_pow_base_bound '' (𝔨 : Set (matrix_over G ℚ)))
theorem coprime_implies_residue_condition {𝔨 : Lie G} {A : matrix_over G ℂ} (h : ∀ B ∈ 𝔨, A * le_pow_base_bound B - le_pow_base_bound B * A ∈ closure_transfer_across_spans 𝔨) : ∀ B ∈ closure_transfer_across_spans 𝔨, A * B - B * A ∈ closure_transfer_across_spans 𝔨 :=
  (Submodule.span_le (p := (closure_transfer_across_spans 𝔨).comap (LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A))).2 (Set.image_subset_iff.2 h)
theorem h_mu_property {𝔨 : Lie G} {A : matrix_over G ℂ} (h : ∀ B ∈ 𝔨, A * le_pow_base_bound B - le_pow_base_bound B * A ∈ closure_transfer_across_spans 𝔨) : hypothesis_structure_nonzero_weights (-I • A) (closure_transfer_across_spans 𝔨) := by
  refine ⟨fun A a => coprime_implies_residue_condition fun B b => neg_sub (le_pow_base_bound B * A) _ ▸ neg_mem (coprime_implies_residue_condition (fun C c => Submodule.subset_span
    ⟨_, 𝔨.lie_mem b c, by rw [Ring.lie_def, map_sub, map_mul, map_mul]⟩) A a), fun A a => ?_, fun B b => ?_⟩
  · induction a using Submodule.span_induction with
    | mem x h => obtain ⟨B, b, rfl⟩ := h; exact Submodule.subset_span ⟨B, b, by ext; simp⟩
    | zero => simp
    | add x y _ _ a b => exact (map_add monotone_sub x y).symm ▸ add_mem a b
    | smul c x _ a => exact (show monotone_sub (c • x) = starRingEnd ℂ c • monotone_sub x by ext; simp) ▸ Submodule.smul_mem _ _ a
  · rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact Submodule.smul_mem _ _ (coprime_implies_residue_condition h B b)
theorem span_image_eq_map_eval (𝔨 : Lie G) (T : triplet_structure G) :
    Submodule.span ℂ ((fun A => tau_matrix T * le_pow_base_bound A * extract_row_from_torus T) '' (𝔨 : Set (matrix_over G ℚ))) = (closure_transfer_across_spans 𝔨).map (ev T) := by
  rw [Submodule.map_span, Set.image_image]; rfl
theorem symmetry_preserved_under_map {𝔨 : Lie G} (h : ∀ A ∈ 𝔨, anti_commutes_with_J A) {T : triplet_structure G} (s : T.IsSymm) : ∀ Z ∈ (closure_transfer_across_spans 𝔨).map (ev T), Z.IsSymm := by
  rw [← span_image_eq_map_eval]
  refine (Submodule.span_le (p := LinearMap.eqLocus (transposeLinearEquiv _ _ ℂ ℂ).toLinearMap .id)).2
    (Set.image_subset_iff.2 fun A a => ?_)
  have e : tau_matrix T = (extract_row_from_torus T)ᵀ * J (Fin G) ℂ := by simp [tau_matrix, extract_row_from_torus, J, transpose_fromRows, fromCols_mul_fromBlocks, s.eq]
  have := congrArg le_pow_base_bound (h A a)
  rw [map_add, map_mul, map_mul, map_zero, show le_pow_base_bound (J _ ℚ) = J _ ℂ by simp [J, fromBlocks_map, Matrix.map_neg],
    add_eq_zero_iff_neg_eq] at this
  change (tau_matrix T * le_pow_base_bound A * extract_row_from_torus T)ᵀ = tau_matrix T * le_pow_base_bound A * extract_row_from_torus T
  rw [e, Matrix.mul_assoc _ (J _ ℂ), transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose, mul_neg,
    Matrix.mul_assoc]
  exact congrArg (_ * ·) (congrArg (· * extract_row_from_torus T) this)

end theta_series_lie_algebra.saturation_subalgebra
