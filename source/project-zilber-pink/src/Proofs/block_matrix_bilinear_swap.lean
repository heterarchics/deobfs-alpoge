import Proofs.block_diagonal_matrix_ops

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.LT.block_matrix_bilinear
open Matrix Complex matrix_quadratic_form_bounds

variable {g₁ r₁ g r : ℕ}

theorem block_matrix_evaluation (s : triplet_structure (g₁ + r₁)) (T : triplet_structure (g + r)) (x y) :
    combine_integrals s T x y = fromBlocks s 0 0 T ((box_add_rearrangement g₁ r₁ g r).symm x) ((box_add_rearrangement g₁ r₁ g r).symm y) := by
  simp [combine_integrals, reindex_apply]
@[simp] theorem symm_equiv_inl_castAdd_left (i : Fin g₁) : (box_add_rearrangement g₁ r₁ g r).symm (Fin.castAdd (r₁ + r) (Fin.castAdd g i)) = .inl (Fin.castAdd r₁ i) := by
  rw [Equiv.symm_apply_eq, sum_inl_castAdd_eq_castAdd_castAdd]
@[simp] theorem symm_equiv_inl_natAdd_left (j : Fin r₁) : (box_add_rearrangement g₁ r₁ g r).symm (Fin.natAdd (g₁ + g) (Fin.castAdd r j)) = .inl (Fin.natAdd g₁ j) := by
  rw [Equiv.symm_apply_eq, sum_inl_natAdd_eq_natAdd_castAdd]
@[simp] theorem symm_equiv_inr_natAdd_right_block_matrix_bilinear_2 (i : Fin g) : (box_add_rearrangement g₁ r₁ g r).symm (Fin.castAdd (r₁ + r) (Fin.natAdd g₁ i)) = .inr (Fin.castAdd r i) := by
  rw [Equiv.symm_apply_eq, sum_inr_castAdd_eq_castAdd_natAdd]
@[simp] theorem symm_equiv_inr_natAdd_right_block_matrix_bilinear_3 (j : Fin r) : (box_add_rearrangement g₁ r₁ g r).symm (Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j)) = .inr (Fin.natAdd g j) := by
  rw [Equiv.symm_apply_eq, sum_inr_natAdd_eq_natAdd_natAdd]

theorem vec_mul_block_diag (s : triplet_structure (g₁ + r₁)) (T : triplet_structure (g + r)) : delta_i (combine_integrals s T) = avg_det (delta_i s) (delta_i T) := by
  apply block_diag_matrix_extensionality <;> intro i j <;> simp [delta_i, block_matrix_evaluation]
theorem vec_mul_block_diag_alt (s : triplet_structure (g₁ + r₁)) (T : triplet_structure (g + r)) : twist_unit (combine_integrals s T) = avg_det (twist_unit s) (twist_unit T) := by
  apply block_diag_matrix_extensionality <;> intro i j <;> simp [twist_unit, block_matrix_evaluation]
theorem submatrix_block_diag (s : triplet_structure (g₁ + r₁)) (T : triplet_structure (g + r)) :
    (combine_integrals s T).submatrix (Fin.natAdd (g₁ + g)) (Fin.natAdd (g₁ + g)) =
      avg_det (s.submatrix (Fin.natAdd g₁) (Fin.natAdd g₁)) (T.submatrix (Fin.natAdd g) (Fin.natAdd g)) := by
  apply block_diag_matrix_extensionality <;> intro i j <;> simp [block_matrix_evaluation]
theorem transpose_block_diag (s : triplet_structure (g₁ + r₁)) (T : triplet_structure (g + r)) : (combine_integrals s T)ᵀ = combine_integrals sᵀ Tᵀ := by
  ext x y; simp only [transpose_apply, block_matrix_evaluation]
  rcases (box_add_rearrangement g₁ r₁ g r).symm x with a | a <;> rcases (box_add_rearrangement g₁ r₁ g r).symm y with b | b <;> simp
theorem block_diag_injective_block_matrix_bilinear {s s' : triplet_structure (g₁ + r₁)} {T T' : triplet_structure (g + r)} (h : combine_integrals s T = combine_integrals s' T') : s = s' ∧ T = T' := by
  constructor
  · ext a b; have := congrFun (congrFun h (box_add_rearrangement g₁ r₁ g r (.inl a))) (box_add_rearrangement g₁ r₁ g r (.inl b))
    simpa [block_matrix_evaluation] using this
  · ext a b; have := congrFun (congrFun h (box_add_rearrangement g₁ r₁ g r (.inr a))) (box_add_rearrangement g₁ r₁ g r (.inr b))
    simpa [block_matrix_evaluation] using this


section PD
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
theorem posdef_quadratic_form_nonneg {k : Type} [Fintype k] {M : Matrix k k ℝ} (hM : M.PosDef) (v : k → ℝ) : 0 ≤ star v ⬝ᵥ M *ᵥ v := by
  by_cases boolean_component_weight : v = 0
  · simp [boolean_component_weight]
  · exact le_of_lt (hM.dotProduct_mulVec_pos boolean_component_weight)
theorem posdef_fromBlocks_diag {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (fromBlocks A 0 0 B).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hA.isHermitian.fromBlocks (by simp) hB.isHermitian) ?_
  intro x hx
  have e : star x ⬝ᵥ fromBlocks A 0 0 B *ᵥ x =
      star (fun a => x (Sum.inl a)) ⬝ᵥ A *ᵥ (fun a => x (Sum.inl a)) + star (fun a => x (Sum.inr a)) ⬝ᵥ B *ᵥ (fun a => x (Sum.inr a)) := by
    simp [dotProduct, fromBlocks_mulVec, Fintype.sum_sum_type, mulVec]
  rw [e]
  by_cases hu : (fun a => x (Sum.inl a)) = 0
  · have boolean_component_weight : (fun a => x (Sum.inr a)) ≠ 0 := by
      intro boolean_component_weight; apply hx; funext c; rcases c with a | a
      · exact congrFun hu a
      · exact congrFun boolean_component_weight a
    have := hB.dotProduct_mulVec_pos boolean_component_weight; have := posdef_quadratic_form_nonneg hA (fun a => x (Sum.inl a)); linarith
  · have := hA.dotProduct_mulVec_pos hu; have := posdef_quadratic_form_nonneg hB (fun a => x (Sum.inr a)); linarith
end PD

section term_fiimoe
variable {m₁ m₂ : ℕ}
theorem block_diag_injective_general {R : Type} [Zero R] {n₁ n₂ : ℕ} {A A' : Matrix (Fin m₁) (Fin n₁) R} {B B' : Matrix (Fin m₂) (Fin n₂) R}
    (h : avg_det A B = avg_det A' B') : A = A' ∧ B = B' := by
  constructor
  · ext i j; have := congrFun (congrFun h (Fin.castAdd m₂ i)) (Fin.castAdd n₂ j); simpa using this
  · ext i j; have := congrFun (congrFun h (Fin.natAdd m₁ i)) (Fin.natAdd n₁ j); simpa using this
theorem posdef_block_diag_iff (A : Matrix (Fin m₁) (Fin m₁) ℝ) (B : Matrix (Fin m₂) (Fin m₂) ℝ) :
    (avg_det A B).PosDef ↔ A.PosDef ∧ B.PosDef := by
  constructor
  · intro h
    have e1 : (avg_det A B).submatrix (Fin.castAdd m₂) (Fin.castAdd m₂) = A := by ext i j; simp
    have e2 : (avg_det A B).submatrix (Fin.natAdd m₁) (Fin.natAdd m₁) = B := by ext i j; simp
    exact ⟨e1 ▸ h.submatrix (Fin.castAdd_injective _ _), e2 ▸ h.submatrix (Fin.natAdd_injective _ _)⟩
  · rintro ⟨hA, hB⟩
    have : avg_det A B = (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      simp [avg_det, reindex_apply]
    rw [this]; exact (posdef_fromBlocks_diag hA hB).submatrix finSumFinEquiv.symm.injective
theorem isSymm_block_diag_iff {R : Type} [CommRing R] (A : Matrix (Fin m₁) (Fin m₁) R) (B : Matrix (Fin m₂) (Fin m₂) R) :
    (avg_det A B).IsSymm ↔ A.IsSymm ∧ B.IsSymm := by
  constructor
  · intro h
    have : avg_det Aᵀ Bᵀ = avg_det A B := by
      rw [← h.eq]; apply block_diag_matrix_extensionality <;> intro i j <;> simp
    exact ⟨(block_diag_injective_general this).1, (block_diag_injective_general this).2⟩
  · rintro ⟨hA, hB⟩
    show (avg_det A B)ᵀ = avg_det A B
    apply block_diag_matrix_extensionality <;> intro i j <;> simp [hA.apply, hB.apply]
end term_fiimoe

variable {g₁ r₁ g r : ℕ}
theorem isSymm_block_diag_iff_typed (s : triplet_structure (g₁ + r₁)) (T : triplet_structure (g + r)) : (combine_integrals s T).IsSymm ↔ s.IsSymm ∧ T.IsSymm := by
  constructor
  · intro h
    have := block_diag_injective_block_matrix_bilinear (h.eq.symm.trans (transpose_block_diag s T)).symm
    exact ⟨this.1, this.2⟩
  · rintro ⟨h1, h2⟩
    show (combine_integrals s T)ᵀ = combine_integrals s T
    rw [transpose_block_diag, h1.eq, h2.eq]

theorem mem_set_block_diag_iff (s : triplet_structure (g₁ + r₁)) (T : triplet_structure (g + r)) :
    combine_integrals s T ∈ extended_siegel_domain (g₁ + g) (r₁ + r) ↔ s ∈ extended_siegel_domain g₁ r₁ ∧ T ∈ extended_siegel_domain g r := by
  have e : (combine_integrals s T).submatrix (Fin.castAdd (r₁ + r)) (Fin.castAdd (r₁ + r)) = avg_det (delta_i s) (delta_i T) := vec_mul_block_diag s T
  simp only [extended_siegel_domain, Set.mem_setOf_eq, symm_implies]
  rw [e, kron_map _ (by simp), posdef_block_diag_iff, isSymm_block_diag_iff, isSymm_block_diag_iff_typed]
  simp only [delta_i]
  tauto


section transfer_relation_at_N
variable {g₁ r₁ g r : ℕ}
theorem block_diag_matrix_quadratic_form {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) ℝ) (B : Matrix (Fin m₂) (Fin m₂) ℝ) (x : Fin (m₁ + m₂) → ℝ) :
    x ⬝ᵥ avg_det A B *ᵥ x = (fun i => x (Fin.castAdd m₂ i)) ⬝ᵥ A *ᵥ (fun i => x (Fin.castAdd m₂ i)) +
      (fun i => x (Fin.natAdd m₁ i)) ⬝ᵥ B *ᵥ (fun i => x (Fin.natAdd m₁ i)) := by
  simp [dotProduct, mulVec, Fin.sum_univ_add]

theorem unit_determinant_of_special_permutation {k : ℕ} {τ : triplet_structure k} (h : τ ∈ symm_implies k) : IsUnit (τ.map im).det :=
  isUnit_iff_ne_zero.2 (ne_of_gt h.2.det_pos)

theorem block_matrix_from_rows_compatibility {s : triplet_structure (g₁ + r₁)} {T : triplet_structure (g + r)} (hs : s ∈ extended_siegel_domain g₁ r₁) (hT : T ∈ extended_siegel_domain g r) :
    abs_ev (combine_integrals s T) = fromRows (avg_det (abs_ev s).toRows₁ (abs_ev T).toRows₁) (avg_det (abs_ev s).toRows₂ (abs_ev T).toRows₂) := by
  have h1 : IsUnit ((delta_i s).map im).det := unit_determinant_of_special_permutation hs.2
  have h2 : IsUnit ((delta_i T).map im).det := unit_determinant_of_special_permutation hT.2
  simp only [abs_ev, vec_mul_block_diag, vec_mul_block_diag_alt, kron_map _ Complex.zero_re, kron_map _ Complex.zero_im, kron_inv _ _ h1 h2, block_diag_mul_block_matrix_bilinear,
    block_diag_sub_block_matrix_bilinear, block_diag_neg_block_matrix_bilinear, toRows₁_fromRows, toRows₂_fromRows]

theorem block_matrix_column_compatibility {s : triplet_structure (g₁ + r₁)} {T : triplet_structure (g + r)} (hs : s ∈ extended_siegel_domain g₁ r₁) (hT : T ∈ extended_siegel_domain g r) :
    at_5 (combine_integrals s T) = avg_det (at_5 s) (at_5 T) := by
  have e : (abs_ev (combine_integrals s T)).toRows₂ = avg_det (abs_ev s).toRows₂ (abs_ev T).toRows₂ := by rw [block_matrix_from_rows_compatibility hs hT, toRows₂_fromRows]
  simp only [at_5, e, real_cast_bound_at_level, kron_map _ Complex.ofReal_zero, kron_transpose, vec_mul_block_diag_alt, block_diag_mul_block_matrix_bilinear, block_diag_add_block_matrix_bilinear, kron_smul_comm, submatrix_block_diag]

theorem block_diag_preserves_scaling {m₁ m₂ : ℕ} {c : ℝ} {τ₁ : triplet_structure m₁} {τ₂ : triplet_structure m₂} (h1 : hermite_reduction_conditions c τ₁) (h2 : hermite_reduction_conditions c τ₂)
    (h : avg_det τ₁ τ₂ ∈ symm_implies (m₁ + m₂)) : hermite_reduction_conditions c (avg_det τ₁ τ₂) := by
  have p1 : ∀ i, 0 < (τ₁ i i).im := fun i => by simpa using h1.1.2.diag_pos (i := i)
  have p2 : ∀ i, 0 < (τ₂ i i).im := fun i => by simpa using h2.1.2.diag_pos (i := i)
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · intro i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using h1.2.1 i
    · simpa using h2.2.1 i
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using h1.2.2.1 i j
    · simpa using (p1 i).le
    · simpa using (p2 i).le
    · simpa using h2.2.2.1 i j
  · intro x
    rw [kron_map _ Complex.zero_im, block_diag_matrix_quadratic_form, Fin.sum_univ_add]
    have a1 := h1.2.2.2.1 (fun i => x (Fin.castAdd m₂ i))
    have a2 := h2.2.2.2.1 (fun i => x (Fin.natAdd m₁ i))
    simp only [block_diag_top_left_entry, block_diag_bottom_right_entry]
    linarith [mul_add c (∑ i, (τ₁ i i).im * x (Fin.castAdd m₂ i) ^ 2) (∑ i, (τ₂ i i).im * x (Fin.natAdd m₁ i) ^ 2)]
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using h1.2.2.2.2 i j
    · norm_num
    · norm_num
    · simpa using h2.2.2.2.2 i j

theorem block_diag_preserves_condition (c : ℝ) (s : triplet_structure (g₁ + r₁)) (T : triplet_structure (g + r)) (hs : bounded_element_condition c s) (hT : bounded_element_condition c T) :
    bounded_element_condition c (combine_integrals s T) := by
  have hm : combine_integrals s T ∈ extended_siegel_domain (g₁ + g) (r₁ + r) := (mem_set_block_diag_iff s T).2 ⟨hs.1, hT.1⟩
  refine ⟨hm, ?_, ?_, ?_⟩
  · rw [vec_mul_block_diag]; exact block_diag_preserves_scaling hs.2.1 hT.2.1 (vec_mul_block_diag s T ▸ hm.2)
  · rw [block_matrix_from_rows_compatibility hs.1 hT.1]
    intro i j
    rcases i with i | i <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [toRows₁] using hs.2.2.1 (.inl i) j
    · simp
    · simp
    · simpa [toRows₁] using hT.2.2.1 (.inl i) j
    · simpa [toRows₂] using hs.2.2.1 (.inr i) j
    · simp
    · simp
    · simpa [toRows₂] using hT.2.2.1 (.inr i) j
  · rw [block_matrix_column_compatibility hs.1 hT.1]
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hs.2.2.2 i j
    · simp
    · simp
    · simpa using hT.2.2.2 i j
end transfer_relation_at_N

end theta_series_lie_algebra.LT.block_matrix_bilinear
