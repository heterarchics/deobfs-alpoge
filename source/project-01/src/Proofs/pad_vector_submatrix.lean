import Proofs.lattice_basis_filtration

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Module Matrix
open scoped Classical

namespace column_extension_property

variable {F ι : Type} [Field F] {s : ℕ}

def pad_vector (j : Fin (s + 1)) (a : Fin j → F) : Fin s → F :=
  fun i => if h : i.val < j.val then a ⟨i.val, h⟩ else 0

theorem pad_vector_cast_le_eq (j : Fin (s + 1)) (a : Fin j → F) (k : Fin j) :
    pad_vector j a (Fin.castLE j.is_le k) = a k := by
  simp [pad_vector]

theorem pad_vector_injective (j : Fin (s + 1)) :
    Function.Injective (pad_vector (F := F) j) := by
  intro a b h
  funext k
  rw [← pad_vector_cast_le_eq j a k, ← pad_vector_cast_le_eq j b k, h]

theorem pad_vector_single_eq_single (j : Fin (s + 1)) (k : Fin j) :
    pad_vector (F := F) j (Pi.single k 1) = Pi.single (Fin.castLE j.is_le k) 1 := by
  funext i
  by_cases h : i.val < j.val
  · simp [pad_vector, h, Pi.single_apply, Fin.ext_iff]
  · have kernel_nonzero : i ≠ Fin.castLE j.is_le k := fun e => h (e ▸ k.is_lt)
    simp [pad_vector, h, kernel_nonzero]

theorem submatrix_mulvec_pad (M : Matrix ι (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    M.submatrix id (Fin.castLE j.is_le) *ᵥ a = M *ᵥ pad_vector j a := by
  funext l
  simp only [mulVec, dotProduct, submatrix_apply, id]
  refine Fintype.sum_of_injective (Fin.castLE j.is_le) (Fin.castLE_injective _) _ _ ?_ ?_
  · intro i hi
    have h : ¬ i.val < j.val := fun h => hi ⟨⟨i.val, h⟩, rfl⟩
    simp [pad_vector, h]
  · intro k
    rw [pad_vector_cast_le_eq]

theorem composed_mulvec_pad [NumberField F] [Fintype ι] [DecidableEq ι] (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    matrix_submatrix_truncation V C j *ᵥ a = V *ᵥ (C *ᵥ pad_vector j a) := by
  rw [matrix_submatrix_truncation, submatrix_mulvec_pad, mulVec_mulVec]

theorem left_mult_composed_mulvec_pad [NumberField F] [Fintype ι] [DecidableEq ι] (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (P : Matrix ι ι F) (j : Fin (s + 1)) (a : Fin j → F) :
    (P * matrix_submatrix_truncation V C j) *ᵥ a = (P * V) *ᵥ (C *ᵥ pad_vector j a) := by
  rw [← mulVec_mulVec, composed_mulvec_pad, mulVec_mulVec]

section valuation_transfer_main
variable [NumberField F] [Fintype ι] [DecidableEq ι]

theorem membership_equiv_via_C_pad (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    a ∈ range_of_embedding (matrix_submatrix_truncation V C j) Φ ↔
      C *ᵥ pad_vector j a ∈ range_of_embedding V Φ := by
  simp only [range_of_embedding, Set.mem_ofPred_eq, left_mult_composed_mulvec_pad]

theorem composed_eq (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    infinite_place_sup_norm_witt_vector_valuation_filtration_3 (matrix_submatrix_truncation V C j) a = infinite_place_sup_norm_witt_vector_valuation_filtration_3 V (C *ᵥ pad_vector j a) := by
  simp only [infinite_place_sup_norm_witt_vector_valuation_filtration_3, composed_mulvec_pad]

end valuation_transfer_main

def C_mulVec_pad_linear_map (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    (Fin j → F) →ₗ[F] (Fin s → F) where
  toFun a := C *ᵥ pad_vector j a
  map_add' a b := by
    rw [← mulVec_add]
    congr 1
    funext i
    simp only [pad_vector, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    rw [RingHom.id_apply, ← mulVec_smul]
    congr 1
    funext i
    simp only [pad_vector, Pi.smul_apply]
    split_ifs <;> simp

theorem C_mulVec_pad_linear_map_coe (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    ⇑(C_mulVec_pad_linear_map C j) = fun a => C *ᵥ pad_vector j a :=
  rfl

theorem C_mulVec_pad_single_eq_col (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    C *ᵥ pad_vector j (Pi.single k 1) = fun i => C i (Fin.castLE j.is_le k) := by
  rw [pad_vector_single_eq_single, mulVec_single_one]
  rfl

theorem image_subset_via_pad_single (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    (fun k' i => C i k') '' {k' | k' < Fin.castLE j.is_le k} ⊆
      (fun a => C *ᵥ pad_vector j a) ''
        ((fun k' => (Pi.single k' 1 : Fin j → F)) '' {k' | k' < k}) := by
  rintro _ ⟨k', hk', rfl⟩
  have hlt : k'.val < k.val := hk'
  refine ⟨Pi.single ⟨k'.val, hlt.trans k.is_lt⟩ 1, ⟨⟨k'.val, hlt.trans k.is_lt⟩, hlt, rfl⟩, ?_⟩
  change C *ᵥ pad_vector j _ = _
  rw [C_mulVec_pad_single_eq_col]
  rfl

end column_extension_property

open column_extension_property in
theorem namespace_instance_witt_vector_valuation_filtration_3 : column_extension_property := by
  intro F ι _ _ _ _ s V Φ S hV C hC j
  have hinj : Function.Injective fun a => C *ᵥ pad_vector j a :=
    (mulVec_injective_of_det_ne_zero hC.1).comp (pad_vector_injective j)
  refine ⟨⟨fun a b h => ?_, hV.2⟩, fun k => ⟨?_, fun a ha h_deformation => ?_⟩, fun k => ?_⟩
  · rw [composed_mulvec_pad, composed_mulvec_pad] at h
    exact hinj (hV.1 h)
  · rw [membership_equiv_via_C_pad, C_mulVec_pad_single_eq_col]
    exact (hC.2 _).1
  · rw [membership_equiv_via_C_pad] at ha
    rw [composed_eq, composed_eq, C_mulVec_pad_single_eq_col]
    refine (hC.2 _).2 _ ha fun hmem => h_deformation ?_
    have h' := Submodule.span_mono (R := F) (image_subset_via_pad_single C j k) hmem
    rw [← C_mulVec_pad_linear_map_coe (C := C), Submodule.span_image] at h'
    obtain ⟨b, hb, hba⟩ := h'
    rwa [← hinj hba]
  · rw [composed_eq, C_mulVec_pad_single_eq_col]

end bounded_height_framework_2.witt_vector_valuation_filtration
