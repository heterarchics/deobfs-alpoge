import Proofs.valuation_ball_index

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Matrix
open scoped Classical

namespace valuation_mul_diagonal_scalar

theorem rel_index_product_multiplicative {G G' : Type*} [AddGroup G] [AddGroup G'] (H K : AddSubgroup G)
    (H' K' : AddSubgroup G') :
    (H.prod H').relIndex (K.prod K') = H.relIndex K * H'.relIndex K' := by
  let f : (K.prod K') →+ K × K' :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun p => ⟨⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩, rfl⟩
  have hc : (H.prod H').addSubgroupOf (K.prod K') =
      ((H.addSubgroupOf K).prod (H'.addSubgroupOf K')).comap f := by
    ext x
    simp [f, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_prod]
  rw [AddSubgroup.relIndex, AddSubgroup.relIndex, AddSubgroup.relIndex, hc,
    AddSubgroup.index_comap_of_surjective _ hf, AddSubgroup.index_prod]

def fin_succ_add_equiv_split (F : Type) [Field F] (n : ℕ) : (Fin (n + 1) → F) ≃+ (Fin 1 → F) × (Fin n → F) where
  toFun a := (fun _ => a 0, Fin.tail a)
  invFun p := Fin.cons (p.1 0) p.2
  left_inv a := Fin.cons_self_tail a
  right_inv p := by
    ext i
    · simp [Subsingleton.elim i 0]
    · simp
  map_add' _ _ := rfl

variable {F : Type} [Field F] {n : ℕ}

theorem block_diag_matrix_first_row (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F) :
    (block_diagonal_extend d B *ᵥ a) 0 = d * a 0 := by
  simp [block_diagonal_extend, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem block_diag_matrix_tail_rows (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F)
    (i : Fin n) : (block_diagonal_extend d B *ᵥ a) i.succ = (B *ᵥ Fin.tail a) i := by
  simp [block_diagonal_extend, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.tail]

variable [NumberField F]

theorem finite_place_succ_decomposition (w : FinitePlace F) :
    valuation_unit_ball_addsubgroup (n + 1) w = ((valuation_unit_ball_addsubgroup 1 w).prod (valuation_unit_ball_addsubgroup n w)).comap (fin_succ_add_equiv_split F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w (a k) ≤ 1) ↔ (∀ _ : Fin 1, w (a 0) ≤ 1) ∧ ∀ k, w (Fin.tail a k) ≤ 1
  simp [Fin.forall_fin_succ, Fin.tail]

theorem finite_place_block_diag_decomposition (w : FinitePlace F) (d : F)
    (B : Matrix (Fin n) (Fin n) F) :
    valuation_ball_comap_matrix w (block_diagonal_extend d B) =
      ((valuation_ball_comap_matrix w !![d]).prod (valuation_ball_comap_matrix w B)).comap (fin_succ_add_equiv_split F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w ((block_diagonal_extend d B *ᵥ a) k) ≤ 1) ↔
    (∀ k, w ((!![d] *ᵥ fun _ : Fin 1 => a 0) k) ≤ 1) ∧ ∀ k, w ((B *ᵥ Fin.tail a) k) ≤ 1
  simp only [Fin.forall_fin_succ, block_diag_matrix_first_row, block_diag_matrix_tail_rows]
  simp [Matrix.mulVec, dotProduct]

end valuation_mul_diagonal_scalar

theorem valuation_mul_diagonal_scalar_theorem : valuation_mul_diagonal_scalar := by
  intro F _ _ n w d B
  unfold infinite_place_index
  change (valuation_unit_ball_addsubgroup (n + 1) w).relIndex (valuation_ball_comap_matrix w (block_diagonal_extend d B)) =
    (valuation_unit_ball_addsubgroup 1 w).relIndex (valuation_ball_comap_matrix w !![d]) * (valuation_unit_ball_addsubgroup n w).relIndex (valuation_ball_comap_matrix w B)
  rw [valuation_mul_diagonal_scalar.finite_place_succ_decomposition, valuation_mul_diagonal_scalar.finite_place_block_diag_decomposition,
    AddSubgroup.comap_equiv_eq_map_symm, AddSubgroup.comap_equiv_eq_map_symm,
    AddSubgroup.relIndex_map_map_of_injective _ _ (valuation_mul_diagonal_scalar.fin_succ_add_equiv_split F n).symm.injective,
    valuation_mul_diagonal_scalar.rel_index_product_multiplicative]

end bounded_height_framework_2.witt_vector_valuation_filtration
