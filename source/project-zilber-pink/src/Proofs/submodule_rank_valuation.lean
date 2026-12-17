module

public import Proofs.distance_structure_axioms

@[expose] public section

open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.submodule_rank_annihilator

variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{0} R}

structure global_zeta_properties (l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ) : Prop where
  mono : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → l A ≤ l B
  zeta_submodule_rank : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    l A = l (A ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥) + l (A.map t)

namespace global_zeta_properties
variable {l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ} (h : global_zeta_properties l)
  {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem bot_2 : l (⊥ : M.Sub ι) = 0 := by
  simpa using h.zeta_submodule_rank (0 : Matrix ι ι R) (⊥ : M.Sub ι)

theorem l_map_matrix_preserves (t : Matrix κ ι R) (A : M.Sub ι) (hA : ∀ x ∈ A.1, multiplicative_action_instance M.W t x = 0 → x = 0) :
    l (A.map t) = l A := by
  have e : A ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥ = ⊥ := le_bot_iff.1 <| matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.2 fun x hx => by
    simp at hx ⊢
    exact hA x hx.1 hx.2
  rw [h.zeta_submodule_rank t A, e, h.bot_2, zero_add]

private theorem l_index_map_preserves {ι' : Type} [Fintype ι'] (f : ι → ι') (X : M.Sub ι') (A : M.Sub ι)
    (hX : ∀ x ∈ X.1, x ∘ f = 0 → x = 0) (hA : ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ f = y) :
    l X = l A := by
  rw [show A = X.map (ite_choice R f) from matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun y => by rw [hA, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_pi_index_mem_iff]]
  exact (h.l_map_matrix_preserves _ X fun x hx h0 => hX x hx (by rwa [reindex_map_apply_eq_comp] at h0)).symm

theorem l_sum_inl_preserves (X : M.Sub (ι ⊕ κ)) (A : M.Sub ι)
    (hX : ∀ x ∈ X.1, x ∘ Sum.inl = 0 → x ∘ Sum.inr = 0)
    (hA : ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ Sum.inl = y) : l X = l A :=
  h.l_index_map_preserves _ X A (fun x hx h0 => by
    ext (i | k)
    exacts [congrFun h0 i, congrFun (hX x hx h0) k]) hA

theorem sum_submodule (A : M.Sub ι) (B : M.Sub κ) : l (A.sum_submodule B) = l A + l B := by
  rw [h.zeta_submodule_rank (ite_choice R Sum.inl), add_comm, show (A.sum_submodule B).map (ite_choice R Sum.inl) = A from
    matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun y => matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_pi_index_mem_iff.trans ⟨fun ⟨x, hx, hy⟩ => hy ▸ (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup.1 hx).1,
      fun hy => ⟨Sum.elim y 0, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup.2 ⟨hy, B.1.zero_mem⟩, rfl⟩⟩]
  congr 1
  refine h.l_index_map_preserves Sum.inr _ B (fun x hx h0 => ?_) fun y => ?_ <;>
    simp [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup] at *
  · ext (i | k)
    exacts [congrFun hx.2 i, congrFun h0 k]
  · exact ⟨fun hy => ⟨Sum.elim 0 y, ⟨⟨A.1.zero_mem, hy⟩, rfl⟩, rfl⟩,
      fun ⟨x, hx, hy⟩ => hy ▸ hx.1.2⟩

theorem l_modular_identity (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    l (A.map t ⊔ B) + l (A ⊓ B.preimage_2 t) = l A + l B := by
  classical
  have hI : (A.sum_submodule B).map (Matrix.fromCols t 1) = A.map t ⊔ B := by
    ext y
    simp [Submodule.mem_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup, matrix_vec_mul_fromCols]
    exact ⟨fun ⟨x, ⟨ha, hb⟩, e⟩ => ⟨_, ha, _, hb, e⟩,
      fun ⟨a, ha, b, hb, e⟩ => ⟨Sum.elim a b, ⟨ha, hb⟩, e⟩⟩
  have hK : l (A.sum_submodule B ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (Matrix.fromCols t 1) ⊥) = l (A ⊓ B.preimage_2 t) := by
    refine h.l_sum_inl_preserves _ _ (fun x hx h0 => ?_) fun y => ?_ <;>
      simp [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup, matrix_vec_mul_fromCols, Function.comp_def] at *
    · simpa [h0] using hx.2
    · refine ⟨fun ⟨ha, hb⟩ => ⟨Sum.elim y (-multiplicative_action_instance M.W t y), ⟨⟨ha, B.1.neg_mem hb⟩,
        add_neg_cancel _⟩, rfl⟩, fun ⟨x, ⟨⟨ha, hb⟩, hx⟩, e⟩ =>
          e ▸ ⟨ha, eq_neg_of_add_eq_zero_left hx ▸ B.1.neg_mem hb⟩⟩
  linarith [hI ▸ hK ▸ h.zeta_submodule_rank (Matrix.fromCols t 1) (A.sum_submodule B), h.sum_submodule A B]

theorem l_as_valuation : distance_axioms_entropy_decomposition_determinant M fun A B => ENNReal.ofReal (l A - l (A ⊓ B)) where
  rel_zero_of_le hAB := by simp [inf_eq_left.2 hAB]
  rel_inf_eq_rel A B := by rw [inf_left_idem]
  rel_add hCB hBA := by
    rw [inf_eq_right.2 (hCB.trans hBA), inf_eq_right.2 hBA, inf_eq_right.2 hCB,
      ← ENNReal.ofReal_add (sub_nonneg.2 (h.mono hBA)) (sub_nonneg.2 (h.mono hCB)),
      sub_add_sub_cancel]
  rel_map t A B := by
    rw [inf_eq_right.2 le_sup_right]
    congr 1
    linarith [h.l_modular_identity t A B]

end global_zeta_properties
end entropy_decomposition_determinant.submodule_rank_annihilator
