module

public import Proofs.distance_structure_axioms

@[expose] public section

open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.submodule_rank_annihilator

variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{0} R}

structure global_zeta_properties (l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ) : Prop where
  mono : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → l A ≤ l B
  zeta_submodule_rank : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    l A = l (A ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t ⊥) + l (A.map t)

namespace global_zeta_properties
variable {l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ} (h : global_zeta_properties l) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem app_bot : l (⊥ : M.Sub ι) = 0 := by
  have := h.zeta_submodule_rank (0 : Matrix ι ι R) ⊥
  rw [bot_inf_eq, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_3] at this
  linarith

theorem length_map_matrix_eq (t : Matrix κ ι R) (A : M.Sub ι) (hA : ∀ x ∈ A.1, base_tag_true M.W t x = 0 → x = 0) :
    l (A.map t) = l A := by
  have : A ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t ⊥ = ⊥ := bot_unique fun x hx => hA x hx.1 hx.2
  rw [h.zeta_submodule_rank t A, this, h.app_bot, zero_add]

theorem length_sum_inl_eq (X : M.Sub (ι ⊕ κ)) (A : M.Sub ι) (hX : ∀ x ∈ X.1, x ∘ Sum.inl = 0 → x ∘ Sum.inr = 0)
    (hA : ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ Sum.inl = y) : l X = l A := by
  rw [← h.length_map_matrix_eq (if_then_pick R Sum.inl) X fun x hx e => ?_]
  · exact congrArg l (matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun y => matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_of_linearMap_mem.trans (hA y).symm)
  · rw [reindex_map_apply_eq_comp] at e
    funext k
    cases k with
    | inl i => exact congrFun e i
    | inr k => exact congrFun (hX x hx e) k

theorem Sub_sum (A : M.Sub ι) (B : M.Sub κ) : l (A.Sub_sum B) = l A + l B := by
  have existence_of_differentiable_determinant_function : ∀ x : ι ⊕ κ → M.W, x ∈ (matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (if_then_pick R Sum.inr) (⊥ : M.Sub κ)).1 ↔ x ∘ Sum.inr = 0 :=
    fun x => matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_of_linearMap_mem
  rw [h.zeta_submodule_rank (if_then_pick R Sum.inr) (A.Sub_sum B)]
  congr 1
  · refine h.length_sum_inl_eq _ A (fun x hx _ => (existence_of_differentiable_determinant_function x).1 hx.2) fun y => ⟨fun hy => ?_, ?_⟩
    · exact ⟨Sum.elim y 0, ⟨⟨hy, B.1.zero_mem⟩, (existence_of_differentiable_determinant_function _).2 rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx.1.1
  · refine congrArg l (matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun y => matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_of_linearMap_mem.trans ⟨?_, fun hy => ?_⟩)
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · exact ⟨Sum.elim 0 y, ⟨A.1.zero_mem, hy⟩, rfl⟩

theorem map_sup_2 (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    l (A.map t ⊔ B) + l (A ⊓ B.reindex_T t) = l A + l B := by
  classical
  have hact : ∀ x : ι ⊕ κ → M.W, base_tag_true M.W (Matrix.fromCols t 1) x = base_tag_true M.W t (x ∘ Sum.inl) + x ∘ Sum.inr :=
    fun x => by rw [matrix_toLin_fromCols, mulVec_one_x]; rfl
  rw [← h.Sub_sum A B, h.zeta_submodule_rank (Matrix.fromCols t 1) (A.Sub_sum B), add_comm]
  congr 1
  · refine (h.length_sum_inl_eq _ _ (fun x hx e => ?_) fun y => ⟨fun hy => ?_, ?_⟩).symm
    · have : base_tag_true M.W (Matrix.fromCols t 1) x = 0 := hx.2
      rwa [hact, e, map_zero, zero_add] at this
    · exact ⟨Sum.elim y (-base_tag_true M.W t y), ⟨⟨hy.1, B.1.neg_mem hy.2⟩, (hact _).trans (add_neg_cancel _)⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have e : base_tag_true M.W t (x ∘ Sum.inl) + x ∘ Sum.inr = 0 := (hact x).symm.trans hx.2
      refine ⟨hx.1.1, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap.2 ?_⟩
      rw [eq_neg_of_add_eq_zero_left e]
      exact B.1.neg_mem hx.1.2
  · refine congrArg l (matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun y => Submodule.mem_sup.trans ⟨?_, ?_⟩)
    · rintro ⟨_, ⟨u, hu, rfl⟩, v, boolean_component_weight, rfl⟩
      exact ⟨Sum.elim u v, ⟨hu, boolean_component_weight⟩, hact _⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨_, hx.1, rfl⟩, _, hx.2, (hact x).symm⟩

theorem length_is_matroid_rank : distance_axioms_entropy_decomposition_determinant M fun A B => ENNReal.ofReal (l A - l (A ⊓ B)) where
  rel_eq_zero_of_le_modular_lattice_metric e := by simp only [inf_eq_left.2 e, sub_self, ENNReal.ofReal_zero]
  rel_inf_eq_rel A B := by simp only [inf_left_idem]
  rel_add hCB hBA := by
    simp only [inf_eq_right.2 hCB, inf_eq_right.2 hBA, inf_eq_right.2 (hCB.trans hBA)]
    rw [← ENNReal.ofReal_add (sub_nonneg.2 (h.mono hBA)) (sub_nonneg.2 (h.mono hCB)), sub_add_sub_cancel]
  rel_map t A B := by
    simp only [inf_eq_right.2 (le_sup_right : B ≤ A.map t ⊔ B)]
    congr 1
    linarith [h.map_sup_2 t A B]

end global_zeta_properties
end entropy_decomposition_determinant.submodule_rank_annihilator
