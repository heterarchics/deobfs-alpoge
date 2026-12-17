import Proofs.scalar_extension_lattices

open entropy_decomposition_determinant
open scoped ENNReal

namespace bounded_height_framework_2.algebraic_number_theory_minkowski

private theorem block_matrix_map_f {ι κ : Type} (n : Type) [DecidableEq n] (f : κ → ι) :
    scalar_block_matrix_algebraic_number_theory_minkowski_2 n (if_then_pick ℤ f) = if_then_pick ℤ (Prod.map f id : κ × n → ι × n) := by
  classical
  ext k i
  obtain ⟨k, j⟩ := k
  obtain ⟨i, j'⟩ := i
  by_cases hj : j = j' <;> by_cases hi : i = f k <;> simp [scalar_block_matrix_algebraic_number_theory_minkowski_2, if_then_pick, Prod.ext_iff, hj, hi, eq_comm]

private theorem infimum_of_injections_equals_sumProdDistrib {M : matroid_structure_entropy_decomposition_determinant_2 ℤ} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n]
    [DecidableEq n] (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) :
    X.reindex_T (scalar_block_matrix_algebraic_number_theory_minkowski_2 n (if_then_pick ℤ Sum.inl)) ⊓ Y.reindex_T (scalar_block_matrix_algebraic_number_theory_minkowski_2 n (if_then_pick ℤ Sum.inr)) =
      (X.Sub_sum Y).map (if_then_pick ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [block_matrix_map_f, block_matrix_map_f]
  ext y
  simp only [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_inf_carrier, Submodule.mem_inf, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_of_linearMap_mem, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_of_linearMap_mem, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_sup]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨y ∘ (Equiv.sumProdDistrib ι κ n).symm, ⟨h1, h2⟩, funext fun p => by simp⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩

section Power
variable {T T' : ring_like_structure_on_relation} {n : Type} [Fintype n] [DecidableEq n] (h : tensor_extension_data T T' n) (a : T.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant))

private def equiv_submodule_action (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {ι : Type} [Fintype ι] (S : T'.Sub ι) : T'.Sub ι :=
  (h.e ι).symm (a.app g (h.e ι S))

private theorem equiv_submodule_action_roundtrip (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {ι : Type} [Fintype ι] (S : T'.Sub ι) :
    h.e ι (equiv_submodule_action h a g S) = a.app g (h.e ι S) :=
  (h.e ι).apply_symm_apply _

private theorem e_decompose_sum {ι κ : Type} [Fintype ι] [Fintype κ] (S : T'.Sub ι) (B : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.Sub_sum B) = ((h.e ι S).Sub_sum (h.e κ B)).map (if_then_pick ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_prod_eq_inf_map, OrderIso.map_inf, h.comap, h.comap, infimum_of_injections_equals_sumProdDistrib]

end Power

theorem main_theorem_28 : equivariant_section_property := by
  intro T T' n _ _ _ h a
  have card : (Fintype.card n : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hC : ∀ {ι : Type} [Fintype ι] {S : T'.Sub ι}, S ∈ T'.C ι → h.e ι S ∈ T.C (ι × n) :=
    fun hS => (h.mem _).1 hS
  refine ⟨{
    app := equiv_submodule_action h a
    mem := ?_, one := ?_, mul := ?_, rel := ?_, o := ?_, sup := ?_, map := ?_, inf_map_2 := ?_,
    Sub_sum := ?_, power_sum_product_bound := ?_ }, fun g ι _ S => equiv_submodule_action_roundtrip h a g S⟩
  · intro g ι _ S hS
    exact (h.mem _).2 (by rw [equiv_submodule_action_roundtrip]; exact a.mem g _ (hC hS))
  · intro ι _ S hS
    apply (h.e ι).injective
    rw [equiv_submodule_action_roundtrip, a.one _ (hC hS)]
  · intro g k ι _ S hS
    apply (h.e ι).injective
    simp only [equiv_submodule_action_roundtrip]
    exact a.mul g k _ (hC hS)
  · intro g ι _ S hS S' hS'
    have e := h.rel (equiv_submodule_action h a g S) (equiv_submodule_action h a g S')
    rw [equiv_submodule_action_roundtrip, equiv_submodule_action_roundtrip, a.rel g _ (hC hS) _ (hC hS'), ← h.rel S S'] at e
    exact (ENNReal.mul_right_inj card (ENNReal.natCast_ne_top _)).1 e
  · intro g ι _
    apply (h.e ι).injective
    rw [equiv_submodule_action_roundtrip, h.o, a.o]
  · intro g ι _ S hS S' hS'
    apply (h.e ι).injective
    simp only [equiv_submodule_action_roundtrip, OrderIso.map_sup]
    exact a.sup g _ (hC hS) _ (hC hS')
  · intro g ι κ _ _ t S hS
    apply (h.e κ).injective
    simp only [equiv_submodule_action_roundtrip, h.map]
    exact a.map g _ _ (hC hS)
  · intro g ι κ _ _ t S hS B hB
    apply (h.e ι).injective
    simp only [equiv_submodule_action_roundtrip, OrderIso.map_inf, h.comap]
    exact a.inf_map_2 g _ _ (hC hS) _ (hC hB)
  · intro g ι κ _ _ S hS B hB
    apply (h.e (ι ⊕ κ)).injective
    simp only [equiv_submodule_action_roundtrip, e_decompose_sum]
    rw [a.map g _ _ (T.sum_submodule_mem_2 _ (hC hS) _ (hC hB)), a.Sub_sum g _ (hC hS) _ (hC hB)]
  · intro g t ι _ S hS
    apply (h.e ι).injective
    simp only [equiv_submodule_action_roundtrip, h.power_sum_product_bound]
    exact a.power_sum_product_bound g t _ (hC hS)

end bounded_height_framework_2.algebraic_number_theory_minkowski
