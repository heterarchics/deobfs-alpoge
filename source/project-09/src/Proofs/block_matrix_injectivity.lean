module

public import Proofs.matrix_prime_defect
public import Proofs.submodule_lattice_basic

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace adelic_structure
open matroid_structure_entropy_decomposition_determinant_2.Sub
variable {A : adelic_structure} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem mem_equiv_iff {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} :
    x ∈ (bounded_equiv e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, entropy_decomposition_determinant.base_tag_true A.M.W (equivalence_permutation_matrix ℚ e) z = fun k => z (e.symm k) :=
    matrix_vecMul_of_selection_matrix e.symm _ (by simp [equivalence_permutation_matrix]) fun k i hi => by simpa [equivalence_permutation_matrix, ← Equiv.eq_symm_apply] using hi
  refine ⟨fun ⟨z, hz, e'⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩
  · rw [← e', key]; simpa using hz
  · rw [key]; simp

private theorem sub_mem_sum_inr {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} :
    x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  have key : entropy_decomposition_determinant.base_tag_true A.M.W (matrix_map_int_to_ring ℚ (right_inclusion_matrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
    classical
    ext (j | j) <;> simp [mulVec_apply_x, right_inclusion_matrix, Sum.inr.injEq]
  rw [mem_sub_comap, key]

private theorem mem_of_sum_iff {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} :
    x ∈ (invariant_x S).1 ↔ ∃ z ∈ S.1, (fun i => z (.inl i)) = x := by
  have key : ∀ z : ι ⊕ κ → A.M.W, entropy_decomposition_determinant.base_tag_true A.M.W (matrix_map_int_to_ring ℚ (left_inclusion_matrix ι κ)) z = fun i => z (.inl i) :=
    matrix_vecMul_of_selection_matrix Sum.inl _ (by simp [left_inclusion_matrix]) (by simp +contextual [left_inclusion_matrix])
  simp only [mem_sub_map, key]

private def extend_matrix_rows [DecidableEq ι] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) ι ℤ := Matrix.fromRows t 1
private def block_matrix_construction_submodule_elimination_and_entropy [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) (ι ⊕ κ) ℤ :=
  Matrix.fromBlocks t (-1) 1 0

omit [Fintype κ] in
private theorem extend_matrix_mulvec_injective [DecidableEq ι] (t : Matrix κ ι ℤ) : Function.Injective (extend_matrix_rows t).mulVec := by
  intro x y h
  funext i
  simpa [extend_matrix_rows, Matrix.fromRows_mulVec] using congrFun h (.inr i)

private theorem block_matrix_mulvec_injective [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) :
    Function.Injective (block_matrix_construction_submodule_elimination_and_entropy t).mulVec := by
  intro x y h
  have h₁ : x ∘ Sum.inl = y ∘ Sum.inl := funext fun i => by
    simpa [block_matrix_construction_submodule_elimination_and_entropy, Matrix.fromBlocks_mulVec] using congrFun h (.inr i)
  have h₂ : x ∘ Sum.inr = y ∘ Sum.inr := funext fun k => by
    simpa [block_matrix_construction_submodule_elimination_and_entropy, Matrix.fromBlocks_mulVec, h₁, Matrix.neg_mulVec] using congrFun h (.inl k)
  rw [← Sum.elim_comp_inl_inr x, h₁, h₂, Sum.elim_comp_inl_inr]

omit [Fintype ι] in
private theorem rank_one_eq_one [DecidableEq ι] : matrix_map_int_to_ring ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

omit [Fintype κ] in
private theorem cast_extended_matrix_action [DecidableEq ι] (t : Matrix κ ι ℤ) (x : ι → A.M.W) :
    entropy_decomposition_determinant.base_tag_true A.M.W (matrix_map_int_to_ring ℚ (extend_matrix_rows t)) x = Sum.elim (entropy_decomposition_determinant.base_tag_true A.M.W (matrix_map_int_to_ring ℚ t) x) x := by
  rw [extend_matrix_rows, matrix_map_int_to_ring, Matrix.fromRows_map, matrix_toLin_fromRows, ← matrix_map_int_to_ring, ← matrix_map_int_to_ring, rank_one_eq_one, mulVec_one_x]

private theorem elim_map_equiv_sum_elim [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (x : ι ⊕ κ → A.M.W) :
    entropy_decomposition_determinant.base_tag_true A.M.W (matrix_map_int_to_ring ℚ (block_matrix_construction_submodule_elimination_and_entropy t)) x =
      Sum.elim (entropy_decomposition_determinant.base_tag_true A.M.W (matrix_map_int_to_ring ℚ t) (fun i => x (.inl i)) - fun k => x (.inr k)) fun i => x (.inl i) := by
  have e : matrix_map_int_to_ring ℚ (block_matrix_construction_submodule_elimination_and_entropy t) = Matrix.fromBlocks (matrix_map_int_to_ring ℚ t) (-1) 1 0 := by
    ext (k | i) (i' | k') <;> simp [block_matrix_construction_submodule_elimination_and_entropy, Matrix.one_apply]
  rw [e, matrix_toLin_fromBlocks, matrix_toLin_neg_apply, mulVec_one_x, mulVec_one_x, mulVec_zero_2, add_zero, sub_eq_add_neg]

private theorem preimage_of_transpose_eq_original [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    invariant_x (mapped_sub (extend_matrix_rows t) S) = mapped_sub t S := by
  refine sub_ext_iff_mem fun y => ?_
  rw [mem_of_sum_iff]
  exact ⟨fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, by rw [← e', ← e, cast_extended_matrix_action]; rfl⟩,
    fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, by rw [cast_extended_matrix_action, e]; rfl⟩⟩

private theorem flat_of_combined_preimage_eq_inf [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    flat (mapped_sub (block_matrix_construction_submodule_elimination_and_entropy t) (sub_equiv_congr S S')) = S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring ℚ t) S' := by
  refine sub_ext_iff_mem fun x => ?_
  rw [sub_mem_sum_inr, mem_submodule_inf_iff, mem_sub_comap, mem_sub_map]
  constructor
  · rintro ⟨z, ⟨hz, hz'⟩, e⟩
    rw [elim_map_equiv_sum_elim] at e
    have e₁ : (fun i => z (.inl i)) = x := funext fun i => congrFun e (.inr i)
    have e₂ : entropy_decomposition_determinant.base_tag_true A.M.W (matrix_map_int_to_ring ℚ t) (fun i => z (.inl i)) = fun k => z (.inr k) :=
      sub_eq_zero.1 (funext fun k => congrFun e (.inl k))
    rw [← e₁, e₂]
    exact ⟨hz, hz'⟩
  · rintro ⟨hx, hx'⟩
    refine ⟨Sum.elim x (entropy_decomposition_determinant.base_tag_true A.M.W (matrix_map_int_to_ring ℚ t) x), ⟨hx, hx'⟩, ?_⟩
    rw [elim_map_equiv_sum_elim]
    simp

private theorem preimage_of_identity_combined_eq_sup [DecidableEq ι] (S S' : A.M.Sub ι) :
    mapped_sub (Matrix.fromCols 1 1) (sub_equiv_congr S S') = S ⊔ S' := by
  have key : ∀ z : ι ⊕ ι → A.M.W, entropy_decomposition_determinant.base_tag_true A.M.W (matrix_map_int_to_ring ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1)) z =
      (fun i => z (.inl i)) + fun i => z (.inr i) := fun z => by
    rw [matrix_map_int_to_ring, Matrix.fromCols_map, matrix_toLin_fromCols, ← matrix_map_int_to_ring, rank_one_eq_one, mulVec_one_x, mulVec_one_x]
  refine sub_ext_iff_mem fun x => ?_
  rw [submodule_sup_mem_iff, mem_sub_map]
  exact ⟨fun ⟨z, hz, e⟩ => ⟨_, hz.1, _, hz.2, by rw [← e, key]; rfl⟩,
    fun ⟨y, hy, y', hy', e⟩ => ⟨Sum.elim y y', ⟨hy, hy'⟩, by rw [key, ← e]; rfl⟩⟩

private theorem rational_matrix_scalar_integer (t : Matrix κ ι ℚ) : ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • matrix_map_int_to_ring ℚ t' :=
  ⟨(t.den : ℚ)⁻¹, t.num, (inv_ne_zero (Nat.cast_ne_zero.2 t.den_ne_zero)).isUnit, t.inv_denom_smul_num.symm⟩

structure submodule_property_class (Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop) : Prop where
  top : Q Unit ⊤
  sum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {S' : A.M.Sub κ}, Q ι S → Q κ S' →
    Q (ι ⊕ κ) (sub_equiv_congr S S')
  perm : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) {S : A.M.Sub ι}, Q ι S → Q κ (bounded_equiv e S)
  mapped_sub : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : A.M.Sub ι},
    Function.Injective g.mulVec → Q ι S → Q κ (mapped_sub g S)
  flat : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q κ (flat S)
  invariant_x : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q ι (invariant_x S)

namespace submodule_property_class
variable {Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop} (hQ : submodule_property_class Q)
include hQ

theorem empty_index_submodule_satisfies_Q [IsEmpty κ] (S : A.M.Sub κ) : Q κ S := by
  have := hQ.flat (hQ.perm (Equiv.sumEmpty Unit κ).symm hQ.top)
  rwa [submodule_eq_of_isEmpty (adelic_structure.flat _) S] at this

theorem bottom_submodule_satisfies_Q (ι : Type) [Fintype ι] : Q ι ⊥ := by
  have := hQ.mapped_sub (0 : Matrix ι Empty ℤ) (Function.injective_of_subsingleton _) (hQ.empty_index_submodule_satisfies_Q ⊥)
  rwa [adelic_structure.mapped_sub, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_3] at this

theorem top_submodule_perm_preserves_Q (e : ι ≃ κ) (h : Q ι ⊤) : Q κ ⊤ := by
  have e' : adelic_structure.bounded_equiv e (⊤ : A.M.Sub ι) = ⊤ := sub_ext_iff_mem fun x => iff_of_true (mem_equiv_iff.2 (top_sub_contains_all _)) (top_sub_contains_all x)
  exact e' ▸ hQ.perm e h

theorem top_mem_D (ι : Type) [Fintype ι] : Q ι ⊤ := by
  refine Fintype.induction_empty_option (P := fun ι _ => Q ι ⊤)
    (fun α β _ e h => @top_submodule_perm_preserves_Q _ _ _ (Fintype.ofEquiv β e.symm) _ _ hQ e h) (hQ.empty_index_submodule_satisfies_Q ⊤)
    (fun α _ h => ?_) ι
  have := hQ.sum h hQ.top
  rw [sub_equiv_congr, submodule_prod_top] at this
  exact hQ.top_submodule_perm_preserves_Q (Equiv.optionEquivSumPUnit α).symm this

theorem preimage_preserves_Q (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : Q ι S) : Q κ (adelic_structure.mapped_sub t S) := by
  classical
  exact preimage_of_transpose_eq_original t S ▸ hQ.invariant_x (hQ.mapped_sub _ (extend_matrix_mulvec_injective t) h)

theorem inf_image_preserves_Q (t : Matrix κ ι ℤ) {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Q ι S) (h' : Q κ S') :
    Q ι (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring ℚ t) S') := by
  classical
  exact flat_of_combined_preimage_eq_inf t S S' ▸ hQ.flat (hQ.mapped_sub _ (block_matrix_mulvec_injective t) (hQ.sum h h'))

theorem span_from_unit_satisfies_Q {𝒰 : Set (A.M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Q Unit U) {S : A.M.Sub ι} (h : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι S) :
    Q ι S := by
  classical
  induction h with
  | gen h => exact h𝒰 _ h
  | bot ι => exact hQ.bottom_submodule_satisfies_Q ι
  | inf _ _ h h' =>
    have := hQ.inf_image_preserves_Q 1 h h'
    rwa [rank_one_eq_one, sub_comap_one] at this
  | sup _ _ h h' =>
    rw [← preimage_of_identity_combined_eq_sup]
    exact hQ.preimage_preserves_Q _ (hQ.sum h h')
  | map t _ h =>
    obtain ⟨c, t', hc, rfl⟩ := rational_matrix_scalar_integer t
    rw [submodule_map_smul_matrix_eq hc]
    exact hQ.preimage_preserves_Q t' h
  | comap t _ h =>
    obtain ⟨c, t', hc, rfl⟩ := rational_matrix_scalar_integer t
    have := hQ.inf_image_preserves_Q t' (hQ.top_mem_D _) h
    rwa [top_inf_eq, ← submodule_comap_smul_matrix_eq hc] at this
end submodule_property_class

end adelic_structure
end entropy_decomposition_determinant
