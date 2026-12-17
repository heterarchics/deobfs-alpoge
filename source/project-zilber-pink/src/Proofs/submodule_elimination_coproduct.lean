module

public import Proofs.matrix_prime_defect
public import Proofs.submodule_lattice_operations

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matroid_structure_entropy_decomposition_determinant_3
open matroid_structure_entropy_decomposition_determinant_4.Sub
variable {A : matroid_structure_entropy_decomposition_determinant_3} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem equiv_reindex_apply (e : ι ≃ κ) (y : ι → A.M.W) :
    entropy_decomposition_determinant.multiplicative_action_instance A.M.W (equivalence_permutation_matrix ℚ e) y = fun k => y (e.symm k) :=
  matrix_selection_composition _ _ (fun k => by simp [equivalence_permutation_matrix]) (fun k i hi => by
    simp only [equivalence_permutation_matrix, ite_eq_right_iff, one_ne_zero]; rintro rfl; simp at hi) y
private theorem sum_elim_zero (x : κ → A.M.W) :
    entropy_decomposition_determinant.multiplicative_action_instance A.M.W (matrix_map_int_to_ring ℚ (right_inclusion_matrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  funext j; cases j <;> simp [mulVec_apply_x, right_inclusion_matrix]
private theorem sum_inl_reindex_eq_inl_comp (z : ι ⊕ κ → A.M.W) :
    entropy_decomposition_determinant.multiplicative_action_instance A.M.W (matrix_map_int_to_ring ℚ (left_inclusion_matrix ι κ)) z = fun i => z (.inl i) := by
  classical
  funext i; simp [mulVec_apply_x, left_inclusion_matrix]
private theorem mem_reindex_iff_comp {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} :
    x ∈ (perm_2 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  rw [show perm_2 e S = matroid_structure_entropy_decomposition_determinant_4.Sub.map (equivalence_permutation_matrix ℚ e) S from rfl, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists]
  refine ⟨fun ⟨y, hy, h⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩ <;> simp only [equiv_reindex_apply] at * <;> subst_vars
  · simpa using hy
  · simp
private theorem mem_comap_sum_map_iff {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} :
    x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  rw [← sum_elim_zero]; rfl
private theorem sub_sum_inl_mem_iff {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} :
    x ∈ (submodule_map_sum_elim_zero S).1 ↔ ∃ z ∈ S.1, (fun i => z (.inl i)) = x := by
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.trans (by simp only [sum_inl_reindex_eq_inl_comp])

private def extend_matrix_rows [DecidableEq ι] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) ι ℤ := Matrix.fromRows t 1
private def block_matrix_construction_submodule_elimination_and_entropy [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) (ι ⊕ κ) ℤ :=
  Matrix.fromBlocks t (-1) 1 0

omit [Fintype κ] in
private theorem mulVec_injective_of_matrix [DecidableEq ι] (t : Matrix κ ι ℤ) :
    Function.Injective (extend_matrix_rows t).mulVec := by
  intro v w h
  funext i
  simpa [extend_matrix_rows, Matrix.fromRows_mulVec] using congrFun h (.inr i)
private theorem mulVec_injective_of_matrix_symm [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) :
    Function.Injective (block_matrix_construction_submodule_elimination_and_entropy t).mulVec := by
  intro v w h
  have h1 : ∀ i, v (.inl i) = w (.inl i) := fun i => by
    simpa [block_matrix_construction_submodule_elimination_and_entropy, Matrix.fromBlocks_mulVec] using congrFun h (.inr i)
  have e : v ∘ Sum.inl = w ∘ Sum.inl := funext h1
  funext j
  cases j with
  | inl i => exact h1 i
  | inr k => simpa [block_matrix_construction_submodule_elimination_and_entropy, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, e] using congrFun h (.inl k)
omit [Fintype ι] in
private theorem rank_one_eq_one [DecidableEq ι] : matrix_map_int_to_ring ℚ (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; simp [Matrix.one_apply]
omit [Fintype κ] in
private theorem coproduct_map_decomposition_submodule_elimination_and_entropy [DecidableEq ι] (t : Matrix κ ι ℤ) (x : ι → A.M.W) :
    entropy_decomposition_determinant.multiplicative_action_instance A.M.W (matrix_map_int_to_ring ℚ (extend_matrix_rows t)) x = Sum.elim (entropy_decomposition_determinant.multiplicative_action_instance A.M.W (matrix_map_int_to_ring ℚ t) x) x := by
  funext j; cases j <;> simp [mulVec_apply_x, extend_matrix_rows, Matrix.one_apply]
private theorem elim_map_sum_eq_sub_elim [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (x : ι ⊕ κ → A.M.W) :
    entropy_decomposition_determinant.multiplicative_action_instance A.M.W (matrix_map_int_to_ring ℚ (block_matrix_construction_submodule_elimination_and_entropy t)) x =
      Sum.elim (entropy_decomposition_determinant.multiplicative_action_instance A.M.W (matrix_map_int_to_ring ℚ t) (fun i => x (.inl i)) - fun k => x (.inr k))
        fun i => x (.inl i) := by
  funext j
  cases j <;> simp [mulVec_apply_x, block_matrix_construction_submodule_elimination_and_entropy, Fintype.sum_sum_type, Matrix.one_apply, sub_eq_add_neg]
private theorem map_of_rationalized_matrix_eq_map [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    submodule_map_sum_elim_zero (g_S_bound (extend_matrix_rows t) S) = g_S_bound t S := by
  exact sub_ext_submodule_lattice_operations fun x => by simp [coproduct_map_decomposition_submodule_elimination_and_entropy, sum_inl_reindex_eq_inl_comp]
private theorem flat_of_map_pair_eq_inf [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (S' : A.M.Sub κ) :
    flat (g_S_bound (block_matrix_construction_submodule_elimination_and_entropy t) (finsum_is_O_of_each_is_O S S')) = S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ t) S' := by
  refine sub_ext_submodule_lattice_operations fun x => ?_
  simp only [sum_elim_zero, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists, elim_map_sum_eq_sub_elim, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x,
    matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, e⟩
    obtain ⟨e1, rfl⟩ := Sum.elim_eq_iff.1 e
    exact ⟨h1, by rwa [sub_eq_zero.1 e1]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Sum.elim x (entropy_decomposition_determinant.multiplicative_action_instance A.M.W (matrix_map_int_to_ring ℚ t) x), ⟨h1, h2⟩, by simp⟩
private theorem map_of_single_col_eq_sup [DecidableEq ι] (S S' : A.M.Sub ι) :
    g_S_bound (Matrix.fromCols 1 1) (finsum_is_O_of_each_is_O S S') = S ⊔ S' := by
  have h (z : ι ⊕ ι → A.M.W) : entropy_decomposition_determinant.multiplicative_action_instance A.M.W (matrix_map_int_to_ring ℚ (Matrix.fromCols 1 1)) z =
      (fun i => z (.inl i)) + fun i => z (.inr i) := by
    funext i; simp [mulVec_apply_x, Fintype.sum_sum_type, Matrix.one_apply]
  refine sub_ext_submodule_lattice_operations fun x => ?_
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_mem_iff, h]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩; exact ⟨_, h1, _, h2, rfl⟩
  · rintro ⟨y, hy, w, hw, rfl⟩; exact ⟨Sum.elim y w, ⟨hy, hw⟩, rfl⟩
private theorem rational_matrix_is_unit_scalar_integer (t : Matrix κ ι ℚ) :
    ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • matrix_map_int_to_ring ℚ t' := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : κ × ι => t p.1 p.2
  choose t' ht' using fun p => RingHom.mem_rangeS.1 (hb p)
  have corollary_Q : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
  refine ⟨((b : ℤ) : ℚ)⁻¹, fun k i => t' (k, i), isUnit_iff_ne_zero.2 (inv_ne_zero corollary_Q), ?_⟩
  ext k i
  have h := ht' (k, i)
  simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at h
  show t k i = _ * ((t' (k, i) : ℤ) : ℚ)
  rw [h, inv_mul_cancel_left₀ corollary_Q]

structure submodule_property_class (Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop) : Prop where
  top : Q Unit ⊤
  sum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {S' : A.M.Sub κ}, Q ι S → Q κ S' →
    Q (ι ⊕ κ) (finsum_is_O_of_each_is_O S S')
  perm : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) {S : A.M.Sub ι}, Q ι S → Q κ (perm_2 e S)
  g_S_bound : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : A.M.Sub ι},
    Function.Injective g.mulVec → Q ι S → Q κ (g_S_bound g S)
  flat : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q κ (flat S)
  submodule_map_sum_elim_zero : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q ι (submodule_map_sum_elim_zero S)

namespace submodule_property_class
variable {Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop} (hQ : submodule_property_class Q)
include hQ

theorem empty_index_set_satisfies_Q [IsEmpty κ] (S : A.M.Sub κ) : Q κ S := by
  convert hQ.flat (hQ.perm (Equiv.sumEmpty Unit κ).symm hQ.top)
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_eq_of_isEmpty _ _
theorem bottom_satisfies_Q_finite (ι : Type) [Fintype ι] : Q ι ⊥ := by
  convert hQ.g_S_bound (0 : Matrix ι Empty ℤ) (fun _ _ _ => Subsingleton.elim _ _) (hQ.empty_index_set_satisfies_Q ⊥)
  exact (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3 _).symm
theorem top_Q_preserved_under_equiv (e : ι ≃ κ) (h : Q ι ⊤) : Q κ ⊤ := by
  convert hQ.perm e h
  exact sub_ext_submodule_lattice_operations fun x => iff_of_true (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_top_submodule_lattice_operations_2 x) (mem_reindex_iff_comp.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_top_submodule_lattice_operations_2 _))
theorem W_E_in_cone (ι : Type) [Fintype ι] : Q ι ⊤ := by
  refine hQ.top_Q_preserved_under_equiv (Fintype.equivFin ι).symm ?_
  generalize Fintype.card ι = n
  induction n with
  | zero => exact hQ.empty_index_set_satisfies_Q ⊤
  | succ n ih =>
    refine hQ.top_Q_preserved_under_equiv finSumFinEquiv ?_
    simpa [matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O] using hQ.sum ih (hQ.top_Q_preserved_under_equiv (Equiv.ofUnique Unit (Fin 1)) hQ.top)
theorem Q_preserved_under_matrix_map (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : Q ι S) : Q κ (matroid_structure_entropy_decomposition_determinant_3.g_S_bound t S) := by
  classical
  rw [← map_of_rationalized_matrix_eq_map]
  exact hQ.submodule_map_sum_elim_zero (hQ.g_S_bound _ (mulVec_injective_of_matrix t) h)
theorem Q_preserved_under_inf_preimage (t : Matrix κ ι ℤ) {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Q ι S)
    (h' : Q κ S') :
    Q ι (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ t) S') := by
  classical
  rw [← flat_of_map_pair_eq_inf]
  exact hQ.flat (hQ.g_S_bound _ (mulVec_injective_of_matrix_symm t) (hQ.sum h h'))
theorem Q_from_generated_by_Q_subsets {𝒰 : Set (A.M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Q Unit U) {S : A.M.Sub ι}
    (h : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι S) :
    Q ι S := by
  classical
  induction h with
  | gen hU => exact h𝒰 _ hU
  | bot ι => exact hQ.bottom_satisfies_Q_finite ι
  | inf _ _ a b => simpa [rank_one_eq_one] using hQ.Q_preserved_under_inf_preimage 1 a b
  | sup _ _ a b => rw [← map_of_single_col_eq_sup]; exact hQ.Q_preserved_under_matrix_map _ (hQ.sum a b)
  | map t _ a =>
    obtain ⟨c, t', hc, rfl⟩ := rational_matrix_is_unit_scalar_integer t
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_smul_eq_map hc]; exact hQ.Q_preserved_under_matrix_map t' a
  | comap t _ b =>
    obtain ⟨c, t', hc, rfl⟩ := rational_matrix_is_unit_scalar_integer t
    simpa [matroid_structure_entropy_decomposition_determinant_4.Sub.comap_smul_eq_comap hc] using hQ.Q_preserved_under_inf_preimage t' (hQ.W_E_in_cone _) b
end submodule_property_class

end matroid_structure_entropy_decomposition_determinant_3
end entropy_decomposition_determinant
