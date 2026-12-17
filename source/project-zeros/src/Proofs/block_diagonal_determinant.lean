module

public import Proofs.height_sublattice_bounds
public import Proofs.truncated_binomial_matrix
public import Proofs.eisenstein_lattice_prime_factors
import Proofs.submodule_reindex_swap
import Proofs.submodule_reindex_membership
import Proofs.block_diagonal_submodule

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace eisenstein_lattice_construction
open matroid_structure_entropy_decomposition_determinant_3 matroid_structure_entropy_decomposition_determinant_4.Sub Matrix
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  [Fintype J] [DecidableEq J]

omit [Fintype ι] [Fintype κ] [Fintype J] in
theorem rank_of_block_diagonal_eisenstein_lattice_construction (t : J → Matrix κ ι ℤ) :
    matrix_map_int_to_ring ℚ (blockDiagonal t) = blockDiagonal fun j => matrix_map_int_to_ring ℚ (t j) :=
  blockDiagonal_map _ _ Int.cast_zero

private theorem determinant_of_block_diagonal_rat : ∀ (I : Type) [Fintype I] [DecidableEq I] (S : I → A.M.Sub ι),
    (∀ j, A.sub_module_closure_inductive (S j)) → ∀ t : I → Matrix κ ι ℚ,
      d.entropy_adjusted_by_matrix (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x S) (blockDiagonal t) = ∑ j, d.entropy_adjusted_by_matrix (S j) (t j) := by
  intro I _
  refine Fintype.induction_empty_option (P := fun I _ => ∀ [DecidableEq I] (S : I → A.M.Sub ι),
    (∀ j, A.sub_module_closure_inductive (S j)) → ∀ t : I → Matrix κ ι ℚ,
      d.entropy_adjusted_by_matrix (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x S) (blockDiagonal t) = ∑ j, d.entropy_adjusted_by_matrix (S j) (t j)) ?_ ?_ ?_ I
  · intro I I' _ e ih _ S hS t
    let := Fintype.ofEquiv I' e.symm
    classical
    rw [← e.sum_comp, ← ih (fun j => S (e j)) (fun j => hS (e j)) (fun j => t (e j)),
      ← d.index_relabeling_invariance_height_and_prime_bounds ((Equiv.refl ι).prodCongr e) ((Equiv.refl κ).prodCongr e)
        (sub_preserves fun j => hS (e j))]
    congr 1
    · exact submodule_reindex_membership.submodule_extensionality fun x => by
        rw [submodule_reindex_membership.mem_reindex_iff_comp, mem_sub_iSup, mem_sub_iSup]; exact e.forall_congr_right.symm
    · ext ⟨k, j⟩ ⟨i, j'⟩
      by_cases h : j = j' <;> simp [blockDiagonal_apply, h]
  · intro _ S hS t
    simp [d.height_trivial_submodule_zero (sub_preserves hS) (submodule_reindex_membership.sub_eq_of_isEmpty _ _)]
  · intro I _ ih _ S hS t
    classical
    let e (X : Type) : X ⊕ X × I ≃ X × Option I :=
      ⟨Sum.elim (·, none) fun p => (p.1, some p.2),
        fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j),
        by rintro (_ | _) <;> rfl, by rintro ⟨_, _ | _⟩ <;> rfl⟩
    have hS' j : A.sub_module_closure_inductive (S (some j)) := hS _
    rw [Fintype.sum_option, ← ih _ hS' fun j => t (some j), ← d.height_block_diagonal_additive_height_and_prime_bounds (hS none) (sub_preserves hS'),
      ← d.index_relabeling_invariance_height_and_prime_bounds (e ι) (e κ) (good_closed_under_sum_type (hS none) (sub_preserves hS'))]
    congr 1
    · exact submodule_reindex_membership.submodule_extensionality fun x => by rw [submodule_reindex_membership.mem_reindex_iff_comp, mem_sub_sup, mem_sub_iSup, mem_sub_iSup, Option.forall]; rfl
    · ext ⟨k, _ | j⟩ ⟨i, _ | j'⟩ <;> simp [e, blockDiagonal_apply, fromBlocks]

theorem determinant_of_block_diagonal_int {S : J → A.M.Sub ι} (hS : ∀ j, A.sub_module_closure_inductive (S j)) (t : J → Matrix κ ι ℤ) :
    d.lub_value (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x S) (blockDiagonal t) = ∑ j, d.lub_value (S j) (t j) := by
  rw [← d.height_coe_integer_matrix (sub_preserves hS), rank_of_block_diagonal_eisenstein_lattice_construction, determinant_of_block_diagonal_rat d J S hS]
  simp [d.height_coe_integer_matrix (hS _)]
theorem determinant_of_block_diagonal_rat_sub {S : J → A.M.Sub ι} (hS : ∀ j, A.sub_module_closure_inductive (S j)) (t : J → Matrix κ ι ℚ) :
    d.entropy_adjusted_by_matrix (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x S) (blockDiagonal t) = ∑ j, d.entropy_adjusted_by_matrix (S j) (t j) :=
  determinant_of_block_diagonal_rat d J S hS t
variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem determinant_upper_bound_single_block (h₀ : A.sub_module_closure_inductive S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {U : A.M.Sub Unit}
    (hU : A.sub_module_closure_inductive U) {c q : ℚ} (hc : 0 < c) (hq : 0 < q) (hn : matrix_bounded_by_entropy_decomposition_determinant t (q / c : ℚ)) :
    d.entropy_adjusted_by_matrix (add_bounded_sub_properties S₀ U) (fromCols (c • t) (q • 1)) ≤ (1 - finite_strict_complete_distance.is_pow_of_succ U) * Real.log c +
      finite_strict_complete_distance.is_pow_of_succ U * Real.log q + d.entropy_adjusted_by_matrix S₀ t - d.entropy_with_trivial_index S₀ t U + 3 * entropy_bound_m (2 * Fintype.card ι + 1) := by
  have e1 : fromCols (c • t) (q • 1) = c • fromCols t ((q / c) • (1 : Matrix Unit Unit ℚ)) := by
    ext k (i | u) <;> simp [smul_smul, mul_div_cancel₀ q hc.ne']
  have key := (abs_le.1 (d.height_approximation_error h₀ ht hU (div_pos hq hc) hn)).2
  rw [Rat.cast_div, Real.log_div (Rat.cast_ne_zero.2 hq.ne') (Rat.cast_ne_zero.2 hc.ne')] at key
  rw [e1, d.height_scalar_mult_height_and_prime_bounds (good_closed_under_sum_type h₀ hU) _ hc.ne', sub_map_fromCols_eq_sup, ht, top_sup_eq, finite_strict_complete_distance.rank_top_formula, A.mass,
    abs_of_pos (Rat.cast_pos.2 hc), Fintype.card_unit, Nat.cast_one, mul_one, one_mul]
  linear_combination key
theorem determinant_upper_bound_multi_block {Γ : A.M.Sub ι'} (hΓ : A.sub_module_closure_inductive Γ) (h₀ : A.sub_module_closure_inductive S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {U : J → A.M.Sub Unit} (hU : ∀ j, A.sub_module_closure_inductive (U j))
    {r : Matrix J ι' ℚ} {g : J → Matrix ι ι' ℚ} {c : J → ℚ} {q : ℚ} (hc : ∀ j, c j ≠ 0)
    (hg : ∀ j, matrix_bounded_by_entropy_decomposition_determinant (g j) 1) (is_unit_preserved_under_ring_map : ∀ j, (Γ.map (g j) : A.M.Sub ι) ≤ S₀)
    (hr : ∀ j i, r j i = c j * (t * g j) () i)
    (top : ((add_bounded_sub_properties Γ (matrix_step_filtration_foundations.singletons_iInf U)).map (fromCols r (q • 1)) : A.M.Sub J) = ⊤) :
    d.entropy_adjusted_by_matrix (add_bounded_sub_properties Γ (matrix_step_filtration_foundations.singletons_iInf U)) (fromCols r (q • 1)) ≤
      ∑ j, d.entropy_adjusted_by_matrix (add_bounded_sub_properties S₀ (U j)) (fromCols (c j • t) (q • 1)) +
      3 * entropy_bound_m ((Fintype.card ι + 1) * Fintype.card J + (Fintype.card ι' + Fintype.card J)) := by
  let T : Matrix J ((ι ⊕ Unit) × J) ℚ := fun j =>
    blockDiagonal (fun j => fromCols (c j • t) (q • 1)) ((), j)
  let G : Matrix ((ι ⊕ Unit) × J) (ι' ⊕ J) ℚ := fun p a =>
    Sum.elim (fun i => fromCols (g p.2) 0 i a) (fun _ => fromCols 0 1 p.2 a) p.1
  have hw j : A.sub_module_closure_inductive (add_bounded_sub_properties S₀ (U j)) := good_closed_under_sum_type h₀ (hU j)
  have hT : fromCols r (q • 1) = T * G := by
    ext j (i' | j') <;> simp only [Matrix.mul_apply] <;> simp [T, G, Matrix.mul_apply,
      Fintype.sum_prod_type, Fintype.sum_sum_type, blockDiagonal_apply, hr, Finset.mul_sum,
      mul_assoc, ite_mul]
  have hG : matrix_bounded_by_entropy_decomposition_determinant G 1 := by
    rintro ⟨i | u, j⟩ (i' | j') <;> simp [G]
    · exact hg j i i'
    · rw [Matrix.one_apply]; split_ifs <;> simp
  have h₁ : ((add_bounded_sub_properties Γ (matrix_step_filtration_foundations.singletons_iInf U)).map G : A.M.Sub _) ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j => add_bounded_sub_properties S₀ (U j) := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_sub_iSup.2 fun j => mem_sub_sup.2 ⟨?_, ?_⟩
    · convert is_unit_preserved_under_ring_map j ⟨_, (mem_sub_sup.1 hx).1, rfl⟩ using 1
      funext i; rw [mulVec_apply_x, mulVec_apply_x]; simp [G, Fintype.sum_sum_type]
    · convert submodule_reindex_membership.pi_mem_iff_forall.1 (mem_sub_sup.1 hx).2 j using 1
      funext u; rw [mulVec_apply_x]; simp [G, Fintype.sum_sum_type, Matrix.one_apply]
  have le := sub_map_mono T h₁
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← hT, top] at le
  have key := d.height_submatrix_bound (sub_preserves hw) (good_closed_under_sum_type hΓ (fintype_submodule_property hU)) one_pos hG h₁ (by simp [hT])
    (top.trans (top_unique le).symm)
  have boolean_component_weight := determinant_of_block_diagonal_rat_sub d hw fun j => fromCols (c j • t) (q • 1)
  rw [← d.index_relabeling_invariance_height_and_prime_bounds (Equiv.refl _) (Equiv.punitProd J) (sub_preserves hw), submodule_reindex_membership.map_equiv_refl] at boolean_component_weight
  erw [boolean_component_weight] at key
  simpa using key
omit [DecidableEq J] in
theorem unique_index (t : Matrix Unit ι ℚ) {c : J → ℚ} (hc : ∀ j, 0 < c j) :
    ∃ q : ℚ, 0 < q ∧ ∀ j, matrix_bounded_by_entropy_decomposition_determinant t (q / c j : ℚ) := by
  obtain ⟨q, hq, h⟩ := ((Filter.eventually_gt_atTop 0).and (Filter.eventually_all.2 fun j =>
    Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun i =>
      Filter.eventually_ge_atTop (|t k i| * c j))).exists
  exact ⟨q, hq, fun j k i => by exact_mod_cast (le_div_iff₀ (hc j)).2 (h j k i)⟩
end eisenstein_lattice_construction
end entropy_decomposition_determinant
