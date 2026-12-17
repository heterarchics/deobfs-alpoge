module
public import Proofs.block_diagonal_matrix_rank

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matroid_structure_entropy_decomposition_determinant_3
namespace submodule_equiv_and_matrix
variable {A : matroid_structure_entropy_decomposition_determinant_3} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {α s s' : ℝ}

omit [Fintype ι] in
private theorem zero_in_submodule (S : A.M.Sub ι) : (fun _ : ι => (0 : A.M.W)) ∈ S.1 := S.1.zero_mem

private theorem flat_pair_snd (S : A.M.Sub ι) (T : A.M.Sub κ) : flat (add_bounded_sub_properties S T) = T :=
  submodule_extensionality fun x => by
    rw [mem_comap_sum_map_iff, mem_sup_sum_iff]
    simp [zero_in_submodule]

private theorem pair_fst (S : A.M.Sub ι) (T : A.M.Sub κ) : submodule_map_sum_elim_zero (add_bounded_sub_properties S T) = S :=
  submodule_extensionality fun x => by
    rw [sub_sum_inl_mem_iff]
    constructor
    · rintro ⟨z, hz⟩
      exact ((mem_sup_sum_iff _ _ _).1 hz).1
    · intro hx
      exact ⟨0, (mem_sup_sum_iff _ _ _).2 ⟨hx, zero_in_submodule T⟩⟩

private theorem pair_card_add (S : A.M.Sub ι) (T : A.M.Sub κ) : finite_strict_complete_distance.is_pow_of_succ (add_bounded_sub_properties S T) = finite_strict_complete_distance.is_pow_of_succ S + finite_strict_complete_distance.is_pow_of_succ T := by
  have h := card_sum_decompose (add_bounded_sub_properties S T)
  rw [flat_pair_snd, pair_fst] at h
  linarith

theorem pair_contains_add {S : A.M.Sub ι} {T : A.M.Sub κ} (hS : A.sub_additive_bound S α s) (hT : A.sub_additive_bound T α s') :
    A.sub_additive_bound (add_bounded_sub_properties S T) α (s + s') := by
  have h1 : A.sub_additive_bound (flat (add_bounded_sub_properties S T)) α s' := by rw [flat_pair_snd]; exact hT
  have h2 : A.sub_additive_bound (submodule_map_sum_elim_zero (add_bounded_sub_properties S T)) α s := by rw [pair_fst]; exact hS
  exact (sub_additive_bound.box_extend h1 h2).mono (by linarith [ENNReal.toReal_nonneg (a := A.total_log_prime_weighted_measure (left_inclusion_matrix ι κ) (add_bounded_sub_properties S T))])

def rebracket_submodule (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) : A.M.Sub ((ι ⊕ μ) ⊕ (κ ⊕ ν)) :=
  equiv_index (Equiv.sumSumSumComm ι κ μ ν) (add_bounded_sub_properties X (add_bounded_sub_properties Y Z))

theorem triple_elim_membership (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) (x : ι ⊕ μ → A.M.W)
    (z : κ ⊕ ν → A.M.W) : Sum.elim x z ∈ (rebracket_submodule X Y Z).1 ↔
      Sum.elim (fun i => x (.inl i)) (fun k => z (.inl k)) ∈ X.1 ∧ (fun m => x (.inr m)) ∈ Y.1 ∧
        (fun n => z (.inr n)) ∈ Z.1 := by
  have h : (fun j => Sum.elim x z (Equiv.sumSumSumComm ι κ μ ν (.inl j))) =
      Sum.elim (fun i => x (.inl i)) (fun k => z (.inl k)) := by
    funext j; cases j <;> rfl
  rw [rebracket_submodule, mem_reindex_iff_comp, mem_sup_sum_iff, mem_sup_sum_iff, h]
  rfl

theorem flat_triple (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    flat (rebracket_submodule X Y Z) = add_bounded_sub_properties (flat X) Z :=
  submodule_extensionality fun z => by
    rw [mem_comap_sum_map_iff, triple_elim_membership, mem_sup_sum_iff, mem_comap_sum_map_iff]
    simp [zero_in_submodule]

theorem fst_triple (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    submodule_map_sum_elim_zero (rebracket_submodule X Y Z) = add_bounded_sub_properties (submodule_map_sum_elim_zero X) Y :=
  submodule_extensionality fun x => by
    rw [sub_sum_inl_mem_iff, mem_sup_sum_iff, sub_sum_inl_mem_iff]
    constructor
    · rintro ⟨z, hz⟩
      rw [triple_elim_membership] at hz
      exact ⟨⟨fun k => z (.inl k), hz.1⟩, hz.2.1⟩
    · rintro ⟨⟨z, hz⟩, hy⟩
      refine ⟨Sum.elim z 0, ?_⟩
      rw [triple_elim_membership]
      exact ⟨hz, hy, zero_in_submodule Z⟩

private theorem triple_rank_decompose (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    A.total_log_prime_weighted_measure (left_inclusion_matrix (ι ⊕ μ) (κ ⊕ ν)) (rebracket_submodule X Y Z) = A.total_log_prime_weighted_measure (left_inclusion_matrix ι κ) X + A.total_log_prime_weighted_measure (left_inclusion_matrix μ ν) (add_bounded_sub_properties Y Z) := by
  have e1 : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inl (.inl i)) = .inl (.inl i) := fun _ => rfl
  have e2 : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inl (.inr i)) = .inr (.inl i) := fun _ => rfl
  have eval_rename_sum_inr_eq_aeval_map : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inr (.inl i)) = .inl (.inr i) := fun _ => rfl
  have bounded_rational_projection_from_linear_map : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inr (.inr i)) = .inr (.inr i) := fun _ => rfl
  have h : ∀ k i, left_inclusion_matrix (ι ⊕ μ) (κ ⊕ ν) ((Equiv.refl _) k) (Equiv.sumSumSumComm ι κ μ ν i) =
      Matrix.fromBlocks (left_inclusion_matrix ι κ) 0 0 (left_inclusion_matrix μ ν) k i := by
    rintro (k | k) ((i | i) | (i | i)) <;> simp only [Equiv.refl_apply] <;>
      (first | rw [e1] | rw [e2] | rw [eval_rename_sum_inr_eq_aeval_map] | rw [bounded_rational_projection_from_linear_map]) <;> simp [left_inclusion_matrix, Matrix.fromBlocks] <;> split_ifs <;> simp_all
  rw [rebracket_submodule, rank_invariant_under_index_equiv_submodule_equiv_and_matrix _ _ h, rank_additive_for_block_matrix]

theorem triple_rank_ge_fst (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    A.total_log_prime_weighted_measure (left_inclusion_matrix ι κ) X ≤ A.total_log_prime_weighted_measure (left_inclusion_matrix _ _) (rebracket_submodule X Y Z) := by
  rw [triple_rank_decompose]
  exact le_self_add

theorem triple_contains_shifted {X : A.M.Sub (ι ⊕ κ)} {Y : A.M.Sub μ} {Z : A.M.Sub ν} (hX : A.sub_module_closure_inductive X) (hY : A.sub_module_closure_inductive Y)
    (one_point_weighted_sum_probabilistic_independence_bounds : A.sub_module_closure_inductive Z) (hopen : A.sub_additive_bound (add_bounded_sub_properties (flat X) Z) α s') (approximation_property_2 : A.sub_additive_bound (add_bounded_sub_properties (submodule_map_sum_elim_zero X) Y) α s) :
    A.sub_additive_bound (add_bounded_sub_properties X (add_bounded_sub_properties Y Z)) α (s + s' + A.delta_i (left_inclusion_matrix ι κ) X) := by
  have h1 : A.sub_additive_bound (flat (rebracket_submodule X Y Z)) α s' := by rw [flat_triple]; exact hopen
  have h2 : A.sub_additive_bound (submodule_map_sum_elim_zero (rebracket_submodule X Y Z)) α s := by rw [fst_triple]; exact approximation_property_2
  have hfin : A.total_log_prime_weighted_measure (left_inclusion_matrix (ι ⊕ μ) (κ ⊕ ν)) (rebracket_submodule X Y Z) ≠ ∞ := by
    rw [triple_rank_decompose]
    exact ENNReal.add_ne_top.2 ⟨matrix_weight_finite_submodule_elimination_and_entropy_3 _ hX, matrix_weight_finite_submodule_elimination_and_entropy_3 _ (good_closed_under_sum_type hY one_point_weighted_sum_probabilistic_independence_bounds)⟩
  have hle := ENNReal.toReal_mono hfin (triple_rank_ge_fst X Y Z)
  rw [← eq_toReal (matrix_weight_finite_submodule_elimination_and_entropy_3 _ hX)] at hle
  have h3 : A.sub_additive_bound (rebracket_submodule X Y Z) α (s + s' + A.delta_i (left_inclusion_matrix ι κ) X) :=
    (sub_additive_bound.box_extend h1 h2).mono (by linarith)
  exact (matroid_isomorphism.symm ⟨Equiv.sumSumSumComm ι κ μ ν, rfl⟩ : matroid_isomorphism (rebracket_submodule X Y Z) (add_bounded_sub_properties X (add_bounded_sub_properties Y Z))).rank_bound_transfer_across_equivalence h3

theorem iterate_contains_base {X : A.M.Sub (ι ⊕ κ)} (hX : A.sub_module_closure_inductive X) (hmid : A.sub_additive_bound (add_bounded_sub_properties (flat X) (submodule_map_sum_elim_zero X)) α s)
    (q : ℕ) :
    A.sub_additive_bound (add_bounded_sub_properties (submodule_map_sum_elim_zero X) (nsmul_2 q X)) α (α * finite_strict_complete_distance.is_pow_of_succ (submodule_map_sum_elim_zero X) + q * (s + A.delta_i (left_inclusion_matrix ι κ) X)) := by
  induction q with
  | zero =>
    exact ((sub_mul_empty_right (submodule_map_sum_elim_zero X) (nsmul_2 0 X)).symm.rank_bound_transfer_across_equivalence (sub_additive_bound.sub_additive_bound_linear _ α)).mono (by simp)
  | succ q ih =>
    have frame_condition : A.sub_module_closure_inductive (submodule_map_sum_elim_zero X) := good_closed_under_matrix_map _ hX
    have h1 := triple_contains_shifted hX (block_lift_preserves_property q hX) frame_condition hmid ih
    have hiso : matroid_isomorphism (add_bounded_sub_properties X (add_bounded_sub_properties (nsmul_2 q X) (submodule_map_sum_elim_zero X))) (add_bounded_sub_properties (submodule_map_sum_elim_zero X) (nsmul_2 (q + 1) X)) :=
      ((sub_mul_add_assoc X (nsmul_2 q X) (submodule_map_sum_elim_zero X)).symm.trans (submodule_prod_comm_equiv _ _)).trans
        ((matroid_isomorphism.norm_self_le _).add_bounded_sub_properties (sub_mul_pow_succ q X))
    exact (hiso.rank_bound_transfer_across_equivalence h1).mono (le_of_eq (by push_cast; ring))

theorem iterate_contains_succ {X : A.M.Sub (ι ⊕ κ)} (hX : A.sub_module_closure_inductive X) (hmid : A.sub_additive_bound (add_bounded_sub_properties (flat X) (submodule_map_sum_elim_zero X)) α s)
    (q : ℕ) : A.sub_additive_bound (nsmul_2 (q + 1) X) α (α * finite_strict_complete_distance.is_pow_of_succ X + q * s + (q + 1) * A.delta_i (left_inclusion_matrix ι κ) X) := by
  have h0 : A.sub_additive_bound (add_bounded_sub_properties (flat X) (nsmul_2 0 X)) α (α * finite_strict_complete_distance.is_pow_of_succ (flat X)) :=
    (sub_mul_empty_right (flat X) (nsmul_2 0 X)).symm.rank_bound_transfer_across_equivalence (sub_additive_bound.sub_additive_bound_linear _ α)
  have h1 := triple_contains_shifted hX (block_lift_preserves_property q hX) (block_lift_preserves_property 0 hX) h0 (iterate_contains_base hX hmid q)
  have hiso : matroid_isomorphism (add_bounded_sub_properties X (add_bounded_sub_properties (nsmul_2 q X) (nsmul_2 0 X))) (nsmul_2 (q + 1) X) :=
    ((matroid_isomorphism.norm_self_le X).add_bounded_sub_properties (sub_mul_empty_right _ _)).trans (sub_mul_pow_succ q X)
  have h_k_g_snd := card_sum_decompose X
  exact (hiso.rank_bound_transfer_across_equivalence h1).mono (le_of_eq (by linear_combination (-α) * h_k_g_snd))

theorem entropy_subtraction_pair {θ : Type} [Fintype θ] {I : A.M.Sub ι} {K : A.M.Sub κ} {U : μ → A.M.Sub Unit}
    {S : A.M.Sub ν} {T : A.M.Sub θ} (hU : ∀ j, U j ∈ A.step_family) (hc : matroid_isomorphism (add_bounded_sub_properties (add_bounded_sub_properties I K) (matrix_step_filtration_foundations.singletons_iInf U)) (add_bounded_sub_properties S T))
    (hl : finite_strict_complete_distance.is_pow_of_succ K + finite_strict_complete_distance.is_pow_of_succ I = finite_strict_complete_distance.is_pow_of_succ S) (n : ℕ) (h : A.sub_additive_bound (nsmul_2 n S) α s) :
    A.sub_additive_bound (add_bounded_sub_properties (nsmul_2 n K) (nsmul_2 n I)) α (s - n * ∑ j, Real.binEntropy (finite_strict_complete_distance.is_pow_of_succ (U j))) := by
  have hT : finite_strict_complete_distance.is_pow_of_succ T = ∑ j, finite_strict_complete_distance.is_pow_of_succ (U j) := by
    have h' := hc.card_eq_of_equiv_x
    simp only [pair_card_add, card_pi_unit_eq_sum] at h'
    linarith
  have h2 : A.sub_additive_bound (add_bounded_sub_properties (nsmul_2 n S) (nsmul_2 n T)) α (s + α * (n * finite_strict_complete_distance.is_pow_of_succ T)) := by
    have h' := pair_contains_add h (sub_additive_bound.sub_additive_bound_linear (nsmul_2 n T) α)
    rwa [card_pow_eq_mul] at h'
  have i_two_ge_one : matroid_isomorphism (add_bounded_sub_properties (nsmul_2 n S) (nsmul_2 n T)) (nsmul_2 n (add_bounded_sub_properties S T)) := (sub_mul_pow_distrib n S T).symm
  have alpha_plus_three_le_two_pow_i_two : matroid_isomorphism (nsmul_2 n (add_bounded_sub_properties S T)) (nsmul_2 n (add_bounded_sub_properties (add_bounded_sub_properties I K) (matrix_step_filtration_foundations.singletons_iInf U))) := hc.symm.nsmul_2 n
  have index_type_d_lower_bound_one : matroid_isomorphism (nsmul_2 n (add_bounded_sub_properties (add_bounded_sub_properties I K) (matrix_step_filtration_foundations.singletons_iInf U))) (add_bounded_sub_properties (nsmul_2 n (add_bounded_sub_properties I K)) (nsmul_2 n (matrix_step_filtration_foundations.singletons_iInf U))) :=
    sub_mul_pow_distrib n _ _
  have k_times_index_type_d_bounded_by : matroid_isomorphism (nsmul_2 n (add_bounded_sub_properties I K)) (add_bounded_sub_properties (nsmul_2 n K) (nsmul_2 n I)) :=
    (sub_mul_pow_distrib n I K).trans (submodule_prod_comm_equiv _ _)
  have choice_cubic_bound : matroid_isomorphism (add_bounded_sub_properties (nsmul_2 n (add_bounded_sub_properties I K)) (nsmul_2 n (matrix_step_filtration_foundations.singletons_iInf U)))
      (add_bounded_sub_properties (add_bounded_sub_properties (nsmul_2 n K) (nsmul_2 n I)) (nsmul_2 n (matrix_step_filtration_foundations.singletons_iInf U))) := k_times_index_type_d_bounded_by.add_bounded_sub_properties (matroid_isomorphism.norm_self_le _)
  have h3 := (i_two_ge_one.trans (alpha_plus_three_le_two_pow_i_two.trans (index_type_d_lower_bound_one.trans choice_cubic_bound))).rank_bound_transfer_across_equivalence h2
  rw [pow_pi_expand] at h3
  have h4 := sub_additive_bound.entropy_dual_neg (U := fun p : μ × Fin n => U p.1) (fun p => hU p.1) h3
  refine h4.mono (le_of_eq ?_)
  simp only [weighted_entropy_sum_submodule_elimination_and_entropy, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hT]
  ring

end submodule_equiv_and_matrix
end matroid_structure_entropy_decomposition_determinant_3
end entropy_decomposition_determinant
