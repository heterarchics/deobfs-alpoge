module

public import Proofs.block_diagonal_matrix

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace adelic_structure
namespace submodule_equiv_and_matrix
variable {A : adelic_structure} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {α s s' : ℝ}

theorem tensor_product_of_weight_elements {S : A.M.Sub ι} {T : A.M.Sub κ} (hS : A.alpha_s_approximation_property S α s) (hT : A.alpha_s_approximation_property T α s') :
    A.alpha_s_approximation_property (sub_equiv_congr S T) α (s + s') := by
  have h1 : flat (sub_equiv_congr S T) = T := sub_ext_of_mem_iff fun x => by
    rw [sub_mem_sum_inr, mem_sup_sum_iff]
    exact and_iff_right S.1.zero_mem
  have h2 : invariant_2 (sub_equiv_congr S T) = S := sub_ext_of_mem_iff fun x => by
    simp only [mem_of_sum_iff, mem_sup_sum_iff]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨0, h, T.1.zero_mem⟩⟩
  exact (alpha_s_approximation_property.Box_extend (h1.symm ▸ hT) (h2.symm ▸ hS)).mono (le_add_of_nonneg_right ENNReal.toReal_nonneg)

def rebracket_submodule (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) : A.M.Sub ((ι ⊕ μ) ⊕ (κ ⊕ ν)) :=
  bounded_equiv (Equiv.sumSumSumComm ι κ μ ν) (sub_equiv_congr X (sub_equiv_congr Y Z))

theorem rebracket_membership_characterization (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) (x : ι ⊕ μ → A.M.W)
    (z : κ ⊕ ν → A.M.W) : Sum.elim x z ∈ (rebracket_submodule X Y Z).1 ↔
      Sum.elim (fun i => x (.inl i)) (fun k => z (.inl k)) ∈ X.1 ∧ (fun m => x (.inr m)) ∈ Y.1 ∧
        (fun n => z (.inr n)) ∈ Z.1 := by
  rw [rebracket_submodule, mem_equiv_iff, mem_sup_sum_iff, mem_sup_sum_iff]
  refine and_congr (iff_of_eq ?_) Iff.rfl
  congr 1
  ext (i | k) <;> rfl

theorem flat_commutes_with_rebracketing (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    flat (rebracket_submodule X Y Z) = sub_equiv_congr (flat X) Z :=
  sub_ext_of_mem_iff fun x => by
    rw [sub_mem_sum_inr, rebracket_membership_characterization, mem_sup_sum_iff, sub_mem_sum_inr]
    exact and_congr Iff.rfl (and_iff_right Y.1.zero_mem)

theorem projection_commutes_with_rebracketing (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    invariant_2 (rebracket_submodule X Y Z) = sub_equiv_congr (invariant_2 X) Y :=
  sub_ext_of_mem_iff fun x => by
    simp only [mem_of_sum_iff, rebracket_membership_characterization, mem_sup_sum_iff]
    exact ⟨fun ⟨z, h, h', _⟩ => ⟨⟨_, h⟩, h'⟩, fun ⟨⟨z, h⟩, h'⟩ => ⟨Sum.elim z 0, h, h', Z.1.zero_mem⟩⟩

theorem sub_additivity_bound (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    A.total_log_prime_weighted_measure (left_inclusion_matrix ι κ) X ≤ A.total_log_prime_weighted_measure (left_inclusion_matrix _ _) (rebracket_submodule X Y Z) := by
  rw [rebracket_submodule, rank_invariance_under_reindexing _ (.refl _) (t := Matrix.fromBlocks (left_inclusion_matrix ι κ) 0 0 (left_inclusion_matrix μ ν)), block_matrix_rank_additivity]
  · exact le_self_add
  · rintro (k | k) ((i | i) | (i | i))
    case h.inl.inl.inl => by_cases hi : i = k <;> simp [left_inclusion_matrix, Equiv.sumSumSumComm, hi]
    case h.inr.inr.inl => by_cases hi : i = k <;> simp [left_inclusion_matrix, Equiv.sumSumSumComm, hi]
    all_goals simp [left_inclusion_matrix]

theorem nested_sub_cover_bound {X : A.M.Sub (ι ⊕ κ)} {Y : A.M.Sub μ} {Z : A.M.Sub ν} (hX : A.sub_module_closure_inductive X) (hY : A.sub_module_closure_inductive Y)
    (morphism_evaluation_at_points : A.sub_module_closure_inductive Z) (hopen : A.alpha_s_approximation_property (sub_equiv_congr (flat X) Z) α s') (approximation_property_2 : A.alpha_s_approximation_property (sub_equiv_congr (invariant_2 X) Y) α s) :
    A.alpha_s_approximation_property (sub_equiv_congr X (sub_equiv_congr Y Z)) α (s + s' + A.galois_action_hom (left_inclusion_matrix ι κ) X) := by
  rw [← flat_commutes_with_rebracketing X Y Z] at hopen
  rw [← projection_commutes_with_rebracketing X Y Z] at approximation_property_2
  have hw : A.sub_module_closure_inductive (rebracket_submodule X Y Z) := vanishing_map_forward _ (vanishing_product hX (vanishing_product hY morphism_evaluation_at_points))
  refine (structure_sigma_decomposition_and_lattice.symm ⟨_, rfl⟩).bounded_transfer_along_equiv ((hopen.Box_extend approximation_property_2).mono ?_)
  rw [volume_to_real_of_finite (matrix_weight_finite_submodule_elimination_and_entropy_2 _ hX)]
  gcongr
  · exact matrix_weight_finite_submodule_elimination_and_entropy_2 _ hw
  · exact sub_additivity_bound X Y Z

theorem iterated_cover_step {X : A.M.Sub (ι ⊕ κ)} (hX : A.sub_module_closure_inductive X) (hmid : A.alpha_s_approximation_property (sub_equiv_congr (flat X) (invariant_2 X)) α s)
    (q : ℕ) :
    A.alpha_s_approximation_property (sub_equiv_congr (invariant_2 X) (power_two_le_n q X)) α (α * finite_strict_complete_distance.log_cubed_bound (invariant_2 X) + q * (s + A.galois_action_hom (left_inclusion_matrix ι κ) X)) := by
  induction q with
  | zero => simpa using (sub_equiv_empty_right _ (power_two_le_n 0 X)).symm.bounded_transfer_along_equiv (alpha_s_approximation_property.constant_coefficient (invariant_2 X) α)
  | succ q ih =>
    have h := nested_sub_cover_bound hX (smul_preserves_vanishing_submodule_equiv_and_matrix q hX) (vanishing_map_forward _ hX) hmid ih
    have e : structure_sigma_decomposition_and_lattice (sub_equiv_congr X (sub_equiv_congr (power_two_le_n q X) (invariant_2 X))) (sub_equiv_congr (invariant_2 X) (power_two_le_n (q + 1) X)) :=
      (sub_equiv_assoc _ _ _).symm.trans (((sub_equiv_nsmul_succ q X).sub_equiv_congr (.Le_refl _)).trans (sub_equiv_comm _ _))
    refine (e.bounded_transfer_along_equiv h).mono (le_of_eq ?_)
    push_cast
    ring

theorem iterated_cover_succ_step {X : A.M.Sub (ι ⊕ κ)} (hX : A.sub_module_closure_inductive X) (hmid : A.alpha_s_approximation_property (sub_equiv_congr (flat X) (invariant_2 X)) α s)
    (q : ℕ) : A.alpha_s_approximation_property (power_two_le_n (q + 1) X) α (α * finite_strict_complete_distance.log_cubed_bound X + q * s + (q + 1) * A.galois_action_hom (left_inclusion_matrix ι κ) X) := by
  have h := nested_sub_cover_bound hX (smul_preserves_vanishing_submodule_equiv_and_matrix q hX) (bot_vanishing (ι := Empty))
    ((sub_equiv_empty_right _ _).symm.bounded_transfer_along_equiv (alpha_s_approximation_property.constant_coefficient (flat X) α)) (iterated_cover_step hX hmid q)
  have e : structure_sigma_decomposition_and_lattice (sub_equiv_congr X (sub_equiv_congr (power_two_le_n q X) (⊥ : A.M.Sub Empty))) (power_two_le_n (q + 1) X) :=
    ((structure_sigma_decomposition_and_lattice.Le_refl X).sub_equiv_congr (sub_equiv_empty_right _ _)).trans (sub_equiv_nsmul_succ q X)
  refine (e.bounded_transfer_along_equiv h).mono (le_of_eq ?_)
  rw [← rank_summand_decomposition X]
  ring

theorem partition_entropy_bound {θ : Type} [Fintype θ] {I : A.M.Sub ι} {K : A.M.Sub κ} {U : μ → A.M.Sub Unit}
    {S : A.M.Sub ν} {T : A.M.Sub θ} (hU : ∀ j, U j ∈ A.step_family) (hc : structure_sigma_decomposition_and_lattice (sub_equiv_congr (sub_equiv_congr I K) (matrix_step_filtration_foundations.singletons_iInf U)) (sub_equiv_congr S T))
    (hl : finite_strict_complete_distance.log_cubed_bound K + finite_strict_complete_distance.log_cubed_bound I = finite_strict_complete_distance.log_cubed_bound S) (n : ℕ) (h : A.alpha_s_approximation_property (power_two_le_n n S) α s) :
    A.alpha_s_approximation_property (sub_equiv_congr (power_two_le_n n K) (power_two_le_n n I)) α (s - n * ∑ j, Real.binEntropy (finite_strict_complete_distance.log_cubed_bound (U j))) := by
  have hT : finite_strict_complete_distance.log_cubed_bound T = ∑ j, finite_strict_complete_distance.log_cubed_bound (U j) := by
    have := hc.sub_equiv_card
    simp only [finite_strict_complete_distance.entropy_of_sum_add, rank_iSup_family] at this
    linarith
  have e : structure_sigma_decomposition_and_lattice (sub_equiv_congr (power_two_le_n n S) (power_two_le_n n T))
      (sub_equiv_congr (sub_equiv_congr (power_two_le_n n K) (power_two_le_n n I)) (matrix_step_filtration_foundations.singletons_iInf fun p : μ × Fin n => U p.1)) := by
    rw [← nsmul_pi_eq_pi_fin]
    exact (sub_equiv_nsmul_distrib n S T).symm.trans <| (hc.symm.power_two_le_n n).trans <|
      (sub_equiv_nsmul_distrib n (sub_equiv_congr I K) (matrix_step_filtration_foundations.singletons_iInf U)).trans <|
        ((sub_equiv_nsmul_distrib n I K).trans (sub_equiv_comm _ _)).sub_equiv_congr (.Le_refl _)
  have h' := alpha_s_approximation_property.exists_independent_single_family (U := fun p : μ × Fin n => U p.1) (fun p => hU p.1)
    (e.bounded_transfer_along_equiv (tensor_product_of_weight_elements h (alpha_s_approximation_property.constant_coefficient (power_two_le_n n T) α)))
  refine h'.mono (le_of_eq ?_)
  simp only [weighted_entropy_sum_submodule_elimination_and_entropy, rank_smul_submodule, hT, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

end submodule_equiv_and_matrix
end adelic_structure
end entropy_decomposition_determinant
