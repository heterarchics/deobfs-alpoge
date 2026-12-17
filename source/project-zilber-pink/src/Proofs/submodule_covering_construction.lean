module
public import Proofs.submodule_quotient_map
public import Proofs.lattice_step_truncation_bounds
public import Proofs.step_function_convolution_3

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_step_filtration_foundations
open normed_smul_metric_space
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

section Res
variable (A B : M.Sub Unit) (h : B ≤ A)

theorem sub_unit_membership_equiv_matrix_step_filtration_foundations_4 (S : M.Sub Unit) (x : Unit × Unit → M.W) :
    x ∈ matroid_structure_entropy_decomposition_determinant_4.lift_submodule_algebraic_endomorphism_submodule A B (lift_zmod_equidistribution_approximation A B h Unit S).1 ↔ (fun i => x (i, ())) ∈ (S ⊓ A ⊔ B).1 :=
  ((basis_reindex_existence A B h).choose_spec Unit S x).trans (by rw [pi_unit_id, pi_unit_id])
theorem meet_with_A_idempotent (S : M.Sub Unit) : lift_zmod_equidistribution_approximation A B h Unit (S ⊓ A) = lift_zmod_equidistribution_approximation A B h Unit S :=
  strict_complete_distance.lift_injective_product_matroid_lift (matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => ((sub_unit_membership_equiv_matrix_step_filtration_foundations_4 A B h _ x).trans
    (by rw [inf_assoc, inf_idem])).trans (sub_unit_membership_equiv_matrix_step_filtration_foundations_4 A B h S x).symm)
theorem top_maps_to_top_matrix_step_filtration_foundations : lift_zmod_equidistribution_approximation A B h Unit ⊤ = ⊤ := by rw [reindex_eq_standard]; exact finite_strict_complete_distance.interval_map_preserves_top h Unit
theorem bot_maps_to_bot : lift_zmod_equidistribution_approximation A B h Unit ⊥ = ⊥ := by rw [reindex_eq_standard]; exact finite_strict_complete_distance.interval_map_preserves_bot h Unit
theorem step_commutes_with_step (x : M.F) (a : ℝ) : (step_projection A B h x).step a = lift_zmod_equidistribution_approximation A B h Unit (x.step a) := step_function_props.step_eval_eq _ a
theorem preserves_property_matrix_step_filtration_foundations {x : M.F} {R : ℝ} (hx : x.bounded_support_step R) : (step_projection A B h x).bounded_support_step R :=
  ⟨fun a ha => by rw [step_commutes_with_step, hx.low a ha, top_maps_to_top_matrix_step_filtration_foundations],
    fun a ha => by rw [step_commutes_with_step, hx.high a ha, bot_maps_to_bot]⟩
end Res

section Chain
variable (C : M.filtration_x)

theorem membership_in_covering_characterization (S : M.Sub Unit) (x : Unit × Unit × Fin C.n → M.W) :
    x ∈ matroid_structure_entropy_decomposition_determinant_4.lift_submodule_algebraic_endomorphism_submodule _ _ (C.chain_order_hom Unit S).1 ↔
      ∀ j, (fun i => x (i, (), j)) ∈ (S ⊓ C.c j.castSucc ⊔ C.c j.succ).1 :=
  ((C.exists_order_hom_chain Unit).choose_spec.2.2 S x).trans (by simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id])
def unit_selector_matrix (K : Type) [Field K] {n : ℕ} (j : Fin n) : Matrix (Unit × Fin n) Unit K :=
  fun q _ => if q.2 = j then 1 else 0
theorem basis_element_evaluation {n : ℕ} (j : Fin n) (y : Unit → M.W) (q : Unit × Fin n) :
    multiplicative_action_instance M.W (unit_selector_matrix K j) y q = if q.2 = j then y () else 0 := by
  by_cases hq : q.2 = j <;> simp [mulVec_apply_x, unit_selector_matrix, hq]
theorem existence_of_retraction_family : ∃ ρ : ∀ j : Fin C.n, sub_module_morphism_matrix_step_filtration_foundations (e_is_idempotent (C.c j.castSucc) ⊥ bot_le) C.to_onnf_abbrev, ∀ S H,
    C.chain_order_hom Unit S ≤ H ↔ ∀ j, (ρ j).app Unit (lift_zmod_equidistribution_approximation (C.c j.castSucc) ⊥ bot_le Unit S) ≤ H := by
  have hA : ∀ j : Fin C.n, (C.c j.castSucc).map (unit_selector_matrix K j) ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j => C.c j.castSucc := by
    rintro j _ ⟨y, hy, rfl⟩; refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.2 fun j' => ?_
    by_cases hj : j' = j
    · subst hj; simpa [basis_element_evaluation] using hy
    · simp only [basis_element_evaluation, hj, ↓reduceIte]; exact Submodule.zero_mem _
  have hB : ∀ j : Fin C.n, (⊥ : M.Sub Unit).map (unit_selector_matrix K j) ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j => C.c j.succ := by
    rintro j _ ⟨y, hy, rfl⟩; obtain rfl : y = 0 := (Submodule.mem_bot K).1 hy
    rw [map_zero]; exact Submodule.zero_mem _
  choose ρ hρ using fun j => quotient_map_characterization bot_le C.succ_le_castSucc_chain (unit_selector_matrix K j) (hA j) (hB j)
  refine ⟨ρ, fun S H => ⟨fun h_bound_17 j => le_trans (quotient_submodule_order_iff.1 fun x hx => ?_) h_bound_17, fun hH => ?_⟩⟩
  · obtain ⟨y, hy, hxy⟩ := (hρ j _ x).1 hx
    have hy' := sup_bot_eq (S ⊓ _) ▸ (sub_unit_membership_equiv_matrix_step_filtration_foundations_4 _ _ _ S y).1 hy
    refine (membership_in_covering_characterization C S x).2 fun j' => ?_
    have hd := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.1 hxy j'
    by_cases hj : j' = j
    · subst hj
      have e : (fun i => x (i, (), j')) = (fun i => y (i, ())) + fun i =>
          ((fun k => x ((), k)) - multiplicative_action_instance M.W (unit_selector_matrix K j') fun k => y ((), k)) (i, j') := by
        funext i; simp [basis_element_evaluation]
      exact e ▸ Submodule.add_mem_sup hy' hd
    · exact Submodule.mem_sup_right (by simpa [basis_element_evaluation, hj] using hd)
  · refine quotient_submodule_order_iff.1 fun x hx => ?_
    choose a ha b hb e using fun j => Submodule.mem_sup.1 ((membership_in_covering_characterization C S x).1 hx j)
    have span_power : ∀ j, (fun q : Unit × Unit × Fin C.n => if q.2.2 = j then x q else 0) ∈
        matroid_structure_entropy_decomposition_determinant_4.lift_submodule_algebraic_endomorphism_submodule _ _ H.1 := by
      intro j; refine quotient_submodule_order_iff.2 (hH j) ((hρ j _ _).2 ⟨fun p => a j p.1,
        (sub_unit_membership_equiv_matrix_step_filtration_foundations_4 _ _ _ S _).2 (Submodule.mem_sup_left (ha j)), matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.2 fun j' => ?_⟩)
      by_cases hj : j' = j
      · subst hj
        convert hb j' using 1
        funext i; simp only [basis_element_evaluation, Pi.sub_apply, ↓reduceIte]
        rw [← congrFun (e j') i, Pi.add_apply]; abel
      · simp only [basis_element_evaluation, hj, ↓reduceIte, Pi.sub_apply, sub_zero]; exact Submodule.zero_mem _
    have hsum : x = ∑ j, fun q : Unit × Unit × Fin C.n => if q.2.2 = j then x q else 0 := by
      funext q; simp [Finset.sum_apply]
    exact hsum ▸ Submodule.sum_mem _ fun j _ => span_power j
end Chain

end entropy_decomposition_determinant.matrix_step_filtration_foundations
