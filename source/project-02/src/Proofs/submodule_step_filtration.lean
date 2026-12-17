module

public import Proofs.quotient_map_block_matrix
public import Proofs.monotone_map_step_bounds
public import Proofs.step_function_infimum

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_step_filtration_foundations
open normed_smul_metric_space
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

section Res
variable (A B : M.Sub Unit) (h : B ≤ A)

theorem sub_unit_membership_equiv_matrix_step_filtration_foundations_2 (S : M.Sub Unit) (x : Unit × Unit → M.W) :
    x ∈ matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule A B (residue_map_abbrev A B h Unit S).1 ↔ (fun i => x (i, ())) ∈ (S ⊓ A ⊔ B).1 := by
  have := (exists_map_embedding A B h).choose_spec Unit S x
  rwa [pi_unit_const, pi_unit_const] at this
theorem meet_absorbs (S : M.Sub Unit) : residue_map_abbrev A B h Unit (S ⊓ A) = residue_map_abbrev A B h Unit S := by
  refine le_antisymm ((residue_map_abbrev A B h Unit).mono inf_le_left) (quotient_map_le_iff.1 fun x hx => ?_)
  rwa [sub_unit_membership_equiv_matrix_step_filtration_foundations_2, inf_assoc, inf_idem, ← sub_unit_membership_equiv_matrix_step_filtration_foundations_2 A B h]
theorem top_is_top_matrix_step_filtration_foundations : residue_map_abbrev A B h Unit ⊤ = ⊤ := by
  obtain ⟨S, hS⟩ := residue_field_lift_surjective A B h Unit ⊤
  exact top_unique (hS ▸ (residue_map_abbrev A B h Unit).mono le_top)
theorem bot_is_bot : residue_map_abbrev A B h Unit ⊥ = ⊥ :=
  valued_complete_lattice.val_nonpos_eq_bot (by rw [finite_strict_complete_distance.val_unfold, measure_of_step_eq_measure_inf_diff, bot_inf_eq, bot_inf_eq, sub_self])
theorem step_commutes (x : M.F) (a : ℝ) : (step_projection A B h x).step a = residue_map_abbrev A B h Unit (x.step a) := rfl
theorem preserved_under_step {x : M.F} {R : ℝ} (hx : x.bounded_support_step R) : (step_projection A B h x).bounded_support_step R :=
  ⟨fun a ha => by rw [step_commutes, hx.low a ha, top_is_top_matrix_step_filtration_foundations], fun a ha => by rw [step_commutes, hx.high a ha, bot_is_bot]⟩

end Res

section Chain
variable (C : M.filtration_x)

theorem sub_unit_membership_fin_equiv (S : M.Sub Unit) (x : Unit × Unit × Fin C.n → M.W) :
    x ∈ matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule _ _ (C.filtration_order_embedding Unit S).1 ↔
      ∀ j, (fun i => x (i, (), j)) ∈ (S ⊓ C.c j.castSucc ⊔ C.c j.succ).1 := by
  refine ((C.exists_order_embedding_filtration Unit).choose_spec.2.2 S x).trans ?_
  simp only [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id]

def unit_selector_matrix (K : Type) [Field K] {n : ℕ} (j : Fin n) : Matrix (Unit × Fin n) Unit K :=
  fun q _ => if q.2 = j then 1 else 0
theorem unit_selector_matrix_apply {n : ℕ} (j : Fin n) (y : Unit → M.W) (q : Unit × Fin n) :
    base_tag_true M.W (unit_selector_matrix K j) y q = if q.2 = j then y () else 0 := by
  simp [mulVec_apply_x, unit_selector_matrix, ite_smul]

theorem exists_retraction_characterization : ∃ ρ : ∀ j : Fin C.n, sub_module_morphism_matrix_step_filtration_foundations (max_abs_value (C.c j.castSucc) ⊥ bot_le) C.full_step_window_sub, ∀ S H,
    C.filtration_order_embedding Unit S ≤ H ↔ ∀ j, (ρ j).app Unit (residue_map_abbrev (C.c j.castSucc) ⊥ bot_le Unit S) ≤ H := by
  have hA : ∀ j : Fin C.n, (C.c j.castSucc).map (unit_selector_matrix K j) ≤ matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun j : Fin C.n => C.c j.castSucc := by
    rintro j _ ⟨y, hy, rfl⟩
    refine matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup.2 fun k => ?_
    simp only [unit_selector_matrix_apply]
    split_ifs with hk
    exacts [hk ▸ hy, Submodule.zero_mem _]
  choose ρ hρ using fun j => exists_quotient_map_lift bot_le C.filtration_succ_le_castSucc (unit_selector_matrix K j) (hA j) (by simp)
  refine ⟨ρ, fun S H => ⟨fun h j => le_trans (quotient_map_le_iff.1 fun x hx => ?_) h,
    fun h => quotient_map_le_iff.1 fun x hx => ?_⟩⟩
  · obtain ⟨y, hy, hx⟩ := (hρ j _ x).1 hx
    rw [sub_unit_membership_equiv_matrix_step_filtration_foundations_2, sup_bot_eq] at hy
    refine (sub_unit_membership_fin_equiv C S x).2 fun k => Submodule.mem_sup.2
      ⟨fun _ => base_tag_true M.W (unit_selector_matrix K j) (fun u => y ((), u)) ((), k), ?_, _, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup.1 hx k, ?_⟩
    · simp only [unit_selector_matrix_apply]
      split_ifs with hk
      exacts [hk ▸ hy, Submodule.zero_mem _]
    · funext i
      simp
  · choose a ha b hb e using fun j => Submodule.mem_sup.1 ((sub_unit_membership_fin_equiv C S x).1 hx j)
    have sum : x = ∑ j, fun q => base_tag_true M.W (unit_selector_matrix K j) (a j + b j) q.2 := by
      funext q
      simp [unit_selector_matrix_apply, e]
    rw [sum]
    refine Submodule.sum_mem _ fun j _ => quotient_map_le_iff.2 (h j) ((hρ j _ _).2
      ⟨fun q => a j q.1, (sub_unit_membership_equiv_matrix_step_filtration_foundations_2 _ ⊥ bot_le S _).2 (Submodule.mem_sup_left (ha j)), ?_⟩)
    refine matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup.2 fun k => ?_
    simp only [Pi.sub_apply, unit_selector_matrix_apply]
    split_ifs with hk
    · simpa [hk] using hb j
    · rw [sub_self]
      exact Submodule.zero_mem _
end Chain

end entropy_decomposition_determinant.matrix_step_filtration_foundations
