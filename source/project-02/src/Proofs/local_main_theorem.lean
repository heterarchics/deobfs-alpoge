import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem local_main_theorem_instance : main_implication_11 := by
  intro T L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := T.extended_scheme_structure_instance.def_X
  have hm := T.loc.fill L Ω F t hB X b S M hM
  have R := M.ring hC β
  have x1 : M.par β ∈ M.ring hC β := (hM.par β).1
  have parameter_y_at_least_one : M.par (S.H_dominates_image β) ∈ M.ring hC β := by
    have := (hM.par (S.H_dominates_image β)).1
    rwa [M.module_map_invariance] at this
  have ev : ∀ a ∈ M.computable_with_exp_bound β, ∀ a' ∈ M.computable_with_exp_bound β, M.ev β (a + a') = M.ev β a + M.ev β a' ∧
      M.ev β (a * a') = M.ev β a * M.ev β a' := fun a h a' h' => by
    simp only [valuation_reduction_data_reduced_basis_valuation.ev]
    rw [hM.cast_zmod_add _ _ _ h.2.1 h'.2.1, hM.cast_zmod_mul _ _ _ h.2.1 h'.2.1]
    exact ⟨valuation_subring_data_reduced_basis_valuation.val_add_height_bound_valuation_framework _ hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (hm.value β a h).1 (hm.value β a' h').1,
      valuation_subring_data_reduced_basis_valuation.valuation_val_mul _ hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (hm.value β a h).1 (hm.value β a' h').1⟩
  have e0 : ∀ γ, M.ev γ (M.par γ) = 0 := fun γ =>
    (valuation_subring_data_reduced_basis_valuation.val_eq_zero_iff_nonunit _ hC (hm.value γ _ (hM.par γ).1).1).mpr (.inr (hM.par γ).2.1.ge)
  refine ⟨fun a => ?_, ⟨0, (M.ring hC β).zero_mem, 0, (M.ring hC β).zero_mem, by simp⟩, ?_, ?_, ?_, fun c hc a ha => ?_,
    ev, fun hn a h a' h' => ?_⟩
  · simp only [par_span_condition, M.module_map_invariance, S.involution_is_identity]
    constructor <;> rintro ⟨u, hu, v, frame_derivative_formula, rfl⟩ <;> exact ⟨v, frame_derivative_formula, u, hu, add_comm _ _⟩
  · rintro _ _ ⟨u, hu, v, frame_derivative_formula, rfl⟩ ⟨u', hu', v', hv', rfl⟩
    exact ⟨u + u', (M.ring hC β).add_mem hu hu', v + v', (M.ring hC β).add_mem frame_derivative_formula hv', by ring⟩
  · rintro a ha _ ⟨u, hu, v, frame_derivative_formula, rfl⟩
    exact ⟨a * u, (M.ring hC β).mul_mem ha hu, a * v, (M.ring hC β).mul_mem ha frame_derivative_formula, by ring⟩
  · rintro _ ⟨u, hu, v, frame_derivative_formula, rfl⟩
    have a1 := (M.ring hC β).mul_mem x1 hu
    have a2 := (M.ring hC β).mul_mem parameter_y_at_least_one frame_derivative_formula
    refine ⟨(M.ring hC β).add_mem a1 a2, ?_⟩
    have : M.ev β (M.par (S.H_dominates_image β)) = 0 := (hm.red_residue_map_compat (fun c hc => b.b_algebraMap_ne_zero hc) parameter_y_at_least_one).trans (e0 _)
    rw [(ev _ a1 _ a2).1, (ev _ x1 _ hu).2, (ev _ parameter_y_at_least_one _ frame_derivative_formula).2, e0, this]
    simp
  · rw [Algebra.smul_def]
    exact (M.ring hC β).mul_mem (M.alg_map_mem_valuation_ideal hC hM.tocompatible_valuation_axioms β hc) ha
  · obtain ⟨c, -, c1, c2⟩ := (hM.par β).2.2 hn
    have a1 := (M.ring hC β).mul_mem x1 h
    have a2 := (M.ring hC β).mul_mem parameter_y_at_least_one h'
    have : M.v β.1 (M.par (S.H_dominates_image β)) < 1 := by
      have := congrArg (M.v β.1) c2
      rw [map_mul, (T.loc.coord L Ω F t hB X b S M hM β).2.2.1, one_mul, hM.ext] at this
      rwa [this]
    rw [hM.cast_zmod_add _ _ _ a1.2.1 a2.2.1, hM.cast_zmod_mul _ _ _ x1.2.1 h.2.1, hM.cast_zmod_mul _ _ _ parameter_y_at_least_one.2.1 h'.2.1,
      (hM.extend_valuation_zero _ _ this.le).mpr this, zero_mul, add_zero]

end bounded_height_framework.scheme_height_bounds.Loc
