import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem local_instance_implies_double_covering : local_implication_double_c := by
  intro T hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β
  have hC := T.extended_scheme_structure_instance.def_X
  have full_step_window_sub := T.extended_scheme_structure_instance.form.gen_val_props L Ω F t₀ hB X b S M hM β 1
  have injective_power_product_identity := T.loc.valuation_implication L Ω F t₀ hB X b
  have minimal_bound_implies_main : ∀ i a, M.minimal_bound_implies_main X 1 i (X.D a) ≤ M.v i a := fun i a => by
    rw [reduction_problem_data.minimal_bound_implies_main, zpow_one]
    exact (injective_power_product_identity.1 _ _ (injective_power_product_identity.2 S M.tovaluation_reduction_data_reduced_basis_valuation hM.tocompatible_valuation_axioms i).1).2 a
  simp only [zpow_one] at full_step_window_sub
  have h1 : ∀ a ∈ M.ring hC β, M.gen X β * X.D a ∈ M.ring hC β := fun a h => by
    refine ⟨fun x hx => ?_, by rw [mul_comm, (full_step_window_sub _).1]; exact (minimal_bound_implies_main _ a).trans h.2.1,
      by rw [mul_comm, (full_step_window_sub _).2.1]; exact (minimal_bound_implies_main _ a).trans h.2.2⟩
    obtain ⟨-, -, -, -, c1, c2, -, -, matrix_divisibility_implies_subspace_preservation, -⟩ := T.extended_scheme_structure_instance.has_valuation_axioms_2 Ω F X x _ (x.valuation_uniformizer_val hC.h_val_surjective)
    have := (matrix_divisibility_implies_subspace_preservation 1 0 (X.D a)).mpr ((c1 _ _).mpr fun l hl => by
      rw [zpow_one, c2]
      rcases (show l + 1 = 0 ∨ l + 1 < 0 by omega) with h' | h'
      · simp [h']
      · rw [(c1 0 a).mp (h.1 x hx) _ h', mul_zero])
    simpa using x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (.inr ((T.loc.eval_term L Ω F t₀ hB X b S M hM β).1 x hx).ge) this
  refine fun a h => ⟨h1 a h, fun hn => ?_⟩
  obtain ⟨e, -, u, hu, v, frame_derivative_formula, rfl⟩ := (T.loc.split L Ω F t₀ hB X b S M hM β).2 a h
  have g1 : ∀ γ ∈ S.count_in_N, M.gen X γ * X.D (M.par γ) = M.par γ := fun γ h => by
    have := (T.m_condition_existence_2 L Ω F t₀ hB X b S M hM).1.1.ne γ
    rw [Pi.inv_apply, reduction_problem_data.gen, if_pos h] at this
    rw [reduction_problem_data.gen, if_pos h, div_mul_cancel₀ _ fun h' => this (by simp [h'])]
  have g2 := g1 _ (S.action_membership_equiv.mpr hn)
  rw [(T.loc.cond_reduced_basis_2 L Ω F t₀ hB X b S M hM β hn).1] at g2
  refine ⟨_, add_mem (h1 u hu) hu, _, sub_mem (h1 v frame_derivative_formula) frame_derivative_formula, ?_⟩
  simp only [map_add, X.D.map_algebraMap, X.D.leibniz, smul_eq_mul]
  linear_combination u * g1 β hn - v * g2

end bounded_height_framework.scheme_height_bounds.Loc
