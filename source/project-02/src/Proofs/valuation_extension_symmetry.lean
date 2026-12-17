import Proofs.valuation_chart_existence
import Proofs.valuation_order_reduction

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open Module
open scoped NNReal Classical

theorem relation_symmetry_valuation_chart_existence {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S S' : galois_frame_structure L} {M : reduction_problem_data Ω F S}
    {M' : reduction_problem_data Ω F S'} {e : S.dependent_pair_type ≃ S'.dependent_pair_type} (h : M.inverse_approximation_property M' e) : M'.inverse_approximation_property M e.symm := by
  intro β'
  obtain ⟨β, rfl⟩ := e.surjective β'
  rw [e.symm_apply_apply]
  exact ⟨(h β).1.symm, fun f hf => ⟨((h β).2 f ((h β).1 ▸ hf)).1.symm, ((h β).2 f ((h β).1 ▸ hf)).2.symm⟩⟩

theorem valuation_extension_implication_chain : cond_a_implies_b_d_e := by
  intro G K hS norm_sum_eq_m L Ω F _ _ _ _ _ _ t hB X b
  have hC := G.def_X
  have hR := G.combined_axioms.mean L Ω t hB
  have pair_to_index : ∀ (S : galois_frame_structure L) (M : reduction_problem_data Ω F S), good_model b.1 M → ∀ (S' : galois_frame_structure L) (M' : reduction_problem_data Ω F S'), good_model b.1 M' →
      ∀ e, M.inverse_approximation_property M' e → ∀ γ x, M'.Over x (e γ) → M.Over x γ := by
    intro S M hM S' M' hM' e he γ x hx
    by_contra hn
    obtain ⟨δ, hδ⟩ := e.surjective (S'.H_dominates_image (e γ))
    obtain ⟨a, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := hS L Ω F t hB X b S M hM (M.sp x) γ {δ} (fun h => hn (h ▸ M.over_sp_valuation x))
      fun h => hn (h ▸ M.over_iff_conjugation_over.mpr (M.over_sp_valuation x))
    have unit_submodule : a ∈ M'.computable_with_exp_bound (e γ) := by
      refine ⟨fun y hy => ?_, (he γ).1 ▸ a1 _, by rw [← hδ, (he δ).1]; exact a1 _⟩
      obtain ⟨ε, h1, h2⟩ := norm_sum_eq_m L Ω F t hB X b S M hM S' M' hM' e he y
      refine (a2 ε ?_).1 y h1
      rcases M'.over_number_unique hy h2 with h | h
      · exact .inr (.inr (.inr (e.injective h)))
      · exact .inr (.inl (Finset.mem_singleton.mpr (e.injective (h.trans hδ.symm))))
    have v1 := ((K.fill L Ω F t hB X b S M hM).value _ a (a2 _ (.inr (.inr (.inl rfl))))).2 x (M.over_sp_valuation x)
    have v2 := ((K.fill L Ω F t hB X b S' M' hM').value _ a unit_submodule).2 x hx
    rw [((he γ).2 a (a1 _)).2, a_le_t_minus_invR_times_J_with_Q, map_one] at v2
    rw [a3, map_zero, sub_zero, valuation_one_near_one.valuation_one_near_one_implies_val_one _ v2] at v1
    exact lt_irrefl _ v1
  intro S M hM S' M' hM' e he
  have normalized_valuation_ratio_core_diophantine_approximation : ∀ β x, M'.Over x (e β) ↔ M.Over x β := fun β x => ⟨pair_to_index S M hM S' M' hM' e he β x, fun h =>
    pair_to_index S' M' hM' S M hM e.symm (relation_symmetry_valuation_chart_existence he) (e β) x (by rwa [e.symm_apply_apply])⟩
  intro β
  have op : e (S.H_dominates_image β) = S'.H_dominates_image (e β) := by
    obtain ⟨x, hx⟩ := (K.fill L Ω F t hB X b S M hM).is_match_at β
    have h1 := (normalized_valuation_ratio_core_diophantine_approximation β x).mpr hx
    rcases M'.over_number_unique h1 ((normalized_valuation_ratio_core_diophantine_approximation _ x).mpr (M.over_iff_conjugation_over.mpr hx)) with h | h
    · obtain ⟨δ, hδ⟩ := e.surjective (S'.H_dominates_image (e β))
      rcases M.over_number_unique hx ((normalized_valuation_ratio_core_diophantine_approximation δ x).mp (hδ ▸ M'.over_iff_conjugation_over.mpr h1)) with h' | h'
      · rw [h, ← hδ, h']
      · rw [← hδ, h']
    · exact h
  refine ⟨normalized_valuation_ratio_core_diophantine_approximation β, op, ?_⟩
  have x1 := (K.coord L Ω F t hB X b S M hM β).2.2.1
  have C0prime_lower_bound := (K.coord L Ω F t hB X b S' M' hM' (e β)).2.2.1
  rw [(he β).1] at C0prime_lower_bound
  unfold reduction_problem_data.edge_length
  rw [← op, (he (S.H_dominates_image β)).1]
  by_cases hβ : β ∈ S.count_in_N
  swap
  · rw [S.not_mem_ramification_iff_fixed.mp hβ, x1, C0prime_lower_bound]
  have hβ' : e β ∈ S'.count_in_N := S'.mem_onepoint_image_iff.mpr fun h => S.mem_onepoint_image_iff.mp hβ (e.injective (op.trans h))
  have nz : ∀ {a}, M.v β.1 a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have hV := hM.tocompatible_valuation_axioms
  have u1 : M.v β.1 (M'.par (e β) / M.par β) = 1 := by rw [map_div₀, x1, C0prime_lower_bound, div_one]
  have primrec_snd_unpair := (hV.red_ne_zero_iff_val_eq_one u1.le).mp u1
  have witt_vector_generator_root_height_bounds_3_2 : β.2.to_fin_conversion (M.red β.1 (M'.par (e β) / M.par β)) = 0 := by
    rw [hV.red_div C0prime_lower_bound.le x1, β.2.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio ((hV.red_ne_zero_iff_val_eq_one C0prime_lower_bound.le).mp C0prime_lower_bound) ((hV.red_ne_zero_iff_val_eq_one x1.le).mp x1),
      ← ((he β).2 _ C0prime_lower_bound.le).1, (hM'.par _).2.1, (hM.par β).2.1, sub_self]
  have relative_measure_of_cell_submodule := (β.2.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC primrec_snd_unpair (.inr witt_vector_generator_root_height_bounds_3_2.ge)).mpr witt_vector_generator_root_height_bounds_3_2
  have l1 := β.2.val_reduction_step hC (a := M.red β.1 (M'.par (e β) / M.par β)) (.inr witt_vector_generator_root_height_bounds_3_2.ge)
  generalize β.2.val (M.red β.1 (M'.par (e β) / M.par β)) = l at relative_measure_of_cell_submodule l1
  have lb := b.b_algebraMap_ne_zero (inv_ne_zero relative_measure_of_cell_submodule)
  have one := K.unit L Ω F t hB X b S M hM β (algebraMap L Ω l⁻¹ • (M'.par (e β) / M.par β)) (fun x hx => by
    rw [Algebra.smul_def, x.valuation_algebra_map_smul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.trivial_on_base ((map_ne_zero _).mpr (inv_ne_zero relative_measure_of_cell_submodule)),
      x.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio (nz C0prime_lower_bound) (nz x1), (K.clear L Ω F t hB X b S M hM β).2.1 hβ x hx,
      (K.clear L Ω F t hB X b S' M' hM' _).2.1 hβ' x ((normalized_valuation_ratio_core_diophantine_approximation β x).mpr hx), sub_self])
    (by rw [hV.val_smul_valuation_order_reduction, lb, u1, one_mul]) (by
      have := β.2.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (β.2.zero_algebraMap hC.trivial_on_base l⁻¹) l1
      rwa [zero_add, mul_sub, ← map_mul, inv_mul_cancel₀ relative_measure_of_cell_submodule, map_one, ← hV.red_algebraMap_smul lb.le u1.le] at this)
  have w := one.one_relation_implies_val_one
  rw [hV.val_smul_valuation_order_reduction, lb, one_mul, map_div₀, div_eq_one_iff_eq ((map_ne_zero _).mpr (nz x1))] at w
  rw [w]

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
