import Proofs.valuation_chart_existence
import Proofs.valuation_order_reduction
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open Module
open scoped NNReal Classical

theorem is_valuation_chart_existence : full_hypotheses_to_invariant_point_implication := by
  intro G K hA hI hH L Ω F _ _ _ _ _ _ t hB X b S M hM j hj hinv
  have hC := G.def_X
  have hV := hM.tocompatible_valuation_axioms
  choose p hp using hinv
  have h_pt_injective : Function.Injective p := fun i i' h => hM.inj (Valuation.ext fun f => by rw [← hp i, ← hp i', h])
  obtain ⟨I, hπ, -, base_result_concludes_main_package, prime_spec_base_iff, hlen, hbij, add_order_eq_n⟩ := hA L Ω F t hB X b S M hM S M hM j hj.1 hj.2
    (.ofBijective p (Finite.injective_iff_bijective.mp h_pt_injective)) hp
  have frame_derivative_formula : ∀ i f, M.v (I.π i) (j.σ f) = M.v i f := by
    rw [hπ]
    exact hp
  obtain ⟨hn, hd⟩ := ((K.skel L S).2.2.2.2.2.2 S I).2 base_result_concludes_main_package
  refine ⟨I.π, .ofBijective _ hbij, fun i => ⟨(hd i).1, frame_derivative_formula i⟩, fun β => ⟨rfl, base_result_concludes_main_package β, ?_⟩⟩
  rintro hβ m m' hm ⟨c, hc0, hc, hg, hle⟩ f
  change 2 * neg_log (b.1 c) = M.edge_length (I.single_element β) at hc
  change valuation_subring_condition_Frame b.1 m' (M.par (I.single_element β) / _) at hg
  change ∀ a ∈ M.computable_with_exp_bound (I.single_element β), _ at hle
  have hβ' := (hn β).mpr hβ
  have hv' : ∀ γ f, M.v (I.single_element γ).1 (j.σ f) = M.v γ.1 f := fun γ => frame_derivative_formula γ.1
  have tr : ∀ x', M.Over x' (I.single_element β) → ∃ x, M.Over x β ∧ ∀ a, x'.to_fin_conversion (j.σ a) = x.to_fin_conversion a := by
    intro x' h
    obtain ⟨x, rfl⟩ := (valuation_subring_data_reduced_basis_valuation.valuation_map_bijective_reduced_basis_valuation j).2 x'
    exact ⟨x, (prime_spec_base_iff x β).mp h, fun a => (hC.frame_place_compat _ _ _ j x a).1⟩
  have hO : ∀ a ∈ M.computable_with_exp_bound β, j.σ a ∈ M.computable_with_exp_bound (I.single_element β) := fun a ha => ⟨fun x' h => by
    obtain ⟨x, hx, e⟩ := tr x' h
    exact (ha.1 x hx).imp (fun h => by rw [h, map_zero]) fun h => e a ▸ h,
    hv' β a ▸ ha.2.1, by rw [← base_result_concludes_main_package, hv']; exact ha.2.2⟩
  have x1 := (K.coord L Ω F t hB X b S M hM (I.single_element β)).2.2.1
  have x0 := (K.coord L Ω F t hB X b S M hM β).2.2.1
  have C0prime_lower_bound := (hv' β _).trans x0
  have n0_cubed_le_n := (add_order_eq_n β _ x0.le).trans (hM.par β).2.1
  have delta_le_v0_times_2T : ∀ x', M.Over x' (I.single_element β) → x'.to_fin_conversion (j.σ (M.par β)) = 0 := fun x' h => by
    obtain ⟨x, hx, e⟩ := tr x' h
    exact (e _).trans ((K.clear L Ω F t hB X b S M hM β).2.1 hβ x hx)
  have hlen' := hlen β
  generalize I.single_element β = γ at *
  have nz : ∀ {a}, M.v γ.1 a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have u1 : M.v γ.1 (j.σ (M.par β) / M.par γ) = 1 := by rw [map_div₀, x1, C0prime_lower_bound, div_one]
  have witt_vector_generator_root_height_bounds_3_2 : γ.2.to_fin_conversion (M.red γ.1 (j.σ (M.par β) / M.par γ)) = 0 := by
    rw [hV.red_div C0prime_lower_bound.le x1, γ.2.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio ((hV.red_ne_zero_iff_val_eq_one C0prime_lower_bound.le).mp C0prime_lower_bound) ((hV.red_ne_zero_iff_val_eq_one x1.le).mp x1),
      n0_cubed_le_n, (hM.par γ).2.1, sub_self]
  have relative_measure_of_cell_submodule := (γ.2.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC ((hV.red_ne_zero_iff_val_eq_one u1.le).mp u1) (.inr witt_vector_generator_root_height_bounds_3_2.ge)).mpr witt_vector_generator_root_height_bounds_3_2
  have l1 := γ.2.val_reduction_step hC (a := M.red γ.1 (j.σ (M.par β) / M.par γ)) (.inr witt_vector_generator_root_height_bounds_3_2.ge)
  generalize γ.2.val (M.red γ.1 (j.σ (M.par β) / M.par γ)) = l at relative_measure_of_cell_submodule l1
  have lb := b.b_algebraMap_ne_zero (inv_ne_zero relative_measure_of_cell_submodule)
  have binomial_gap_polynomial : algebraMap L Ω l⁻¹ ≠ 0 := (map_ne_zero _).mpr (inv_ne_zero relative_measure_of_cell_submodule)
  have one := K.unit L Ω F t hB X b S M hM γ (algebraMap L Ω l⁻¹ • (j.σ (M.par β) / M.par γ)) (fun x hx => by
    rw [Algebra.smul_def, x.valuation_algebra_map_smul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.trivial_on_base binomial_gap_polynomial, x.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio (nz C0prime_lower_bound) (nz x1), delta_le_v0_times_2T x hx,
      (K.clear L Ω F t hB X b S M hM γ).2.1 hβ' x hx, sub_self])
    (by rw [hV.val_smul_valuation_order_reduction, lb, u1, one_mul]) (by
      have := γ.2.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (γ.2.zero_algebraMap hC.trivial_on_base l⁻¹) l1
      rwa [zero_add, mul_sub, ← map_mul, inv_mul_cancel₀ relative_measure_of_cell_submodule, map_one, ← hV.red_algebraMap_smul lb.le u1.le] at this)
  have of_target := (hI L Ω F t hB X b S M hM γ c m' hc0 ((hH L Ω F t hB X b S M hM γ hβ').2.1 c hc0 hc) ⟨hg, hle⟩).1 _
    one.one_relation_implies_mem
  rw [γ.2.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (c := 1) (by simpa using (one.2 γ (.inl rfl)).2),
    map_one, map_one] at of_target
  have g1 := (hg.approximable_implies_cauchy (z' := algebraMap L Ω l⁻¹ • (j.σ (M.par β) / M.par γ) * (M.par γ / algebraMap Ω F c)) (by
    rw [← sub_one_mul, map_mul, hg.unit_determinant, mul_one]
    exact of_target)).val_unit_scaling_preserves_h (e := (algebraMap L Ω l⁻¹)⁻¹) (by rw [map_inv₀, lb, inv_one])
  rw [smul_mul_assoc, inv_smul_smul₀ binomial_gap_polynomial, div_mul_div_cancel₀ (nz x1)] at g1
  obtain ⟨c', rfl⟩ := j.τ.surjective c
  rw [(hH L Ω F t hB X b S M hM β hβ).2.2.1 m (m'.comap j.σ.toRingHom) hm
    ⟨c', fun h => hc0 (by rw [h, map_zero]), by rw [← hj.2, hc, hlen'], fun e => ?_, fun a ha => hle _ (hO a ha)⟩]
  · rfl
  · have := g1 (j.τ e)
    rwa [hj.2, ← j.comm, ← j.comm, ← map_div₀, ← map_sub] at this

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
