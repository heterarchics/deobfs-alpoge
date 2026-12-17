import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem local_property_main_result : loc_prop_11 := by
  intro T hb hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM hS k n hn s hs t ht s0 μ μ1 aeval_homogeneous_scaling_span_integrality_transcendence f hf
  obtain ⟨j, rfl⟩ : ∃ j, n = k + j := ⟨n - k, by omega⟩
  have hC := T.extended_scheme_structure_instance.def_X
  have interleaved_element_construction := fun n => (hb L Ω F t₀ hB X b S M hM n).1
  have id := hI L Ω F t₀ hB X b S M hM
  obtain ⟨⟨forcing_extension_product, product_triple_construction, G2⟩, -⟩ := T.m_condition_existence_2 L Ω F t₀ hB X b S M hM
  have g_at_base : ∀ γ, M.gen X γ ≠ 0 := fun γ h => forcing_extension_product.ne γ (by simp [h])
  obtain ⟨valuation_power_algebraic, -, form_preservation_diophantine⟩ := ((T.mul L Ω F t₀ hB X b S M hM).2 _ forcing_extension_product).1 j
  let p : S.dependent_pair_type → F × F → Prop := fun γ w =>
    w.1 * M.gen X γ ^ (k + j) ∈ M.computable_with_exp_bound γ ∧ w.2 * M.gen X γ ^ (k + j) ∈ M.computable_with_exp_bound γ ∧ f = s * w.1 + t * w.2
  have p1 : ∀ γ, p γ (Classical.epsilon (p γ)) := fun γ => Classical.epsilon_spec <| by
    obtain ⟨u, hu, v, frame_derivative_formula, e⟩ := hf γ
    have := pow_ne_zero (k + j) (g_at_base γ)
    refine ⟨(u / M.gen X γ ^ (k + j), v / M.gen X γ ^ (k + j)), by rwa [div_mul_cancel₀ _ this],
      by rwa [div_mul_cancel₀ _ this], mul_right_cancel₀ (pow_ne_zero (k + (k + j)) (g_at_base γ)) ?_⟩
    rw [e, pow_add _ k (k + j)]
    field_simp
  have p2 : ∀ γ, p (S.H_dominates_image γ) = p γ := fun γ => by
    by_cases h : γ ∈ S.count_in_N
    · have : ∀ w, w * M.gen X (S.H_dominates_image γ) ^ (k + j) ∈ M.computable_with_exp_bound (S.H_dominates_image γ) ↔ w * M.gen X γ ^ (k + j) ∈ M.computable_with_exp_bound γ := fun w => by
        rw [(T.loc.cond_reduced_basis_2 L Ω F t₀ hB X b S M hM γ h).1, M.module_map_invariance, neg_pow, ← M.mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation hC, ← M.mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation hC]
        rcases neg_one_pow_eq_or F (k + j) with h | h <;> simp [h]
      simp only [p, this]
    · rw [S.not_mem_ramification_iff_fixed.mp h]
  have sz : ∀ i P P', M.v i (M.gen X ⟨i, P⟩) = M.v i (M.gen X ⟨i, P'⟩) := fun i P P' => by
    simpa using forcing_extension_product.size i P P'
  obtain ⟨φ, hφ⟩ := T.approximation_existence_with_valuation_bound L Ω F t₀ hB X b S M hM _ {i | S.d i = 0} valuation_power_algebraic
    ⟨fun β hβ h1 h2 => ((hS.2 β hβ).mp h1).ne' h2, fun i hi => by
      rw [(form_preservation_diophantine i).2.1, (G2 i).1, (hS.1 i).2 hi, show S.d i = 0 from hi]
      norm_num, fun i hi => by
      rw [(form_preservation_diophantine i).2.1, (G2 i).1]
      have := (hS.1 i).1.lt_of_ne' hi
      nlinarith [show (2 : ℤ) ≤ j by omega]⟩
    (fun γ => μ • (Classical.epsilon (p γ)).2 / s) (fun γ => by
      rw [p2, sub_self, zero_div]
      exact (M.ring hC γ).zero_mem) (fun i P P' => by
      obtain ⟨Q, hQ⟩ := (S.non_ramified_polynomials_infinite hC.infinitely_many_valuations_2 i).nonempty
      obtain ⟨u, hu, v, frame_derivative_formula, e⟩ := aeval_homogeneous_scaling_span_integrality_transcendence ⟨i, Q⟩ hQ
      obtain ⟨a1, a2, a3⟩ := p1 ⟨i, P⟩
      obtain ⟨exponential_size_bound, product_le_exponential, card_le_two_pow_threshold⟩ := p1 ⟨i, P'⟩
      have mv : ∀ P w, w * M.gen X ⟨i, P⟩ ^ (k + j) ∈ M.computable_with_exp_bound ⟨i, P⟩ → M.v i (w * M.gen X ⟨i, Q⟩ ^ (k + j)) ≤ 1 :=
        fun P w h => by
        have := h.2.1
        rw [map_mul, map_pow] at this ⊢
        rwa [sz i Q P]
      rw [((T.one L Ω F t₀ hB X b S M hM _ valuation_power_algebraic).2.1 ⟨i, Q⟩).2.2.1]
      generalize Classical.epsilon (p ⟨i, P⟩) = w at *
      generalize Classical.epsilon (p ⟨i, P'⟩) = w' at *
      have : μ • w.2 / s - μ • w'.2 / s = (u * (w.2 * M.gen X ⟨i, Q⟩ ^ (k + j) - w'.2 * M.gen X ⟨i, Q⟩ ^ (k + j)) -
          v * (w.1 * M.gen X ⟨i, Q⟩ ^ (k + j) - w'.1 * M.gen X ⟨i, Q⟩ ^ (k + j))) * ((M.gen X)⁻¹ ^ (j : ℤ)) ⟨i, Q⟩ := by
        have := g_at_base ⟨i, Q⟩
        simp only [Algebra.smul_def, e, Pi.pow_apply, Pi.inv_apply, zpow_natCast, inv_pow, pow_add]
        field_simp
        linear_combination v * (card_le_two_pow_threshold - a3)
      rw [this, map_mul]
      exact mul_le_of_le_one_left' (hM.v_sub_le_one (hM.val_mul_le_one hu.2.1 (hM.v_sub_le_one (mv _ _ a2) (mv _ _ product_le_exponential)))
        (hM.val_mul_le_one frame_derivative_formula.2.1 (hM.v_sub_le_one (mv _ _ a1) (mv _ _ exponential_size_bound)))))
    (((hC.valuation_finite_support_3 Ω F s s0).union forcing_extension_product.fin).subset fun x hx => by
      by_contra h
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
      refine hx ?_
      have a1 := ((id _).2.2.2.2.2.1 μ μ1 _ (p1 (M.sp x)).2.1).1 x (M.over_sp_valuation x)
      have a2 := x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio a1 (x.place_vanishes_at_power hC (.inr h.2.ge) (k + j)))
        (x.integral_inv_of_unit_residue hC s0 h.1)
      have := g_at_base (M.sp x)
      rw [add_zero, add_zero] at a2
      convert a2 using 1
      simp only [Algebra.smul_def, Pi.inv_apply, inv_pow]
      field_simp)
  simp only [Pi.pow_apply, Pi.inv_apply, zpow_natCast, inv_pow, div_inv_eq_mul] at hφ
  refine ⟨(μ • f - t * (s * φ)) / s, (interleaved_element_construction _ _).mpr fun γ => ?_, s * φ, (interleaved_element_construction _ _).mpr fun γ => ?_, by field_simp; ring⟩
  · obtain ⟨a1, -, a3⟩ := p1 γ
    rw [← M.mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation hC]
    convert (M.ring hC γ).sub_mem ((id γ).2.2.2.2.2.1 μ μ1 _ a1) ((M.ring hC γ).mul_mem ((interleaved_element_construction _ _).mp ht γ) (hφ γ))
      using 1
    generalize Classical.epsilon (p γ) = w at *
    simp only [Algebra.smul_def, a3, pow_add]
    field_simp
    ring
  · rw [← M.mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation hC]
    convert (M.ring hC γ).add_mem ((id γ).2.2.2.2.2.1 μ μ1 _ (p1 γ).2.1)
      ((M.ring hC γ).mul_mem ((interleaved_element_construction _ _).mp hs γ) (hφ γ)) using 1
    simp only [Algebra.smul_def, pow_add]
    field_simp
    ring

end bounded_height_framework.scheme_height_bounds.Loc
