module
public import Proofs.valuation_basis_expansion

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler.integral_closure_valuation_3
open Polynomial IntermediateField Module Finset

theorem integral_basis_existence_holds_heights_valuations_kahler : valuation_height_bounds_3.heights_valuations_kahler.integral_basis_existence_heights_valuations_kahler_3 := by
  intro k K _ _ _ _ hK t ht
  have := finite_dimensional_for_transcendental hK ht
  have height_of_finite_family_nonneg := transcendental_implies_nonzero_heights_valuations_kahler ht
  obtain ⟨m, hm⟩ : ∃ m, finrank k⟮t⟯ K = m + 1 := Nat.exists_eq_succ_of_ne_zero finrank_pos.ne'
  have hcard : Fintype.card (Fin (m + 1)) = finrank k⟮t⟯ K := by rw [Fintype.card_fin, hm]
  obtain ⟨omega_singleton, h_is_integral_15, h_extra_bound_6⟩ := perfect_field_integral_basis ht
  have hb₀ : integral_basis_structure_integral_closure_valuation_2 k t (omega_singleton ∘ finCongr hm.symm) :=
    { integral := fun l => h_is_integral_15 _
      y_bound_implies_integral := fun f hf => by
        obtain ⟨c, hc⟩ := h_extra_bound_6 f hf
        refine ⟨c ∘ finCongr hm.symm, ?_⟩
        rw [hc]
        exact (Equiv.sum_comp (finCongr hm.symm) fun l => aeval t (c l) * omega_singleton l).symm }
  obtain ⟨ω₁, obtain_component_5⟩ := existence_of_minimal_integral_family ⟨_, hb₀⟩
  obtain ⟨ω₂, h_basis_prop_2, witness_basis⟩ := basis_exists_with_unit_element hK.2 ht hcard obtain_component_5 0
  obtain ⟨ω, exists_orthogonal_nilpotent_element, h1, pred_trace⟩ := basis_with_unit_and_zero_trace ht h_basis_prop_2 0 witness_basis
  have hli := exists_orthogonal_nilpotent_element.1.integral_basis_independent hcard
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb : ⇑b = ω := coe_basisOfLinearIndependentOfCardEqFinrank hli hcard
  have h_log_height_3 : ∀ l l', ∃ c : Fin (m + 1) → k[X], ω l * ω l' = ∑ a, aeval t (c a) * ω a :=
    fun l l' => exists_orthogonal_nilpotent_element.1.y_bound_implies_integral _ ((exists_orthogonal_nilpotent_element.1.integral l).mul (exists_orthogonal_nilpotent_element.1.integral l'))
  choose table htable using h_log_height_3
  obtain ⟨D, hD⟩ := exists_derivation_with_unit_value ht
  let 𝓑 : witt_polynomial_data k K :=
    { t := t
      transcendental := ht
      m := m
      ω := b
      d := fun l => minimal_integral_power k t (ω l)
      omega_zero_eq_one := by rw [hb]; exact h1
      d_zero := by simp only [h1, integral_bound_of_one]
      d_pos := fun l hl => exists_orthogonal_nilpotent_element.nonunit_basis_valuation_positive hK.2 ht hcard h1 hl
      trace_eq_aeval_minpoly := fun l hl => by rw [hb]; exact pred_trace l hl
      table := table
      mul_eq := fun l l' => by rw [hb]; exact htable l l'
      hermite_degree_bound := fun l l' a ha => by
        refine exists_orthogonal_nilpotent_element.degree_bound_integral_over_adjoin hK.2 ht hcard (table l l')
          (D := minimal_integral_power k t (ω l) + minimal_integral_power k t (ω l')) ?_ a ha
        rw [← htable, pow_add]
        convert (integral_at_minimal_power height_of_finite_family_nonneg (exists_orthogonal_nilpotent_element.1.integral l)).mul
          (integral_at_minimal_power height_of_finite_family_nonneg (exists_orthogonal_nilpotent_element.1.integral l')) using 1
        ring
      dual := (Algebra.traceForm k⟮t⟯ K).dualBasis (traceForm_nondegenerate _ _) b
      dual_basis_trace_identity := fun l l' => by
        have h := LinearMap.BilinForm.apply_dualBasis_right (traceForm_nondegenerate k⟮t⟯ K)
          (Algebra.traceForm_isSymm k⟮t⟯) b l l'
        rwa [Algebra.traceForm_apply] at h
      D := D
      det_t_eq_one := hD }
  refine ⟨𝓑, rfl, fun f hf => ?_, fun f hf => ?_⟩
  · obtain ⟨c, hc⟩ := exists_orthogonal_nilpotent_element.1.y_bound_implies_integral f hf
    exact ⟨c, by rw [hc]; simp [𝓑, hb]⟩
  · obtain ⟨c, hc⟩ := exists_orthogonal_nilpotent_element.integral_element_expansion_in_basis_integral_closure_valuation_2 hK.2 ht hcard hf
    exact ⟨c, by rw [hc]; simp [𝓑, hb]⟩

end valuation_height_bounds_3.heights_valuations_kahler.integral_closure_valuation_3
