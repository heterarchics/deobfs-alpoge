import Proofs.transcendental_degree_conjectures
import Proofs.frame_derivative_invariance

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable

open Module IntermediateField

namespace equivariant_submodule_frame_properties

theorem alg_closed_surjectivity_equivariant_submodule_frame_properties {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsAlgClosed Ω]
    {t : F} (h : IsAlgebraic Ω t) : ∃ c, algebraMap Ω F c = t := by
  have : Algebra.IsAlgebraic Ω Ω⟮t⟯ := isAlgebraic_adjoin_simple h.isIntegral
  have ht : t ∈ (⊥ : IntermediateField Ω F) :=
    eq_bot_of_isAlgClosed_of_isAlgebraic Ω⟮t⟯ ▸ mem_adjoin_simple_self Ω t
  exact mem_bot.1 ht

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]

theorem valuation_ratio_bound_equivariant_submodule_frame_properties (cl : conjecture_bundle_reduced_basis_valuation) (X : Frame Ω F) {q₁ q₂ : F} (h₁ : q₁ ∈ bounded_element_submodule Ω X.K)
    (h₂ : q₂ ∈ bounded_element_submodule Ω X.K) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    (property_closed_under_division Ω (q₂ / q₁)).derivation_negativity_degree ≤ 2 * (genus_2 Ω F : ℤ) - 2 := by
  classical
  rw [cl.valuation_ring_membership] at h₁ h₂
  have total_coeff_degree : (X.K + property_closed_under_division Ω q₁).degree_2 = 2 * (genus_2 Ω F : ℤ) - 2 := by
    rw [divisor_data.add_is_additive, cl.rank_formula_3 Ω F X, cl.valuation_sep Ω F q₁ hq₁, add_zero]
  have ht : q₂ / q₁ ≠ 0 := div_ne_zero hq₂ hq₁
  have existence_special_eigenvector : ∀ P : valuation_subring_data_reduced_basis_valuation Ω F, max 0 (-(property_closed_under_division Ω (q₂ / q₁) P)) ≤ (X.K + property_closed_under_division Ω q₁) P := fun P => by
    have a₁ := (P.iff_le_valuation hq₁).1 (h₁ P)
    have a₂ := (P.iff_le_valuation hq₂).1 (h₂ P)
    rw [Finsupp.add_apply, valuation_agrees_with cl.valuation_finite_support_3 hq₁, valuation_agrees_with cl.valuation_finite_support_3 ht,
      P.valuation_div_subtracts cl.valuation_log_index_multiplicative_height_valuation_decompositio hq₂ hq₁]
    omega
  rw [← total_coeff_degree]
  unfold divisor_data.derivation_negativity_degree divisor_data.degree_2
  rw [Finsupp.sum_of_support_subset _ Finset.subset_union_left _ fun _ _ => by simp,
    Finsupp.sum_of_support_subset _ Finset.subset_union_right _ fun _ _ => rfl]
  exact Finset.sum_le_sum fun P _ => existence_special_eigenvector P

end equivariant_submodule_frame_properties

theorem main_result_transcendental_degree_main_implications : main_theorem_hypotheses_implies_weight_bound := by
  intro extended_scheme_structure_instance _ form g hg Ω F _ _ _ _ hG
  have := hG.def_X
  have := hG.def_X.h_alg_closed
  have cl := extended_scheme_structure_instance.def_X
  obtain ⟨-, h_deformation, -⟩ := form g hg Ω F hG
  obtain ⟨x, hxU, hxc⟩ : ∃ x ∈ galois_invariant_subfield Ω F, ∀ c : Ω, x ≠ algebraMap Ω F c := by
    by_contra h
    push Not at h
    obtain ⟨y, hy, -⟩ := hG.def_X.finite_type_integral_finitely_generated
    have hle : Submodule.span Ω (galois_invariant_subfield Ω F : Set F) ≤ LinearMap.range (Algebra.linearMap Ω F) :=
      Submodule.span_le.2 fun u hu => by
        obtain ⟨c, hc⟩ := h u hu
        exact ⟨c, hc.symm⟩
    obtain ⟨c, hc⟩ := hle (h_deformation ▸ Submodule.mem_top : y ∈ Submodule.span Ω (galois_invariant_subfield Ω F : Set F))
    exact hy (hc ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := cl.exists_derivation_unit Ω F x hxc
  let X : Frame Ω F := ⟨x, D, hD⟩
  have hst := equivariant_submodule_frame_properties.frame_K_property cl X hxU
  have h_r_le_r_prime := cl.linear_dim_growth Ω F X 0
  rw [sub_zero, show (0 : divisor_data Ω F).degree_2 = 0 from Finsupp.sum_zero_index, hG.v_rank_eq_g] at h_r_le_r_prime
  have hdim : 2 ≤ finrank Ω (bounded_element_submodule Ω X.K) := by omega
  have := cl.h_finite_dim_7 Ω F X.K
  have kernel_nonzero : bounded_element_submodule Ω X.K ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨v, frame_derivative_formula, cons_le_sum_pairs⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kernel_nonzero
  obtain ⟨q₁, h_q_exists_2, h_q_exists_6, h_q_witness⟩ :=
    equivariant_submodule_frame_properties.equivariant_submodule_separating h_deformation hst (W := ⊥) frame_derivative_formula (by rwa [Submodule.mem_bot])
  have h_q1_ne_zero : q₁ ≠ 0 := by rwa [Submodule.mem_bot] at h_q_witness
  obtain ⟨v', hv', v_not_in_span⟩ : ∃ v ∈ bounded_element_submodule Ω X.K, v ∉ Submodule.span Ω {q₁} := by
    by_contra h
    push Not at h
    have := (Submodule.finrank_mono h).trans (finrank_span_singleton h_q1_ne_zero).le
    omega
  obtain ⟨q₂, h_separating_2, h_separating_3, h_separating⟩ := equivariant_submodule_frame_properties.equivariant_submodule_separating h_deformation hst hv' v_not_in_span
  have q2_ne_zero : q₂ ≠ 0 := fun h => h_separating (h ▸ Submodule.zero_mem _)
  have hnc : ∀ c : Ω, q₂ / q₁ ≠ algebraMap Ω F c := fun c hc => by
    rw [div_eq_iff h_q1_ne_zero] at hc
    apply h_separating
    rw [hc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  refine ⟨q₂ / q₁, div_mem h_separating_2 h_q_exists_2, fun halg => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := equivariant_submodule_frame_properties.alg_closed_surjectivity_equivariant_submodule_frame_properties halg
    exact hnc c hc.symm
  · have hb := equivariant_submodule_frame_properties.valuation_ratio_bound_equivariant_submodule_frame_properties cl X h_q_exists_6 h_separating_3 h_q1_ne_zero q2_ne_zero
    rw [(cl.derivation_negativity_degree Ω F _ hnc).2, hG.v_rank_eq_g] at hb
    omega

end bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable
