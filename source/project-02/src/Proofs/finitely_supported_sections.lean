import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

namespace finitely_supported_sections_2

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

private noncomputable def finitely_supported_sections (hL : frame_map_linearity) (Φ : Frame k F) : Submodule k (valuation_subring_data_reduced_basis_valuation k F → F) where
  carrier := {α | (Function.support fun P => Φ.residue_map_abbrev P (α P)).Finite}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Pi.zero_apply]
    refine Set.finite_empty.subset fun P hP => hP ?_
    have h := (hL k F Φ P 0 0 0).1
    rw [add_zero] at h
    simpa using h
  add_mem' {α β} hα hβ := by
    simp only [Set.mem_ofPred_eq] at hα hβ ⊢
    refine (hα.union hβ).subset fun P hP => ?_
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hP (by simp only [Pi.add_apply, (hL k F Φ P _ _ 0).1, h.1, h.2, add_zero])
  smul_mem' c α hα := by
    simp only [Set.mem_ofPred_eq] at hα ⊢
    refine hα.subset fun P hP h0 => hP ?_
    simp only [Pi.smul_apply, Algebra.smul_def, (hL k F Φ P _ 0 c).2, h0, mul_zero]

private noncomputable def finsupp_eval_linear_map (hL : frame_map_linearity) (Φ : Frame k F) : finitely_supported_sections hL Φ →ₗ[k] k where
  toFun α := ∑ᶠ P, Φ.residue_map_abbrev P ((α : valuation_subring_data_reduced_basis_valuation k F → F) P)
  map_add' α β := by
    simp only [Submodule.coe_add, Pi.add_apply, (hL k F Φ _ _ _ 0).1]
    exact finsum_add_distrib α.2 β.2
  map_smul' c α := by
    simp only [Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def, (hL k F Φ _ _ 0 c).2,
      RingHom.id_apply]
    exact (mul_finsum _ c).symm

private theorem frame_ideal_le_finitely_supported (hL : frame_map_linearity) (hR : frame_vanishing) (Φ : Frame k F) :
    finite_support_valuations_span k F ≤ finitely_supported_sections hL Φ := by
  refine Submodule.span_le.mpr fun α hα => ?_
  change (Function.support fun P => Φ.residue_map_abbrev P (α P)).Finite
  refine ((Set.Finite.union hα (Φ.K.support.finite_toSet))).subset fun P hP => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Finset.mem_coe,
    Finsupp.mem_support_iff] at h
  refine hP (hR k F Φ P _ ?_)
  rw [h.2, neg_zero]
  exact h.1

end finitely_supported_sections_2

open finitely_supported_sections_2 in
theorem main_result_168 : conj_prop_d := by
  intro hT hL hR _ _ _ _ _ _ k F _ _ _ _ Φ
  obtain ⟨lam, is_homogeneous_2⟩ := LinearMap.exists_extend (finsupp_eval_linear_map hL Φ)
  have key : ∀ α (h : α ∈ finitely_supported_sections hL Φ), lam α = ∑ᶠ P, Φ.residue_map_abbrev P (α P) := fun α h =>
    LinearMap.congr_fun is_homogeneous_2 ⟨α, h⟩
  refine ⟨lam, fun α hα S hS => ?_, fun α hα => ?_⟩
  · rw [key α (frame_ideal_le_finitely_supported hL hR Φ hα)]
    refine finsum_eq_sum_of_support_subset _ fun P hP => ?_
    by_contra h_weighted_homog_sum
    exact hP (hR k F Φ P _ (hS P h_weighted_homog_sum))
  · obtain ⟨f, rfl⟩ := hα
    obtain ⟨S, hS0, h_finite_support_7⟩ := hT k F Φ f
    have hsub : (Function.support fun P => Φ.residue_map_abbrev P
        ((LinearMap.pi fun _ : valuation_subring_data_reduced_basis_valuation k F => (LinearMap.id : F →ₗ[k] F)) f P)) ⊆ S := by
      intro P hP
      by_contra h_weighted_homog_sum
      exact hP (by simpa using hS0 P h_weighted_homog_sum)
    rw [key _ ((S.finite_toSet).subset hsub), finsum_eq_sum_of_support_subset _ hsub]
    simpa using h_finite_support_7

end bounded_height_framework.reduced_basis_valuation
