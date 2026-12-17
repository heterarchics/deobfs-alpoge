import Proofs.automorphism_field_extension_2
import Proofs.frame_extension_conditions

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

theorem ad_implies (ad : combined_axioms_bundle) : frame_extension_property := by
  intro L Ω F _ _ _ _ _ _ t ht X
  obtain ⟨S, hx, hS⟩ := derivation_extension_lattice_reduction.automorphism_extension_generating_set.finite_set_generates_field_extension Ω F X.x
  obtain ⟨s, hs⟩ := derivation_extension_lattice_reduction.automorphism_extension_generating_set.automorphism_extension_from_finite_generating_set Ω F S hS
  have lv := (ad.mean L Ω t ht).level ⟨⊥, inferInstance⟩
  obtain ⟨N, -, hN, -⟩ := lv s
  choose j aeval_ring_hom_transcendence_composite_result j_cusp_form_discriminant_decay using fun γ : Ω ≃ₐ[N.1] Ω => hs γ.toRingEquiv fun c hc => γ.commutes ⟨c, hN c hc⟩
  have fin : ∀ f : F, ∃ u : Finset Ω, ∀ a a' : F ≃+* F, (∀ z ∈ S, a z = a' z) →
      (∀ c ∈ u, a (algebraMap Ω F c) = a' (algebraMap Ω F c)) → a f = a' f := fun f => by
    induction (hS ▸ IntermediateField.mem_top : f ∈ _) using IntermediateField.adjoin_induction with
    | mem z hz => exact ⟨∅, fun _ _ h _ => h z hz⟩
    | algebraMap c => exact ⟨{c}, fun _ _ _ h => h c (by simp)⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, frame_derivative_formula⟩ := hy
      exact ⟨u ∪ v, fun a a' h h' => by
        rw [map_add, map_add, hu a a' h fun c hc => h' c (by simp [hc]), frame_derivative_formula a a' h fun c hc => h' c (by simp [hc])]⟩
    | inv x _ hx => exact hx.imp fun u hu a a' h h' => by rw [map_inv₀, map_inv₀, hu a a' h h']
    | mul x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, frame_derivative_formula⟩ := hy
      exact ⟨u ∪ v, fun a a' h h' => by
        rw [map_mul, map_mul, hu a a' h fun c hc => h' c (by simp [hc]), frame_derivative_formula a a' h fun c hc => h' c (by simp [hc])]⟩
  choose u hu using fin
  refine ⟨⟨N, X, MonoidHom.mk' j fun γ γ' => RingEquiv.ext fun f => hu f _ _ (fun z hz => ?_) fun c _ => ?_, aeval_ring_hom_transcendence_composite_result,
    fun γ => j_cusp_form_discriminant_decay γ _ hx, fun f => ?_⟩, rfl⟩
  · rw [RingAut.mul_apply, j_cusp_form_discriminant_decay _ z hz, j_cusp_form_discriminant_decay _ z hz, j_cusp_form_discriminant_decay _ z hz]
  · rw [RingAut.mul_apply, aeval_ring_hom_transcendence_composite_result, aeval_ring_hom_transcendence_composite_result, aeval_ring_hom_transcendence_composite_result]
    rfl
  · obtain ⟨N', -, h, -⟩ := lv (u f)
    exact ⟨N', fun γ hγ => hu f (j γ) 1 (j_cusp_form_discriminant_decay γ) fun c hc => (aeval_ring_hom_transcendence_composite_result γ c).trans (congrArg _ (hγ c (h c hc)))⟩

theorem implies_reduced_basis_valuation (h : frame_extension_property) (s : frame_existence_property_reduced_basis_valuation) (c : def_derivation_height_main_2) : frame_basis_decomposition_statement := by
  intro L Ω F _ _ _ _ _ _ t ht hg X b
  obtain ⟨C, rfl⟩ := h L Ω F t ht X
  obtain ⟨S, M, hM, hB, -⟩ := s L Ω F t ht hg C b
  exact ⟨S, M, hM, hB, c L Ω F t ht hg C.X b S M hM⟩

end bounded_height_framework.reduced_basis_valuation
