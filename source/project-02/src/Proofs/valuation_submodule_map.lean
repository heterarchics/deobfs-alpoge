import Proofs.reduced_basis_valuation
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

open IntermediateField Module
open scoped NNReal

namespace valuation_equivalence_submodule_map

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem equivalent_valuations_agree_on_field {N : finite_intermediate_fields L t} {b b' : ring_hom_data L t} (h : ring_hom_data.equivalent_characters N b b') :
    b.stdBasis_x N = b'.stdBasis_x N := by
  unfold ring_hom_data.stdBasis_x
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact hl⟩
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact hl⟩

def map_finite_dim_submodule (γ : Ω ≃ₐ[L⟮t⟯] Ω) (N : finite_intermediate_fields L t) : finite_intermediate_fields L t :=
  ⟨N.1.map (γ : Ω →ₐ[L⟮t⟯] Ω), by
    have := N.2
    exact LinearEquiv.finiteDimensional (N.1.equivMap (γ : Ω →ₐ[L⟮t⟯] Ω)).toLinearEquiv⟩

theorem mem_mapped_submodule_iff_valuation_equivalence_submodule_map {γ : Ω ≃ₐ[L⟮t⟯] Ω} {N : finite_intermediate_fields L t} {a : Ω} :
    a ∈ (map_finite_dim_submodule γ N).1 ↔ ∃ x ∈ N.1, γ x = a := by
  simp [map_finite_dim_submodule, IntermediateField.mem_map]

theorem rank_preserved_under_map (γ : Ω ≃ₐ[L⟮t⟯] Ω) (N : finite_intermediate_fields L t) :
    finrank L⟮t⟯ (map_finite_dim_submodule γ N).1 = finrank L⟮t⟯ N.1 :=
  ((N.1.equivMap (γ : Ω →ₐ[L⟮t⟯] Ω)).toLinearEquiv.finrank_eq).symm

theorem congruence_preserved_under_map_valuation_equivalence_submodule_map {γ : Ω ≃ₐ[L⟮t⟯] Ω} {N : finite_intermediate_fields L t} {c c' b b' : ring_hom_data L t}
    (hc : c.row_op_closed_property γ b) (hc' : c'.row_op_closed_property γ b') :
    ring_hom_data.equivalent_characters (map_finite_dim_submodule γ N) c c' ↔ ring_hom_data.equivalent_characters N b b' := by
  constructor
  · intro h x hx
    rw [hc x, hc' x]
    exact h _ (mem_mapped_submodule_iff_valuation_equivalence_submodule_map.mpr ⟨x, hx, rfl⟩)
  · intro h a ha
    obtain ⟨x, hx, rfl⟩ := mem_mapped_submodule_iff_valuation_equivalence_submodule_map.mp ha
    rw [← hc x, ← hc' x]
    exact h x hx

theorem valuation_preserved_under_map_valuation_equivalence_submodule_map {γ : Ω ≃ₐ[L⟮t⟯] Ω} {N : finite_intermediate_fields L t} {c b : ring_hom_data L t} (hc : c.row_op_closed_property γ b) :
    c.stdBasis_x (map_finite_dim_submodule γ N) = b.stdBasis_x N := by
  unfold ring_hom_data.stdBasis_x
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    obtain ⟨x, hx, rfl⟩ := mem_mapped_submodule_iff_valuation_equivalence_submodule_map.mp hw
    exact ⟨hs, x, hx, by rw [hc x]; exact hl⟩
  · rintro ⟨hs, x, hx, hl⟩
    exact ⟨hs, γ x, mem_mapped_submodule_iff_valuation_equivalence_submodule_map.mpr ⟨x, hx, rfl⟩, by rw [← hc x]; exact hl⟩

theorem adjoin_root_element_decomposition {N : finite_intermediate_fields L t} {π : ring_hom_data L t → valuation_subring_data_reduced_basis_valuation L N.1} (hπ : surjective_basis_correspondence N π)
    (hpos : ∀ b : ring_hom_data L t, 0 < b.stdBasis_x N)
    (hfin : ∀ p : ring_hom_data L t → Prop, generic_valuation_property p →
      ∃ s : Finset (ring_hom_data L t), ∀ b, p b ∨ ∃ b' ∈ s, ring_hom_data.equivalent_characters N b b')
    {φ : ring_hom_data L t → ℝ} (hN : ∀ b b', ring_hom_data.equivalent_characters N b b' → φ b = φ b')
    (h0 : generic_valuation_property fun b => φ b = 0) :
    ∃ Φ : valuation_subring_data_reduced_basis_valuation L N.1 →₀ ℝ, ∀ b, φ b = Φ (π b) * b.stdBasis_x N := by
  classical
  obtain ⟨hsurj, h_c_prime_3, -⟩ := hπ
  have hσ : ∀ P, π (Function.surjInv hsurj P) = P := Function.surjInv_eq hsurj
  obtain ⟨s, hs⟩ := hfin _ h0
  let f : valuation_subring_data_reduced_basis_valuation L N.1 → ℝ := fun P =>
    φ (Function.surjInv hsurj P) / (Function.surjInv hsurj P).stdBasis_x N
  have hf : (Function.support f).Finite := by
    refine (s.image π).finite_toSet.subset fun P hP => ?_
    rcases hs (Function.surjInv hsurj P) with h | ⟨b', hb', hS⟩
    · exact (Function.mem_support.mp hP (by simp [f, h])).elim
    · rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨b', hb', ((hσ P).symm.trans ((h_c_prime_3 _ _).mpr hS)).symm⟩
  refine ⟨Finsupp.ofSupportFinite f hf, fun b => ?_⟩
  have hS : ring_hom_data.equivalent_characters N (Function.surjInv hsurj (π b)) b := (h_c_prime_3 _ _).mp (hσ _)
  rw [Finsupp.ofSupportFinite_coe]
  simp only [f]
  rw [hN _ _ hS, equivalent_valuations_agree_on_field hS, div_mul_cancel₀ _ (hpos b).ne']

end valuation_equivalence_submodule_map

theorem nine_hypothesis_implication_holds : prop_e_reduced_basis_valuation := by
  intro _ _ hR hU bilinear_axioms _ evaluate_at_onepoint _ h_intro_16 L Ω _ _ _ t hb γ φ ψ hφ hψ
  classical
  obtain ⟨⟨N, hN⟩, h0⟩ := hφ
  obtain ⟨-, π, hπ⟩ := hR L Ω t hb N
  obtain ⟨-, π', hπ'⟩ := hR L Ω t hb (valuation_equivalence_submodule_map.map_finite_dim_submodule γ N)
  obtain ⟨Φ, hΦ⟩ := valuation_equivalence_submodule_map.adjoin_root_element_decomposition hπ (fun b => (hU L Ω t hb N b).1) (evaluate_at_onepoint L Ω t hb N) hN h0
  have hsurj := hπ.1
  have h_c_prime_3 := hπ.2.1
  have h_rk_apply : ∀ b : ring_hom_data L t, ∃ c : ring_hom_data L t, c.row_op_closed_property γ b := by
    intro b
    obtain ⟨c, hc⟩ := bilinear_axioms L Ω t hb γ.symm b
    exact ⟨c, fun a => by rw [hc (γ a), AlgEquiv.symm_apply_apply]⟩
  choose back h_dim_bound using h_rk_apply
  let τ : valuation_subring_data_reduced_basis_valuation L N.1 → valuation_subring_data_reduced_basis_valuation L (valuation_equivalence_submodule_map.map_finite_dim_submodule γ N).1 := fun P =>
    π' (back (Function.surjInv hsurj P))
  have hτ : ∀ c b, c.row_op_closed_property γ b → π' c = τ (π b) := by
    intro c b hc
    apply (hπ'.2.1 _ _).mpr
    rw [valuation_equivalence_submodule_map.congruence_preserved_under_map_valuation_equivalence_submodule_map hc (h_dim_bound _)]
    exact (h_c_prime_3 _ _).mp (Function.surjInv_eq hsurj _).symm
  have hτi : Function.Injective τ := by
    intro P Q h
    have h' := (valuation_equivalence_submodule_map.congruence_preserved_under_map_valuation_equivalence_submodule_map (N := N) (h_dim_bound _) (h_dim_bound _)).mp ((hπ'.2.1 _ _).mp h)
    calc P = π (Function.surjInv hsurj P) := (Function.surjInv_eq hsurj P).symm
      _ = π (Function.surjInv hsurj Q) := (h_c_prime_3 _ _).mpr h'
      _ = Q := Function.surjInv_eq hsurj Q
  have h_psi_eq_2 : ψ = fun c => (Φ.mapDomain τ) (π' c) * c.stdBasis_x (valuation_equivalence_submodule_map.map_finite_dim_submodule γ N) := by
    funext c
    obtain ⟨b, hc⟩ := bilinear_axioms L Ω t hb γ c
    rw [hψ c b hc, hΦ b, hτ c b hc, Finsupp.mapDomain_apply_of_injective hτi, valuation_equivalence_submodule_map.valuation_preserved_under_map_valuation_equivalence_submodule_map hc]
  have phi_eq_comp : φ = fun b => Φ (π b) * b.stdBasis_x N := funext hΦ
  obtain ⟨hs1, hm1⟩ := h_intro_16 L Ω t hb _ π' hπ' (Φ.mapDomain τ)
  obtain ⟨-, exponential_inverse_for_level_two⟩ := h_intro_16 L Ω t hb N π hπ Φ
  refine ⟨by rw [h_psi_eq_2]; exact hs1, ?_⟩
  rw [h_psi_eq_2, hm1, phi_eq_comp, exponential_inverse_for_level_two, valuation_equivalence_submodule_map.rank_preserved_under_map,
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

end bounded_height_framework.reduced_basis_valuation
