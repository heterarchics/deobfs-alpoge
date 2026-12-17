import Proofs.reduced_basis_valuation
import Proofs.valuation_ring_hom_props_3
import Proofs.galois_extension_existence
import Proofs.lattice_reduction_chain_4

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

open IntermediateField Module

namespace measurable_complexity_bound

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem equivalent_valuations_agree_on_field (N : finite_intermediate_fields L t) {b b' : ring_hom_data L t} (h : ring_hom_data.equivalent_characters N b b') :
    b.stdBasis_x N = b'.stdBasis_x N := by
  unfold ring_hom_data.stdBasis_x
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, he⟩
    exact ⟨hs, w, hw, by rw [← h w hw, he]⟩
  · rintro ⟨hs, w, hw, he⟩
    exact ⟨hs, w, hw, by rw [h w hw, he]⟩

theorem respects_equivalence_measurable_complexity_bound (N : finite_intermediate_fields L t) (c : ring_hom_data L t) {b b' : ring_hom_data L t} (h : ring_hom_data.equivalent_characters N b b') :
    ring_hom_data.equivalent_characters N c b ↔ ring_hom_data.equivalent_characters N c b' := by
  constructor
  · intro hc a ha
    rw [hc a ha, h a ha]
  · intro hc a ha
    rw [hc a ha, h a ha]

theorem scalar_mul_preserves_measurable {φ : ring_hom_data L t → ℝ} (hφ : finite_dg_structure φ) (c : ℝ) : finite_dg_structure (c • φ) := by
  obtain ⟨⟨N, h⟩, a, ha, hp⟩ := hφ
  exact ⟨⟨N, fun b b' hs => by simp [h b b' hs]⟩, a, ha, fun b hb => by simp [hp b hb]⟩

open Classical in
theorem finite_height_of_finite_val (hO : ∀ (N : finite_intermediate_fields L t) (b : ring_hom_data L t), generic_valuation_property fun b' => ¬ring_hom_data.equivalent_characters N b b')
    (N : finite_intermediate_fields L t) (c : ring_hom_data L t) :
    finite_dg_structure fun b => if ring_hom_data.equivalent_characters N c b then c.stdBasis_x N else 0 := by
  classical
  refine ⟨⟨N, fun b b' hs => ?_⟩, ?_⟩
  · simp only [propext (respects_equivalence_measurable_complexity_bound N c hs)]
  · obtain ⟨a, ha, hp⟩ := hO N c
    exact ⟨a, ha, fun b hb => by simp [hp b hb]⟩

theorem measurable_sum_formula (hA : ∀ p q : ring_hom_data L t → Prop, generic_valuation_property p → generic_valuation_property q → generic_valuation_property fun b => p b ∧ q b)
    (hI : integral_axioms (step_mean (L := L) (t := t)))
    (hO : ∀ (N : finite_intermediate_fields L t) (b : ring_hom_data L t), generic_valuation_property fun b' => ¬ring_hom_data.equivalent_characters N b b')
    (N : finite_intermediate_fields L t) (π : ring_hom_data L t → valuation_subring_data_reduced_basis_valuation L N.1) (hπ : surjective_basis_correspondence N π) (ψ : valuation_subring_data_reduced_basis_valuation L N.1 →₀ ℝ) :
    finite_dg_structure (fun b => ψ (π b) * b.stdBasis_x N) ∧
      step_mean (fun b => ψ (π b) * b.stdBasis_x N) = ψ.sum (fun _ x => x) / finrank L⟮t⟯ N.1 := by
  classical
  obtain ⟨hsurj, hiff, -⟩ := hπ
  choose σ hσ using hsurj
  have homogeneous_component_id : ∀ b, ring_hom_data.equivalent_characters N (σ (π b)) b := fun b => (hiff _ _).mp (hσ (π b))
  let ι : valuation_subring_data_reduced_basis_valuation L N.1 → ring_hom_data L t → ℝ := fun P b => if ring_hom_data.equivalent_characters N (σ P) b then (σ P).stdBasis_x N else 0
  have hι : ∀ P, finite_dg_structure (ι P) := fun P => finite_height_of_finite_val hO N (σ P)
  have heq : (fun b => ψ (π b) * b.stdBasis_x N) = ∑ P ∈ ψ.support, ψ P • ι P := by
    funext b
    rw [Finset.sum_apply]
    by_cases hb : π b ∈ ψ.support
    · rw [Finset.sum_eq_single (π b)]
      · simp [ι, homogeneous_component_id b, equivalent_valuations_agree_on_field N (homogeneous_component_id b)]
      · intro P _ hP
        have hn : ¬ring_hom_data.equivalent_characters N (σ P) b := fun hs => hP (by rw [← (hiff _ _).mpr hs, hσ P])
        simp [ι, hn]
      · exact fun h => absurd hb h
    · rw [Finsupp.notMem_support_iff.mp hb, zero_mul]
      refine (Finset.sum_eq_zero fun P hP => ?_).symm
      have hn : ¬ring_hom_data.equivalent_characters N (σ P) b := fun hs => hb (by rw [← (hiff _ _).mpr hs, hσ P]; exact hP)
      simp [ι, hn]
  obtain ⟨hs, hm⟩ := hI.growth_bound_finset_sum hA ψ.support (fun P => ψ P • ι P)
    fun P _ => scalar_mul_preserves_measurable (hι P) (ψ P)
  refine ⟨heq ▸ hs, ?_⟩
  rw [heq, hm, Finsupp.sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [hI.smul (ψ P) (ι P) (hι P), hI.place N (σ P), mul_one_div]

end measurable_complexity_bound

theorem opaque_implication_chain_reduced_basis_valuation_2 : representable_as_sum := by
  intro c hR hU hO hM L Ω _ _ _ t hb N π hπ ψ
  exact measurable_complexity_bound.measurable_sum_formula (opaque_proposition_chain_holds c to_fin_n hR hU L Ω t hb) (hM L Ω t hb) (hO L Ω t hb) N π hπ ψ

end bounded_height_framework.reduced_basis_valuation
