import Proofs.subalgebra_order_gap
import Proofs.integral_closure_dvr
import Proofs.bounded_function_isomorphism

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle

theorem opaque_prop_chain_one_holds : field_implication_seven_hypotheses_to := by
  intro c pl gp ge m_theorem half_rank ex F K _ _ _ _ g D j hg hj
  obtain ⟨μ, Φ, τ, j', hΦ, hτ, hj', hE⟩ := ex F K g D j hj
  replace hE : D.compatible_extension j Φ τ j' := hE
  have := (m_theorem F K g D).1
  obtain ⟨h1, h2, -⟩ := gp F K g j D.genus_2.1 hj.1
  obtain ⟨h_coeff_eq_15, h2', -⟩ := gp _ _ g j' D.genus_2.2 hj'
  have hA := subalgebra_map_preserves_property hΦ h1
  obtain ⟨C, hC, -, e⟩ := (c.height_with_iff.h_order_valuation F g _).1 hA.1 hA.2
  have off : ∀ y ∈ C.ring, ∃ f, field_membership_via_valuation_subring j f ∧ y = Φ (j f) := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := e ▸ hy
    obtain ⟨f, hf, rfl⟩ := ((pl F K g j D.genus_2.1 hj.1).1 x).1 hx
    exact ⟨f, hf, rfl⟩
  obtain ⟨C₀, h₀, e₀, -⟩ := c.model D.O F g C hg hC
    (fun d hd => e ▸ hE.exists_element_with_property_j c pl gp m_theorem half_rank hΦ hτ hj.1 hj' hd.1) fun h _ => by
      obtain ⟨f, hf, e⟩ := off _ (Algebra.subset_adjoin ⟨h, rfl⟩)
      exact e ▸ hE.kernel_eq_image_pi_smul m_theorem hf
  refine ⟨C₀, μ, Φ, h₀, integral_closure_preservation_under_surjection (F := F) c ge τ hτ C₀ h₀ ?_ ?_, hΦ, (e₀.trans e).symm⟩
  · rw [e₀, e]
    exact IsIntegrallyClosed.of_equiv (Φ.subalgebraMap (valuation_adjoin_subalgebra j)).toRingEquiv
  · have frame_derivative_formula := ((c.height_with_iff.ring_span_char _ g C₀ h₀).2.2.2.2.2.1 _ τ).1
    have hB := (c.height_with_iff.h_order_valuation D.κ g _).2 _ frame_derivative_formula rfl
    rwa [subalgebra_antisymm (A := (C₀.map τ).ring) (Algebra.adjoin_le ?_) ⟨hB.1, hB.2.1⟩ h_coeff_eq_15]
    rintro _ ⟨i, rfl⟩
    obtain ⟨f, hf, e⟩ := off _ (e₀.le (Algebra.subset_adjoin ⟨i, rfl⟩))
    exact hE.alg_hom_maps_into_submodule m_theorem hτ hf e

end bounded_height_framework.height_bound_conjectures_2.Field
