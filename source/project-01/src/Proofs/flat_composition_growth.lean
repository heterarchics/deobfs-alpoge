import Proofs.k_data_frame_bundle
import Proofs.derivation_span_filtration

noncomputable section

open Submodule Set

namespace ideal_saturation_main_theorems.K

theorem k_bundle_and_polynomial_growth_imply_flat_composition : k_data_bundle_structure → polynomial_growth_of_powers → noetherian_fiberwise_analysis := by
  intro o hH k E _ _ _ _ n r z D η hF _ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat left_kernel_of_one_minus_eps f
  obtain ⟨C, hC⟩ := left_kernel_of_one_minus_eps
  obtain ⟨A, hA, -, hz, δ, hδ⟩ := o.E_element_sum_zero k E (Fin r) (range z) η hF.fg (finite_range z)
  obtain ⟨l, c, x, h1, h2⟩ := derivation_span_filtration.existence_specialized_embedding z η A hA (fun i => hz ⟨i, rfl⟩) fun i a ha => by
    have h := (δ i ⟨a, ha⟩).2
    rw [hδ] at h
    exact h
  obtain ⟨H, h_apply_14⟩ := hH k E n l x (by simpa using hF.tb.cardinalMk_eq_trdeg.symm)
  have hW : (1 : E) ∈ span k (range (derivation_frame_existence.one_2 x)) := subset_span ⟨0, rfl⟩
  refine derivation_span_filtration.index_type_constructor z hF.tb.1 η nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (span k (range (derivation_frame_existence.one_2 z))) (span k (range (derivation_frame_existence.one_2 x))) (subset_span ⟨0, rfl⟩)
    (fun i => subset_span ⟨i.succ, rfl⟩) (z ∘ f) (fun i => subset_span ⟨(f i).succ, rfl⟩) hW
    (fg_span (finite_range _)) c H C (span_le.2 ?_) h2 h_apply_14 hC
  rintro _ ⟨i, rfl⟩
  refine Fin.cases ?_ (fun i => h1 i) i
  exact derivation_span_filtration.shift_le_iff hW (Nat.zero_le c) (by rw [pow_zero]; exact Submodule.one_le.1 le_rfl)

end ideal_saturation_main_theorems.K
