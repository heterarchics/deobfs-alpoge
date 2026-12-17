module
public import Proofs.height_bound_extension_compat

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

theorem base_result : local_height_lower_bound_via_extension := by
  intro g L K _ _ _ _ m w ℓ h
  unfold transcendence_basis_data_gaussian_theta_transformations.global_height_at_place
  refine le_iInf fun L' => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun K' =>
    le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ =>
    le_iInf fun _ => le_iInf fun w' => le_iInf fun hinj => le_iInf fun hadj =>
    le_iInf fun h_covering_5 => ?_
  obtain ⟨O, h1, h2, h3⟩ := h L' K' w' hinj hadj h_covering_5
  refine le_iSup_of_le O (le_iSup_of_le h1 (le_iSup_of_le h2 ?_))
  refine le_sInf ?_
  rintro _ ⟨t, ht, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (h3 t ht)

end bounded_height_framework_2.gaussian_theta_transformations
