import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

theorem valuation_bound_surjectivity_unconditional : valuation_bound_surjectivity_implication := by
  intro h_last_2 height_with_unity_prepended h_bound_16 h_gen_result h_theta_transform h_nonvanishing_frame M Γ g g' hg hg'
  obtain ⟨c, hc, c_in_span, z, hz, -⟩ := Γ.formally_smooth_fraction_ring_case
  have hsep : transcendental_separable_field_extension_valuation M.F c.2 := (h_bound_16 M c hc).2.1
  have hbij : Function.Bijective fun s : M.K => s • KaehlerDifferential.D M.F M.K c.2 :=
    (h_last_2 M.F M.K M.function.1).2.2 c.2 hsep
  obtain ⟨-, h_le_add⟩ := ((height_with_unity_prepended M.F M.K).1 g).mp hg
  have h_degree_formula : FiniteDimensional M.F (intermediate_submodule_field_extension_valuation M.F M.K) := ((height_with_unity_prepended M.F M.K).2 M.function).1
  obtain ⟨height_unity_bound, g_in_closure⟩ := ((height_with_unity_prepended M.residue_field_field_extension_valuation Γ.L).1 g').mp hg'
  have finite_dim_q : FiniteDimensional M.residue_field_field_extension_valuation (intermediate_submodule_field_extension_valuation M.residue_field_field_extension_valuation Γ.L) := ((height_with_unity_prepended M.residue_field_field_extension_valuation Γ.L).2 height_unity_bound).1
  obtain ⟨-, -, -, -, hD, -⟩ := h_theta_transform M Γ z c hc c_in_span hz
  let φ : M.K →ₗ[M.F] Ω[M.K⁄M.F] :=
    { toFun := fun s => s • KaehlerDifferential.D M.F M.K c.2
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a s => by simp [smul_assoc] }
  let e : M.K ≃ₗ[M.F] Ω[M.K⁄M.F] := LinearEquiv.ofBijective φ hbij
  let E : Submodule M.F M.K := (intermediate_submodule_field_extension_valuation M.F M.K).comap e.toLinearMap
  have is_unit_preserved_under_ring_map : E.map e.toLinearMap = intermediate_submodule_field_extension_valuation M.F M.K :=
    Submodule.map_comap_eq_of_surjective e.surjective _
  let exponential_bound_k_bounded_field_degree_framework : E ≃ₗ[M.F] intermediate_submodule_field_extension_valuation M.F M.K :=
    (e.submoduleMap E).trans (LinearEquiv.ofEq _ _ is_unit_preserved_under_ring_map)
  have h_claim_2 : FiniteDimensional M.F E := LinearEquiv.finiteDimensional exponential_bound_k_bounded_field_degree_framework.symm
  obtain ⟨E', h_k_exists_2, hrk⟩ := h_gen_result M Γ E h_claim_2
  let combined_map_first_component : E' →ₗ[M.residue_field_field_extension_valuation] Ω[Γ.L⁄M.residue_field_field_extension_valuation] :=
    { toFun := fun s => s.1 • KaehlerDifferential.D M.residue_field_field_extension_valuation Γ.L (Γ.ρ z)
      map_add' := fun a b => by simp [add_smul]
      map_smul' := fun a s => by simp [smul_assoc] }
  have hψ : ∀ s, combined_map_first_component s ∈ intermediate_submodule_field_extension_valuation M.residue_field_field_extension_valuation Γ.L := by
    intro s
    have hs : s.1 ∈ (E' : Set Γ.L) := s.2
    rw [h_k_exists_2] at hs
    obtain ⟨f, hf, bilinear_form_sub_left⟩ := hs
    have hfE : f.1 • KaehlerDifferential.D M.F M.K z.1 ∈ intermediate_submodule_field_extension_valuation M.F M.K := by
      rw [hz]; exact hf
    have := h_nonvanishing_frame M Γ f z hfE
    show s.1 • KaehlerDifferential.D M.residue_field_field_extension_valuation Γ.L (Γ.ρ z) ∈ intermediate_submodule_field_extension_valuation M.residue_field_field_extension_valuation Γ.L
    rw [← bilinear_form_sub_left]; exact this
  let ψ : E' →ₗ[M.residue_field_field_extension_valuation] intermediate_submodule_field_extension_valuation M.residue_field_field_extension_valuation Γ.L := LinearMap.codRestrict _ combined_map_first_component hψ
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro s hs
    have h0 : s.1 • KaehlerDifferential.D M.residue_field_field_extension_valuation Γ.L (Γ.ρ z) = 0 := congrArg Subtype.val hs
    rcases smul_eq_zero.mp h0 with h | h
    · exact Subtype.ext h
    · exact absurd h hD
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [← h_le_add, ← g_in_closure, ← exponential_bound_k_bounded_field_degree_framework.finrank_eq, ← hrk]
  exact hle

end bounded_height_framework.smooth_proper_integral_curve
