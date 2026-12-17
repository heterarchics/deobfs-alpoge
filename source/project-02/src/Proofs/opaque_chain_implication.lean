import Proofs.separability_local_decomposition
import Proofs.differential_form_integrality

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential smooth_proper_integral_curve TopologicalSpace
open scoped TensorProduct

open main_result_88 in
theorem extended_chain_to_opaque_conclusion : seven_hypotheses_chain_to_opaque_conclusion := by
  intro extended_scheme_structure_instance hI hP hC hS hL hF E _ _ C 𝒳 f i m hM hm
  have hf : purely_transcendental E C.field := (extended_scheme_structure_instance.feasible_set_def E C).1
  obtain ⟨t, ht, -⟩ := hf.1
  obtain ⟨d, h1, hD, hreg, -⟩ := Scheme.differential_form_properties extended_scheme_structure_instance.toscheme_data_bundle E C t ht
  obtain ⟨hA, hH⟩ := hF E C 𝒳 f i m hM hm d t ht h1 hD
  obtain ⟨M, rho_edge_bound, hfg, h_deformation⟩ := hL E C.field hf d t m ht h1 hD hm hA
  let L := LinearMap.toSpanSingleton C.field _ (omega_tprod E m (D E C.field t))
  have hL : ∀ φ, L φ = φ • omega_tprod E m (D E C.field t) := fun _ => rfl
  have hb := bijective_scalar_multiplication extended_scheme_structure_instance ht m
  have h_set_eq_singleton : (differential_submodule C f i m : Set _) = L '' M := by
    ext ω
    obtain ⟨φ, rfl⟩ := hb.2 ω
    rw [rho_edge_bound]
    exact (hH φ).trans (Function.Injective.mem_set_image (f := L) hb.1).symm
  refine ⟨fun U δ hU kernel_nonzero => ?_, mem_R_iff_zero hP hM h1 hD m, fun ω => ⟨fun hω y => ?_, fun H => ?_⟩, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (Opens.ne_bot_iff_nonempty U).mp kernel_nonzero
    have h := lifted_polynomial hI hM hy
    obtain ⟨_, e, hg, -, hr, -⟩ := hI E (𝓞 E) C 𝒳 f i hM
    have g : genericPoint 𝒳 ∈ U := hg ▸ h
    obtain ⟨B, θ, -, -, hθ⟩ := local_deriv_bound hP hM h1 hD h hU
    exact ⟨h, fun a b hab => germ_injective_of_isIntegral 𝒳 _ g (e.injective (by rw [hr U g h, hr U g h, hab])),
      _, (hθ _).mpr rfl, fun ϑ => (hθ ϑ).mp⟩
  · obtain ⟨U, h, ϑ, hy, hU⟩ := number_field_primitive_element_for_finite_set hI hP hM h1 hD y
    obtain ⟨a, ha⟩ := (mem_R_iff_zero hP hM h1 hD m ω).mp hω U h ϑ hU
    exact ⟨U, h, ϑ, a, hy, hU, ha⟩
  · obtain ⟨φ, rfl⟩ := hb.2 ω
    exact (hH φ).mpr (phi_in_module_generated_by_derivations extended_scheme_structure_instance hP hC hS hM ht h1 hD hm φ H)
  · have : differential_submodule C f i m = M.map (L.restrictScalars (𝓞 E)) := SetLike.coe_injective h_set_eq_singleton
    rw [Module.Finite.iff_fg, this]
    exact hfg.map _
  · have h2 : Submodule.span E (differential_submodule C f i m : Set _) =
        (Submodule.span E (M : Set C.field)).map (L.restrictScalars E) := by
      rw [h_set_eq_singleton, Submodule.map_span]
      rfl
    rw [h2]
    ext ω
    obtain ⟨φ, rfl⟩ := hb.2 ω
    refine Iff.trans ?_ ((hreg m φ).trans (h_deformation φ)).symm
    exact Function.Injective.mem_set_image (f := L) hb.1

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
