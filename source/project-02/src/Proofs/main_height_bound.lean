import Proofs.hypothesis_implication_chain_2
import Proofs.hahn_series_transfer
import Proofs.hahn_series_linear_map

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure

open bounded_height_framework.height_bound_conjectures_2 bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system
open hahn_series_finite_place_transfer hahn_series_linear_maps

theorem main_theorem : implication_main_hypotheses_to_height_bound_existence := by
  intro main_hypothesis_bundle_assembled embedding_structure_valuation_independence_properties h_embedding_4 F _ _ g n A χ hg hA hχ
  obtain ⟨C, Φ, h_proportionality, hCe, hc_le_n, h_finrank_bound_6, hΦ, hCA, -⟩ := main_hypothesis_bundle_assembled.cells.subalgebra_normalization F g A hg hA
  let κ : C.ring →ₐ[F] A := AlgHom.codRestrict ((Φ.symm : F⸨X⸩ →ₐ[F] F⸨X⸩).comp C.ring.val) A (fun x => by
    have hx : (x : F⸨X⸩) ∈ A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) := by rw [hCA]; exact x.2
    obtain ⟨a, ha, hax⟩ := Subalgebra.mem_map.1 hx
    change Φ.symm x ∈ A
    rw [← hax]
    simpa using ha)
  have section_bundle_quotient_2 : ∀ a : A, Φ a.1 ∈ C.ring := fun a => by
    rw [← hCA]
    exact Subalgebra.mem_map.2 ⟨a.1, a.2, rfl⟩
  have hκ : ∀ a : A, κ ⟨Φ a.1, section_bundle_quotient_2 a⟩ = a := fun a => Subtype.ext (by simp [κ])
  choose p hp h_selector_def using fun i => (embedding_structure_valuation_independence_properties F g C h_proportionality).1 ((χ i).comp κ)
  have h_chi_eval : ∀ i (a : A), χ i a = gen_element_of_index_schanuel_main_existence (p i) (Φ a) := fun i a => by
    rw [← h_selector_def i ⟨Φ a.1, section_bundle_quotient_2 a⟩, AlgHom.comp_apply, hκ]
  have p_injective : Function.Injective p := by
    intro i j hij
    refine hχ (AlgHom.ext fun a => ?_)
    rw [h_chi_eval, h_chi_eval, hij]
  refine ⟨⟨C, p⟩, ⟨⟨h_proportionality, hCe, hc_le_n, rfl⟩, h_proportionality, hp⟩, ?_, fun w hw => ?_, ?_⟩
  · intro L _ _ ρ
    refine ⟨fun _ => ⟨(h_finrank_bound_6 L ρ).1 ⟨(), by simp⟩, fun i j hij => p_injective ?_⟩, fun _ => ⟨(), by simp⟩⟩
    funext k
    exact ρ.injective (congrFun hij k)
  · exact finite_place_transfer_main main_hypothesis_bundle_assembled embedding_structure_valuation_independence_properties χ hg hA C Φ h_proportionality hΦ hCA p hp h_chi_eval w hw
  · intro E _ _ D Ψ μ v hD hiso hμ hb
    exact main_approximation_existence_hahn_series_linear_maps main_hypothesis_bundle_assembled embedding_structure_valuation_independence_properties χ C Φ h_proportionality hΦ hCA p hp h_chi_eval D Ψ μ v hD hiso hμ hb

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
