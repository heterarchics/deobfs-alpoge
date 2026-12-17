import Proofs.empty_module_5

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Val

open scoped NNReal

theorem val_section_valuation_implication : valuation_extension_to_trace_bound := by
  intro group_morphism_eq_of_hom_eq k K _ _ _ _ _ w₀ φ
  obtain ⟨W, hW⟩ := group_morphism_eq_of_hom_eq K (AlgebraicClosure K) w₀
  have : Nonempty (K →ₐ[k] AlgebraicClosure K) := ⟨IsScalarTower.toAlgHom k K (AlgebraicClosure K)⟩
  obtain ⟨σ₀, -, h_convolution⟩ := Finset.exists_max_image Finset.univ
    (fun σ : K →ₐ[k] AlgebraicClosure K => W (σ φ)) Finset.univ_nonempty
  refine ⟨W.comap σ₀.toRingHom, fun a => ?_, fun i => ?_⟩
  · rw [Valuation.comap_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes, ← hW,
      ← IsScalarTower.algebraMap_apply]
  · rw [← hW, ← IsScalarTower.algebraMap_apply, trace_eq_sum_embeddings (E := AlgebraicClosure K)]
    refine Valuation.map_sum_le _ fun σ _ => ?_
    rw [map_pow, map_pow, Valuation.comap_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    exact pow_le_pow_left' (h_convolution σ (Finset.mem_univ _)) i

end bounded_height_framework.scheme_height_bounds.Val
