import Proofs.valuation_wronskian_bound_2
import Proofs.fixed_field_transcendence
import Proofs.alg_independence_galois

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.ultraproduct_transcendence_basis_valuation_bound
open IntermediateField GT Set

lemma twisted_gl_map (hS : height_transfer_through_algebraic_map_derivation_approximation_framework) {F F' W W' : Type} [Field F] [CharZero F] [Field F'] [Field W] [Field W'] [Algebra F W] [Algebra F' W']
    (s : F →+* F') (β : W →+* W') (h : ∀ c, β (algebraMap F W c) = algebraMap F' W' (s c)) (hW : transcendence_basis_derivation_property F W)
    (hg : adjoin F' (range β) = ⊤) : transcendence_basis_derivation_property F' W' := by
  let _ := s.toAlgebra
  let _ : Algebra F W' := ((algebraMap F' W').comp s).toAlgebra
  have : IsScalarTower F F' W' := .of_algebraMap_eq fun _ => rfl
  let j : W →ₐ[F] W' := ⟨β, h⟩
  exact hS F F' W' W j hW (span_finite_generation j hg hW.1) (algebraic_extension_from_algebraic_generators _ hg)

theorem gal_action_on_points (hT : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework) (hC : derivation_approximation_framework.property_closed_under_supremum) (hS : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (hD : derivation_approximation_framework.height_property_simplified_transfer) : derivation_approximation_framework.torus_fourier_theta_series := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j _ hfg hG hF W hW
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨-, hl, he⟩ := hT.1 k F L K j hfg hG hF
  have hf : ∀ C : IntermediateField k K, C.FG := fun C => GT.algebraic_independence_finite_generation.fg_subfield_inheritance le_top hfg
  obtain ⟨C, ι, _, α, hα, h1, h2⟩ := combined_construction j hF.1 (fun s => he F L j s hF) hf W
  have h3 : transcendence_basis_derivation_property F (⨆ i, adjoin F (α i '' W) :) := hC F L ι (fun i => adjoin F (α i '' W)) fun i => by
    obtain ⟨s, hs⟩ := hα i
    obtain ⟨β, h4, h5⟩ := factor_endomorphism_through_adjoin_image (α i) W
    exact twisted_gl_map hS s β (fun c => Subtype.ext ((h4 _).trans (hs c))) hW h5
  rw [h1] at h3
  obtain ⟨j', h4⟩ := exists_alg_equiv_preserving_trdeg_ultraproduct_transcendence_basis_valuation_bound j hl C
  exact ⟨C, hD k F _ C j' (fg_top_of_fg_intermediate C (hf C)) h4 h3, h2⟩

end derivation_approximation_framework.ultraproduct_transcendence_basis_valuation_bound
