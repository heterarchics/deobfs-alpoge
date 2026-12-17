module
public import Proofs.dual_height_implication
public import Proofs.adjoin_transitivity_valuation
public import Proofs.integral_closure_forms
public import Proofs.smooth_approximation_stalk
public import Proofs.kaehler_differential_span_2

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual
open scoped NNReal ENNReal
open NumberField smooth_frame_approximation_height_bounds Module

public theorem prop_multi_implication : valuation_subring_preservation := by
  intro K₀ hB hG hD hU K _ A m 𝒩 hm h H
  obtain ⟨F, _, _, ψ, hψ, block_to_move_alt, bound⟩ := hB K A m hm
  have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
  have loc := main_theorem_public K (𝓞 K) ⊥ A 𝒩
  obtain ⟨B, -⟩ := determinant_bound_composition.derivations_form_basis_adjoin_transitivity_valuation _ m.isTranscendenceBasis.1
    (IntermediateField.isAlgebraic_adjoin_iff_top.2 m.isTranscendenceBasis.isAlgebraic)
  have sub : integral_form_conductor_set K (𝓞 K) (m.canonical_kahler_generator K A.functionField_abelian_scheme_morphisms) ⊆ 𝒩.coeff_submodule (m.canonical_kahler_generator K A.functionField_abelian_scheme_morphisms) :=
    fun c hc z => by
      obtain ⟨O, hO, e, hR⟩ := loc z
      rw [e]
      exact kaehler_differential_closing_unconditional K _ _ O _ (by rw [finrank_eq_card_basis B, Fintype.card_fin]) hO fun O' h_comap_bound le =>
        hc O' h_comap_bound fun r => le (hR r)
  have ne := hG K _ F _ ψ hψ _ m block_to_move_alt
  refine ⟨hU _ K _ m _ H (K₀.dual_vanishing_implies_minimality_instance K _ F _ ψ hψ _ m block_to_move_alt) ne sub, fun st => ?_⟩
  let 𝔞 : Submodule (𝓞 K) K :=
    { carrier := 𝒩.coeff_submodule (m.canonical_kahler_generator K A.functionField_abelian_scheme_morphisms)
      zero_mem' := fun z => by rw [map_zero, zero_smul]; exact integrality_norm_valuation_bounds.zero_form_is_integral _
      add_mem' := fun ha hb z => by rw [map_add, add_smul]; exact integrality_norm_valuation_bounds.integral_form_add (ha z) (hb z)
      smul_mem' := fun r c hc z => by
        obtain ⟨O, -, e, hR⟩ := loc z
        have := hc z
        rw [Algebra.smul_def, map_mul, mul_smul]
        rw [e] at this ⊢
        exact integrality_norm_valuation_bounds.integral_form_smul (fun _ hx _ hy => O.mul_mem hx hy) (hR r) this }
  obtain ⟨c, hc, c₀⟩ := ne
  exact hD K _ F _ ψ hψ _ m 𝔞 H ((Submodule.ne_bot_iff _).2 ⟨c, sub hc, c₀⟩) (bound 𝒩 h) st

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
