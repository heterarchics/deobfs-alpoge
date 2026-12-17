module
public import Proofs.exterior_power_derivations
public import Proofs.covering_lemma_base_change

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer
open NumberField IsDedekindDomain

theorem conjunction_of_eight_hypotheses (h_valuation_adjoin : local_valuation_approximation_adjoin) (h_compatible : height_one_spectrum_transfer_2) :
    eight_hypotheses_imply_smooth_frame_extension := by
  intro h_intro_32 h_intro_var_62 intro_hypothesis_15 intro_hypothesis_10 hUp h_main_8 h_integrality_9 g M hM L _ _ y F _ _ ρ m m₀ a N₁ δ h_delta_bound_7 hy _ hInt
    algebraic_input group_convolution_form halg
  have product_valuation_bound_relation_valuation_construction : ∃ x : Fin g → intermediate_field_from_ratio hM ρ, IsTranscendenceBasis L x :=
    ⟨fun i => (m₀.coord i : intermediate_field_from_ratio hM ρ), m₀.isTranscendenceBasis⟩
  obtain ⟨S, hS⟩ := h_valuation_adjoin h_intro_32 h_intro_var_62 intro_hypothesis_10 hUp g M hM L F ρ δ h_delta_bound_7 algebraic_input halg product_valuation_bound_relation_valuation_construction
  obtain ⟨L₁, _, _, a₁, h⟩ := covering_lemma_main_result L (intermediate_field_from_ratio hM ρ)
    (fun L' K' _ _ _ _ _ _ w' => height_one_spectrum_condition hM ρ δ K' w') S hS
    (fun w _ => h_compatible h_intro_var_62 hUp h_main_8 h_integrality_9 g M hM L F ρ δ h_delta_bound_7 algebraic_input halg product_valuation_bound_relation_valuation_construction w)
  refine ⟨L₁, inferInstance, inferInstance, a₁, fun L' K' _ _ _ _ _ b hb c hc j hj w' => ?_⟩
  have h_j_eq_comp : j = b.comp a₁ :=
    RingHom.ext fun x => (algebraMap L' K').injective (RingHom.congr_fun (hj.trans hb.1) x)
  subst h_j_eq_comp
  exact exterior_power_derivations.valuation_bound_main_statement_holds intro_hypothesis_15 g M hM L y F ρ m m₀ a N₁ δ hy hInt group_convolution_form halg L' K' _ hb w'
    (h L' K' b hb _ hj w') c hc

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer
