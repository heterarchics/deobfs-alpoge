module
public import Proofs.schuel_schanuel_height_transfer

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main

open schuel_schanuel_height_transfer in
theorem two_step_chain_implication_derivation_height_main_2 : schuel_schanuel_height_transfer := by
  intro G G' G'' left_kernel_of_one_minus_eps hJ' hT bound_result_2 h_log_height_8 bounded_lie_approx hFE h_intro_41 h_cast_nonneg_2 h_kernel_bound_3 mult_eval_graded_ideal analytic_bound g k _ _ θ r ι ι' _ ρ hρ ω G₀ homogeneous_submodule_as_span nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hΛ hsize
    analyticity_hyp K _ _ o ζ hgen σ hσ bounded_dependence_14 F E _ _ _ _ _ _ _ _ P n z h_stabilizer_comap hn hz
  have : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have : IsAlgClosure k E := IsAlgClosure.ofAlgebraic k F E
  exact exact_metric_extension left_kernel_of_one_minus_eps hJ' hT bound_result_2 h_log_height_8 bounded_lie_approx hFE h_intro_41 h_cast_nonneg_2 h_kernel_bound_3 mult_eval_graded_ideal analytic_bound ⟨k, r, ι, ρ, hρ, ω, G₀, homogeneous_submodule_as_span, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, E⟩
    ⟨inferInstance, hsize, analyticity_hyp⟩ hΛ K o ζ hgen hσ bounded_dependence_14 F P n z h_stabilizer_comap hn hz

end valuation_height_bounds_3.derivation_height_main
