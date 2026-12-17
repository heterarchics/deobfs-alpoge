import Proofs.weight_function_partition_unity

noncomputable section

open MeasureTheory Set Filter Topology Polynomial
open scoped LaurentSeries ENNReal

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
open main_multivariable_approximation (lifting_data_valuation_ring_axioms)

open derivative_map_closure in
theorem main_result_placeholder_hahn_series_approximation : implication_to_shifted_determinant_invariance := by
  intro L E A γ ψ a ψ' a' D D' ω hA hc hψ hψ' hr hr'
  obtain ⟨k, φ, b, U, x, hφ, hb, H⟩ := integral_closure_decomposition E hA hc
  have hU := H.prime_homogeneous_ideal_from_evaluation
  obtain ⟨σ, hσ⟩ : ∃ σ, local_section_existence_derivative_map_closure U σ := by
    choose! r hr σ hσ using fun z hz => submodule_generation_predicate.local_section_through_point (x := z) L.lintegral_tsum_ite_eq_change_of_vars hU.1 hz
    exact ⟨σ, fun z hz => ⟨_, (hσ z hz).1, Metric.mem_ball_self (hr z hz), (hσ z hz).2⟩⟩
  obtain ⟨P, hP, existence_special_eigenvector⟩ := derivative_ratio_equality hb hφ hψ hψ' hr hr'
  rw [H.weight_function_derivative_formula L hσ hψ a hr.1, H.weight_function_derivative_formula L hσ hψ' a' hr'.1]
  refine submodule_generation_predicate.integral_cong_ae_eq_on (((H.finite_zero_set_of_homomorphisms _ (H.weakly_differentiable_of_norm_bounded P) (H.exists_ne_zero P hP)).image _).measure_zero _)
    fun z hz => ?_
  obtain ⟨O, hO, h_xj_in_o, h_separation⟩ := hσ z hz.1
  have hpz : (fun _ => U.p z 0) = U.p z := funext fun i => by rw [Subsingleton.elim i 0]
  have h_next_component : DifferentiableAt ℂ (fun (s : ℂ) (_ : Fin 1) => s) (U.p z 0) :=
    differentiableAt_pi.2 fun _ => differentiableAt_id
  have hn : O ∈ 𝓝 fun _ => U.p z 0 := hO.1.mem_nhds (hpz ▸ h_xj_in_o)
  have hd : ∀ y : A, DifferentiableAt ℂ (fun s => x (σ z fun _ => s) y) (U.p z 0) := fun y =>
    DifferentiableAt.comp (g := fun ξ => x (σ z ξ) y) (U.p z 0) (((H.weakly_differentiable_of_norm_bounded y).1 O _ hO).differentiableAt hn) h_next_component
  have key := existence_special_eigenvector (fun s => x (σ z fun _ => s)) (U.p z 0) _ _ ?_ (hd ψ).hasDerivAt (hd ψ').hasDerivAt ?_
  · rw [hpz, h_separation] at key
    exact congrArg (‖·‖ₑ ^ 2) key
  · filter_upwards [h_next_component.continuousAt hn] with s hs
    exact (H.proj _ (hO.2.2 _ hs).1).trans (congrFun (hO.2.2 _ hs).2 0)
  · rw [hpz, h_separation]
    exact fun h => hz.2 ⟨hz.1, h⟩

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
