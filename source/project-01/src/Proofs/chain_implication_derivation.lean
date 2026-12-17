import Proofs.valuation_dichotomy_height
import Proofs.multilinear_kahler_differential
set_option autoImplicit false
noncomputable section
open bounded_height_framework_2 bounded_height_framework_2.V.extended_scheme_height_properties
namespace derivation_frame_existence

theorem chain_of_implications_quadratic_bound : schneider_transcendence_height.char_p_evaluation_identity → derivation_axioms → is_regular_at_valuation_homogeneous_polynomials_3 := by
  intro aeval_homogeneous_scaling_independence_valuation fderiv_of_smooth_map_differentiable k K _ _ _ _ p m τ f
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  refine ⟨fun hτ hf => ⟨fun h0 => ?_, τ, hτ, fun i => ?_⟩, fun O Z ρ hO hF hρ => ?_⟩
  · obtain ⟨δ, hδ⟩ := (fderiv_of_smooth_map_differentiable k K).2.1 p τ hτ
    obtain ⟨ev, he⟩ := (aeval_homogeneous_scaling_independence_valuation k K p).2 m δ
    have h1 : (Matrix.of fun a i => δ a (τ i)) = 1 := by
      ext a i
      rw [Matrix.of_apply, hδ]
      by_cases h : a = i <;> simp [Matrix.one_apply, h]
    have h2 : ev (PiTensorProduct.tprod K fun _ => kaehler_differential_wedge k p τ) = 1 :=
      (he fun _ => τ).trans (Finset.prod_eq_one fun e _ => (congrArg Matrix.det h1).trans Matrix.det_one)
    have k_nonneg_2 : schneider_transcendence_height.shifted_n k m τ (f * 1) = 0 := h0
    have h3 : ev (schneider_transcendence_height.shifted_n k m τ (f * 1)) = 0 := by rw [k_nonneg_2, map_zero]
    rw [schneider_transcendence_height.shifted_n, map_smul, h2, mul_one, smul_eq_mul, mul_one] at h3
    exact hf h3
  · show schneider_transcendence_height.shifted_n k m τ (f * τ i) = τ i • schneider_transcendence_height.shifted_n k m τ (f * 1)
    rw [schneider_transcendence_height.shifted_n, schneider_transcendence_height.shifted_n, smul_smul, mul_one, mul_comm]
  · obtain ⟨q, z, t, hz, hD, ratio_le_sum_cross⟩ := hF
    let E := (Fintype.equivFin (Fin m → Fin p → Fin q)).symm
    have hu : (p.factorial : K)⁻¹ ∈ O := by simpa using hO (p.factorial : k)⁻¹
    refine ⟨_, fun a => f * ∏ e, ((Matrix.of fun a' b => t a' (E a e b)).det * (p.factorial : K)⁻¹),
      fun a e i => z (E a e i), fun a => multilinear_expansion_kahler_valuation.taylor_coeff_in_submodule O f ρ _ _ hu hρ fun e => ratio_le_sum_cross _, fun a e i => hz _, ?_⟩
    have h := multilinear_expansion_kahler_valuation.dehomogenization (M := KaehlerDifferential k K) (m := m) (exteriorPower.ιMulti K p) (PiTensorProduct.tprod K)
      (fun a => KaehlerDifferential.D k K (τ a)) (fun i => KaehlerDifferential.D k K (z i)) z t
      (fun a => multilinear_expansion_kahler_valuation.omega (τ a) z (t a) fun D => hD D a) f
    exact h.trans (Equiv.sum_comp E _).symm

end derivation_frame_existence
