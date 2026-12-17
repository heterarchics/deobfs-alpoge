module
public import Proofs.smooth_adelic_approximation
public import Proofs.minpoly_height_spectrum
public import Proofs.valuation_subring_image
public import Proofs.valuation_poly_approximation
public import Proofs.algebraic_independence_base_change

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_subring_main_results
open NumberField IsDedekindDomain Module
open scoped Nat

theorem main_result_internal (h1 : height_one_spectrum_extension_property) (h2 : valuation_subring_image_property) (h3 : polynomial_approximation_property_valuation_subring_main_results)
    (h4 : algebraic_independence_preservation_valuation_subring_main_results) : valuation_subring_main_results := by
  intro hG hC
  unfold trivial_approximation_bound_condition uniformizer_structure
  intro L K _ _ _ _ g δ l w u hl h_log_height_9 delta_eq_one halg hind hfin total_coeff_degree evaluate_at_infty
  obtain ⟨L', K', _, _, _, _, _, _, w', π, t, hcomp, h_covering_5, pi_ne_zero_2, h_level_bound_2, h_extra_29, ht, hgen⟩ :=
    h1 L K w δ ! (Nat.factorial_pos δ) halg
  obtain ⟨aeval_injective, h_frobenius_2, h_deriv_degree_le⟩ := h4 L K L' K' g δ u hcomp hind hfin total_coeff_degree
  haveI := h_frobenius_2
  obtain ⟨O, h_intro_32, hres, hrank⟩ :=
    hG L' K' g (algebraMap K K' ∘ u) w' aeval_injective (Algebra.IsAlgebraic.of_finite _ _)
  have complex_sign_to_zmod2 := h2 L K L' K' g δ l w w' u π t O hl h_log_height_9 delta_eq_one hfin total_coeff_degree hcomp h_covering_5 pi_ne_zero_2 h_level_bound_2 h_extra_29 ht hgen
    h_intro_32 hres hrank
  have h_param_32 : O.valuation (l : K') < 1 := by
    have hw : w.valuation L (l : L) < 1 := by
      simpa using (w.valuation_lt_one_iff_mem (K := L) (l : 𝓞 L)).2 h_log_height_9
    have hw' : w'.valuation L' (l : L') < 1 := by
      simpa using (h_covering_5 (l : L)).2 hw
    have hmem : (l : K') ∈ O := by
      simpa using (hres (l : L')).2 hw'.le
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hmem) fun h1 => ?_
    have h_last_bound_2 : (l : L') ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
    have hinv : algebraMap L' K' (l : L')⁻¹ ∈ O := by
      rw [map_inv₀, ← O.valuation_le_one_iff, map_inv₀, map_natCast, h1, inv_one]
    have h2 := (hres _).1 hinv
    rw [map_inv₀] at h2
    have h3 :=
      one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 h_last_bound_2, hw'⟩
    exact absurd h2 (not_le.2 h3)
  have hsep := h3 L' K' (IntermediateField.adjoin L' (Set.range (algebraMap K K' ∘ u))) O δ l hl delta_eq_one h_param_32 h_frobenius_2
    h_deriv_degree_le
  obtain ⟨O', h_comap_bound, eventually_near_zero⟩ := hC L' K' g w' O (algebraMap K K' ∘ u) aeval_injective h_frobenius_2 h_intro_32 complex_sign_to_zmod2 hsep
  refine evaluate_at_infty L' K' w' hcomp h_covering_5 ⟨0, O', fun _ => by simp, ?_⟩
  simp only [Pi.zero_apply, map_zero, sub_zero, Nat.cast_one, div_one]
  exact eventually_near_zero

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_subring_main_results

namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds

public theorem theorem_chain_two_unconditional : valuation_subring_main_results :=
  valuation_subring_main_results.main_result_internal valuation_subring_main_results.height_one_spectrum_extension_public valuation_subring_main_results.valuation_subring_image_public valuation_subring_main_results.main_polynomial_approximation_result
    valuation_subring_main_results.algebraic_independence_preservation_main

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
