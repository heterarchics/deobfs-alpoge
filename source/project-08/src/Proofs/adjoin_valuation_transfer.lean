import Proofs.valuation_spectral_radius
import Proofs.valuation_span_independence

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field

namespace extension_data_valuation_ring_integral_closure
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : extension_data_valuation_ring_integral_closure F K g)

private theorem adjoin_membership_criterion (R : Type) [CommRing R] [Algebra R K] (f : K) :
    f ∈ Algebra.adjoin R {D.φ.1} ↔ f ∈ Submodule.span R (Set.range fun i : ℕ => (D.φ ^ i).1) := by
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submonoid.coe_powers]
  simp

private theorem powers_of_phi_linearly_independent : LinearIndependent D.κ fun i : ℕ => D.ρ (D.φ ^ i) := by
  have := (Polynomial.basisMonomials D.κ).linearIndependent.map' (Polynomial.aeval (D.ρ D.φ)).toLinearMap
    (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 D.rho_phi_transcendental_and_finite_dim.1))
  simpa [Function.comp_def] using this

theorem adjoin_over_subring_from_valuation_ring {f : K} (hf : f ∈ Algebra.adjoin F {D.φ.1}) (hV : f ∈ D.V) :
    f ∈ Algebra.adjoin D.O {D.φ.1} := by
  exact (D.adjoin_membership_criterion _ _).2 (span_over_subring_membership D.rho_zero_iff_valuation_lt_one_adjoin_valuation_ring_extension D.rho_maps_algebra_map_to_range D.powers_of_phi_linearly_independent
    (fun a h => (D.algebraMap_mem_V_iff_mem_O a).1 h) ((D.adjoin_membership_criterion _ _).1 hf) hV)

theorem valuation_matches_image_from_subring {f : K} (hf : f ∈ Algebra.adjoin F {D.φ.1}) :
    ∃ a : F, D.V.valuation f = D.V.valuation (algebraMap F K a) := by
  exact valuation_attained_in_span D.rho_zero_iff_valuation_lt_one_adjoin_valuation_ring_extension D.rho_maps_algebra_map_to_range D.powers_of_phi_linearly_independent ((D.adjoin_membership_criterion _ _).1 hf)

theorem exists_common_denominator_finset {f : K} (hf : f ∈ F⟮D.φ.1⟯) : ∃ q ∈ Algebra.adjoin D.O {D.φ.1},
    D.V.valuation q = 1 ∧ q * f ∈ Algebra.adjoin F {D.φ.1} := by
  obtain ⟨p, hp, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hf
  obtain rfl | h0 := eq_or_ne q 0
  · exact ⟨1, one_mem _, map_one _, by simp⟩
  obtain ⟨a, ha⟩ := D.valuation_matches_image_from_subring hq
  have boolean_component_weight : D.V.valuation (algebraMap F K a⁻¹ * q) = 1 := by
    rw [map_mul, map_inv₀, map_inv₀, ← ha, inv_mul_cancel₀ ((map_ne_zero _).2 h0)]
  refine ⟨_, D.adjoin_over_subring_from_valuation_ring (mul_mem (algebraMap_mem _ _) hq) ((D.V.valuation_le_one_iff _).1 boolean_component_weight.le), boolean_component_weight, ?_⟩
  rw [mul_assoc, mul_div_cancel₀ _ h0]
  exact mul_mem (algebraMap_mem _ _) hp

theorem residue_of_adjoin_element_in_residue_adjoin (f : D.V) (hf : f.1 ∈ (algebraMap F⟮D.φ.1⟯ K).range) :
    D.ρ f ∈ (algebraMap D.κ⟮D.ρ D.φ⟯ D.L).range := by
  obtain ⟨⟨x, hx⟩, e⟩ := hf
  obtain rfl : x = f.1 := e
  obtain ⟨q, hq, boolean_component_weight, hp⟩ := D.exists_common_denominator_finset hx
  let Q : D.V := ⟨q, D.adjoin_phi_subset_V hq⟩
  have h0 : D.ρ Q ≠ 0 := fun h => ((D.rho_zero_iff_valuation_lt_one_adjoin_valuation_ring_extension Q).1 h).ne boolean_component_weight
  refine ⟨⟨D.ρ f, IntermediateField.mem_adjoin_iff_div.2 ⟨_, D.rho_maps_adjoin_to_adjoin (Q * f)
    (D.adjoin_over_subring_from_valuation_ring hp (Q * f).2), _, D.rho_maps_adjoin_to_adjoin Q hq, ?_⟩⟩, rfl⟩
  rw [map_mul, mul_div_cancel_left₀ _ h0]

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.height_bound_conjectures_2.Field
