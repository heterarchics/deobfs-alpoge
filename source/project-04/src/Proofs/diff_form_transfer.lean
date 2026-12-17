module
public import Proofs.valuation_subring_cover

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

theorem combined_implication_differential_forms_transfer : combined_implication_differential_forms := by
  intro h_intro_param_5 hDiv h_intro_6 universal_condition k K _ _ _ _ n m A hA pred_trace ω hω q
  obtain ⟨y, fr_implies_property, hgen⟩ := hA.2.2.2 q
  by_cases hex : ∃ p : PrimeSpectrum A, p ≤ q ∧ p.asIdeal.height = 1
  · have key : ∀ p : PrimeSpectrum A, p ≤ q → p.asIdeal.height = 1 →
        ∃ h ∈ subalgebra_localization_denominators A p,
          ω = h • (PiTensorProduct.tprod K fun _ => kaehler_differential_wedge k n y : tensor_exterior_power k K n m) := by
      intro p hpq hp
      obtain ⟨O, hO, valuation_char⟩ := hDiv k K n A hA pred_trace p hp
      have hreg := hω O hO
      rw [valuation_char] at hreg
      exact h_intro_6 k K n m A q y fr_implies_property hgen p hpq ω hreg
    obtain ⟨p₀, h_p_zero, hp₀⟩ := hex
    obtain ⟨h, -, hh⟩ := key p₀ h_p_zero hp₀
    by_cases hW : (PiTensorProduct.tprod K fun _ => kaehler_differential_wedge k n y : tensor_exterior_power k K n m) = 0
    · refine ⟨0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, ?_⟩
      rw [hh, hW, smul_zero, Finset.univ_eq_empty, Finset.sum_empty]
    · have hmem : h ∈ subalgebra_localization_denominators A q := by
        refine h_intro_param_5 k K n A hA q h fun p hpq hp => ?_
        obtain ⟨h', hh', h_omega_ge_half⟩ := key p hpq hp
        have heq : h' = h := smul_left_injective K hW (h_omega_ge_half.symm.trans hh)
        exact heq ▸ hh'
      refine ⟨1, fun _ => h, fun _ _ => y, fun _ => hmem, fun _ _ i => fr_implies_property i, ?_⟩
      rw [hh, Fin.sum_univ_one]
  · have cubic_diophantine_bound_for_helper_fn : ∀ z : K, z ∈ subalgebra_localization_denominators A q := fun z =>
      h_intro_param_5 k K n A hA q z fun p hpq hp => absurd ⟨p, hpq, hp⟩ hex
    obtain ⟨t, c, z, -, -, hrep⟩ := universal_condition k K n m ω
    exact ⟨t, c, z, fun _ => cubic_diophantine_bound_for_helper_fn _, fun _ _ _ => cubic_diophantine_bound_for_helper_fn _, hrep⟩

end bounded_height_framework.V.extended_scheme_height_properties
