import Proofs.valuation_wronskian_bound_2
import Proofs.dual_derivations_transcendence_3
set_option autoImplicit false

namespace derivation_approximation_framework.valuation_bound_transcendence_basis_replacement
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J

theorem rel (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (div_valuation_eq_one : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (shift_deriv : derivation_approximation_framework.analytic_divisor_factorization) : derivation_approximation_framework.poly_property_implication := by
  intro k F L _ _ _ _ _ _ _ _ σ τ _ _ _ _ z D D' e f f' hF
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have component_2 := norm_product_eq_combined f.tb f.dual f'.dual hF
  refine ⟨component_2, fun O o m g γ => ⟨?_, ?_⟩⟩
  · rintro ⟨u, hu, h⟩
    have key : ∃ w : τ → L, (∀ i, w i ∈ O) ∧ O.valuation (wronskian_2x2 D u) ≤ O.valuation (wronskian_2x2 D' w) := by
      rcases div_valuation_eq_one F L f'.fg τ (z ∘ e) D' f' O o with a | ⟨w, i, adjugate_times_eval, un⟩
      · obtain ⟨w, hw, q⟩ := a (wronskian_2x2 D u)
        exact ⟨w, hw, by rwa [one_mul, pow_one] at q⟩
      · refine ⟨w, (valuation_extension_property_instance F L f'.fg τ O w i adjugate_times_eval).2.1, rel_zero_explicit_form f.tb f'.tb f.dual component_2 hF O o.2 w adjugate_times_eval.1 (fun δ p q a ha => ?_) u hu⟩
        refine shift_deriv F L f'.fg τ O w i (δ.restrictScalars ℤ) adjugate_times_eval un ?_ a trivial ha
        rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩) _
        · exact p c
        · exact q j
    obtain ⟨w, hw, q⟩ := key
    exact ⟨w, hw, h.trans (mul_le_mul_right (pow_le_pow_left' q m) γ)⟩
  · rintro ⟨u, hu, h⟩
    refine ⟨to_module_map e z u, fun i => ?_, by rwa [jacobian_invariance_under_embedding f.dual component_2]⟩
    obtain ⟨x, rfl⟩ := (sqrt_expression_nr e).surjective i
    rw [extend_family_eval]
    rcases x with j | b
    · exact hu j
    · obtain ⟨c, hc⟩ := hF b.1 b.2
      show z b.1 ∈ O
      rw [← hc]
      exact o.2 c

end derivation_approximation_framework.valuation_bound_transcendence_basis_replacement
