import Proofs.valuation_wronskian_bound_2
import Proofs.valuation_algebraic_independence
set_option autoImplicit false

namespace derivation_approximation_framework.valuation_bound_transcendence_basis_replacement

theorem implies_valuation_bound_transcendence_basis_replacement (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) : derivation_approximation_framework.valuation_over_or_comap := by
  intro k Ω R _ _ _ _ _ _ _ _ fg τ κ _ _ _ _ t u O i tt adjugate_times_eval
  have := (valuation_extension_property_instance k R fg (τ ⊕ κ) O u i adjugate_times_eval).1.1
  refine or_iff_not_imp_left.2 fun n => ?_
  obtain ⟨s, hs⟩ := not_forall.1 n
  exact transcendence_basis_replacement_full O tt adjugate_times_eval.1 adjugate_times_eval.2.1 adjugate_times_eval.2.2 s hs _ rfl

end derivation_approximation_framework.valuation_bound_transcendence_basis_replacement
