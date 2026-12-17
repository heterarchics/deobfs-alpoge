import Proofs.transcendence_conditions
import Proofs.derivation_valuation_discriminant

set_option autoImplicit false
namespace transcendence_main_conjectures.derivation_valuation_discriminant
theorem main_result_12 (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) : transcendence_main_conjectures.valuation_discriminant_nonzero_bound := by
  intro k K _ _ _ _ fg σ _ _ z D teichmuller_rep_eval O y eventually_nonempty_reduction ⟨yo, D', f, derivation_value_valuation_bound⟩
  obtain ⟨n, ch⟩ := (lifted_char_poly_eval k K fg σ y f.tb).2 z D teichmuller_rep_eval
  exact ⟨n, eval_at_o yo derivation_value_valuation_bound (ch D' f), fun π un p p0 => to_fin_conversion eventually_nonempty_reduction f.dual derivation_value_valuation_bound un _ p p0 le_rfl⟩
end transcendence_main_conjectures.derivation_valuation_discriminant
