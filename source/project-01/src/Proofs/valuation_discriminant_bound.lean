import Proofs.transcendence_conditions
import Proofs.derivation_valuation_discriminant

set_option autoImplicit false
namespace transcendence_main_conjectures.derivation_valuation_discriminant
theorem main_result_29 (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) : transcendence_main_conjectures.valuation_discriminant_nonzero_bound := by
  intro k K _ _ _ _ fg σ _ _ z D G_composition O y fiber_over_set ⟨yo, D', f, scalar_mul_filtration_step⟩
  obtain ⟨n, ch⟩ := (main_result_6_2 k K fg σ y f.tb).2 z D G_composition
  exact ⟨n, valuation_comap_exists_bound yo scalar_mul_filtration_step (ch D' f), fun π un p p0 => to_fin_conversion fiber_over_set f.dual scalar_mul_filtration_step un _ p p0 le_rfl⟩
end transcendence_main_conjectures.derivation_valuation_discriminant
