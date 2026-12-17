import Proofs.valuation_transcendence
import Proofs.norm_coefficient_content
set_option autoImplicit false
namespace transcendence_main_conjectures.valuation_integral_closure_2

theorem eval_zero_iff_dvd_coefficients_valuation_integral_closure_2 : transcendence_main_conjectures.norm_coefficient_and_degree_property := by
  intro k K _ _ _ _ fg ι _ _ _ _ τ y h F
  obtain ⟨a1, a2⟩ := norm_coefficients_and_content_decomposition fg h F (transcendence_main_conjectures.valuation_subring_not_mem_iff k y F) rfl
  exact ⟨a1, a2.trans ⟨fun ⟨c, c0, P, p, e⟩ => ⟨_, c, c0, P, ⟨p, rfl⟩, e⟩, fun ⟨_, c, c0, P, p, e⟩ => ⟨c, c0, P, p.1, e⟩⟩⟩

end transcendence_main_conjectures.valuation_integral_closure_2
