import Proofs.abelian_variety_heights
import Proofs.common_denominator_bound
set_option autoImplicit false

theorem theta_abelian_variety_heights.P.index_to_variable (he : theta_abelian_variety_heights.height_logheight_formula) : theta_abelian_variety_heights.not_implies_x := by
  intro ι _ k x fd m
  obtain ⟨N, a, b, c⟩ := theta_abelian_variety_heights.P.rule_entry.from_avg k (theta_abelian_variety_heights.one_2 x) none rfl (fun o => o.rec k.one_mem m) theta_abelian_variety_heights.ht fun F _ _ => he (Option ι) F
  exact ⟨N, a, b, fun v n u i => c v n u (some i)⟩
