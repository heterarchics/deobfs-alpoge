import Proofs.archimedean_height_bounds

namespace bounded_height_framework_2.V.height_bound_roth_theorem
open germ_weight_and_complexity_bounds

theorem opaque_prop_implies_height_bound_roth_theorem : germ_weight_and_complexity_bounds := by
  intro hPL h_intro_var2 hr_applied hLP mem_v_all hSR hCe h_bound_60 hBC h_bc sum_nonneg_4 h_option_equiv_eq e err hDF
  exact main_complexity_bound_germ_weight_and_complexity_bounds hPL h_intro_var2 hr_applied hLP mem_v_all hSR hCe h_bound_60 hBC h_bc sum_nonneg_4 (h_option_equiv_eq e err hDF) exponent_parameter _ _ fun g j =>
    existence_of_archimedean_height_witnesses ((Nat.lt_pow_succ_log_self one_lt_two _).le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)))

end bounded_height_framework_2.V.height_bound_roth_theorem
