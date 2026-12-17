import Proofs.exponential_bound_estimates
import Proofs.bounded_computability_hierarchy

namespace bounded_height_framework_2.gaussian_theta_transformations

open _root_.matrix_quadratic_forms_2

private theorem sum_pair_function_identity :
    bounded_computable_fn (fun p : ℕ × ℕ => p.1 + p.2) 9 fun p => tower_bound_explicit_matrix_quadratic_forms p.1 p.2 := by
  have hx : bounded_computable_fn (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.1 := .lift_to_extended_index .fst fun _ => le_self_add
  have hy : bounded_computable_fn (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.2 := .lift_to_extended_index .snd fun _ => le_add_self
  have g1 := hx.add (.const (c := 1) (by decide))
  have rho_inv_mul_eq_one := hy.pow (.const (c := 2) (by decide))
  have a := g1.mul rho_inv_mul_eq_one
  have component_2 := a.pow (hx.mono (by decide))
  have b := (g1.mono (by decide)).mul component_2
  have n := (hy.mono (by decide)).mul b
  have tg := (bounded_computable_fn.const (c := 2) (by decide)).mul hx
  have h_pow_mono_2 := (hy.mono (by decide)).pow tg
  have real_combined_power_bound := n.pow (.const (c := 2) (by decide))
  have d := (bounded_computable_fn.const (c := 2) (by decide)).mul real_combined_power_bound
  have e := (bounded_computable_fn.const (c := 4) (by decide)).pow (n.pow (tg.mono (by decide)))
  have f := d.mul (e.mono (by decide))
  have k := component_2.pow (h_pow_mono_2.mono (by decide))
  exact f.mul (k.mono (by decide))

theorem two_variable_exponential_bound : two_var_bound_by_exponential_10 := fun g M =>
  (sum_pair_function_identity.ack5_bound_at_level_250 (by decide) (g, M)).trans (ack_mono_left _ (by decide))

end bounded_height_framework_2.gaussian_theta_transformations
