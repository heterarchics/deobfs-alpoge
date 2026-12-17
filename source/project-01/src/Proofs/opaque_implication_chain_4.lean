import Proofs.height_defect_jacobian
import Proofs.nonarchimedean_coprime_valuation
import Proofs.nonarchimedean_valuation_bounds_3
import Proofs.nonarchimedean_absval_bounds
import Proofs.nonarch_val_rat_bounds
import Proofs.hasse_derivative_taylor_identity
import Proofs.nonarchimedean_height_root
import Proofs.linear_taylor_comp
import Proofs.monic_derivative_module_height

namespace bounded_height_framework_2.field_jacobian_criterion_main
open Polynomial bounded_height_framework_2.One bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly

private theorem private_opaque_implication_chain (hU : power_series_order) (hT : hasse_deriv_sum_identity_nonarchimedean_height_main_2) (hN : comp_linear_taylor) (hP : group_one_implication)
    (hC : nonarchimedean_coprime_valuation) (h₂ : root_valuation_from_coefficients) (h₃ : derivative_valuation_condition) (hS : nonarchimedean_valuation_bounds_2) : main_implication_chain_1_field_jacobian_criterion_main := by
  intro cone_element_from_finset hSp hB L _ _ _ w d n q N ρ g x hn hg total_coeff_degree hx hx0 hsym hq h_q_in_omega_set hna hwq hN1 hρ hcong
  have step := hS hC hB hU hT hN (hP hSp cone_element_from_finset hU) h₂ h₃
  have base : monic_root_valuation_property w q N ρ 0 := by
    intro g hg hd _ _ x hx _
    rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
    exact absurd hx one_ne_zero
  have all : ∀ m ≤ d, monic_root_valuation_property w q N ρ m := by
    intro m
    induction m with
    | zero => intro _; exact base
    | succ m ih => intro hm; exact step L w q m N ρ hq (by omega) hna hwq hN1 hρ (ih (by omega))
  exact all n hn g hg total_coeff_degree (fun s hs => hsym s hs) (fun s hs h => hcong s hs h) x hx hx0

theorem unconditional_implication_chain_conclusion : main_implication_chain_1_field_jacobian_criterion_main :=
  private_opaque_implication_chain monic_root_nonzero_constant_nonarchimedean_height_main_2 hasse_deriv_sum_identity_nonarchimedean_height_main_3 taylor_instance holds_nonarchimedean_height_main nonarchimedean_coprime_valuation_result root_valuation_from_coefficients_property derivative_valuation_condition_main instance_field_jacobian_criterion_main

end bounded_height_framework_2.field_jacobian_criterion_main
