import Proofs.derivation_valuation_bound_2
import Proofs.derivation_pow_subgroup

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.transcendence_degree_vanishing
open Submodule Set injective_reindex_bounded_degree
theorem derivation_filter_condition_holds : derivation_approximation_framework.def_derivation_filter_condition := by
  intro Ω R _ _ _ _ M x θ theta_nonvanishing_teichmuller_lift_congruence x1 top τ _ δ V ρ hδ fg
  have o : 1 ∈ card_product_bound_T Ω x := subset_span x1
  obtain ⟨c, d, d0, d1, h⟩ := construct_submodule_family x rfl o top theta_nonvanishing_teichmuller_lift_congruence δ hδ fg
  refine ⟨3 * c * ρ, d ^ (3 * (ρ - 0)), pow_ne_zero _ d0, fun l => ⟨fun i => (card_product_bound_T Ω x ^ (3 * c * i)).map (LinearMap.mulLeft Ω (θ ^ l * d ^ (3 * (ρ - i)))), ?_, ?_, 1, one_le_I1 o _, mul_one _⟩⟩
  · rintro i hi v ratio_le_sum_cross _ ⟨u, hu, rfl⟩
    have e1 : 3 * (ρ - i) = 3 * (ρ - (i + 1)) + 3 := by omega
    have := h l (3 * (ρ - (i + 1))) (3 * c * i) v ratio_le_sum_cross u hu
    rw [← e1, ← Nat.mul_succ] at this
    exact this
  · rintro i hi _ ⟨u, hu, rfl⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    have := Submodule.mul_mem_mul (mem_span_singleton_self (R := Ω) (θ ^ l)) (equiv_fin_to_finsupp o (mul_mem_pow_subgroup (pm d1 (3 * (i + t - i))) hu) (j := 3 * c * (i + t)) (by rw [Nat.add_sub_cancel_left]; exact le_of_eq (by ring)))
    rw [← mul_assoc] at this
    exact this
end derivation_approximation_framework.transcendence_degree_vanishing
