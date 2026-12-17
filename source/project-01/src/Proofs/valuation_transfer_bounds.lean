import Proofs.parametrization_bound_framework
import Proofs.valuation_integrality_bounds
set_option autoImplicit false

namespace parametrization_bound_main_framework.substitution
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness
open hilbert_function_degree_bounds
theorem le_T_two_pow (g : ℕ) : mollified_bound g ≤ T 20 g :=
  have a : ∀ {j}, Le j (T 0 g) g := Le.le_of_le_R (shifted_iterate_le_self 0 g)
  T_inequality_via_sum_indices 9 0 (Le.mul (Le.mul Le.le_of_le_default (Le.mul (Le.mul a a) (Le.add a Le.le_of_le_default))) (Le.add (Le.pow (Le.add a Le.le_of_le_default) a) Le.le_of_le_default))
theorem isomorphic_extension_criterion : adjoin_transfer_property_parametrization_bound_main_framework := fun _ _ _ _ _ _ _ _ _ _ g _ _ f s a m ⟨_, p0, p1, p2⟩ => by
  obtain ⟨Q, q0, -, -, ev_negation_identity, existence_of_z_v_t_pi⟩ := lead p0 p1 p2
  obtain ⟨q, r1, r2, real_inequality_convexity⟩ := index_type_constructor f.1 (Nat.le_of_add_left_le f.2.1) f.2.2 s (Polynomial.leadingCoeff_ne_zero.2 q0) (ev_negation_identity.trans (Nat.le_mul_self g))
  obtain ⟨p, t1, t2⟩ := real_inequality_convexity a m (mul_comm a _ ▸ (existence_of_z_v_t_pi.up (Nat.le_mul_self g)).gt_implies_trivial_gt)
  exact ⟨p, q, t1.trans (le_T_two_pow g), r1.trans (le_T_two_pow g), r2, t2⟩
theorem algebraic_elements_are_base : auxiliary_adjoin_property := fun _ _ _ _ _ _ _ _ _ _ cr _ _ g l _ _ f f' u => by
  obtain ⟨Δ, d0, d1, d2⟩ := den ((Fintype.card_fin l).ge.trans (Nat.le_of_add_left_le f'.2.1)) f'.2.2
  obtain ⟨q, r1, r2, real_inequality_convexity⟩ := index_type_constructor f.1 (Nat.le_of_add_left_le f.2.1) f.2.2 u d0 d1
  exact ⟨q, T_monotone_in_both_args (r1.trans (le_T_two_pow g)), r2, fun γ m e e0 h => (real_inequality_convexity γ m (derivation_valuation_integrality f.1 cr.dual ((map_ne_zero_iff _ f.1).2 d0) (bounded_valuation_growth.map_aeval_2 d1) d2 e0 h)).imp
    fun _ p => ⟨T_monotone_in_both_args (p.1.trans (le_T_two_pow g)), p.2⟩⟩
end parametrization_bound_main_framework.substitution
