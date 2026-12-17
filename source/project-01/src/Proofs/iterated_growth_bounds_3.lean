import Proofs.iterate_bound_estimates
import Proofs.height_bound_roth_theorem
import Proofs.weighted_homogeneous_euler
import Proofs.algebraic_independence_lift_bounds
import Proofs.height_bound_lift_frames
import Proofs.injective_rename_bounds
import Proofs.poly_coeff_height_bounds
import Proofs.iterate_transcendence_main
import Proofs.monotone_degree_height

namespace bounded_height_framework_2.recursive_bound_theorems.tower_growth_iteration_bounds
open bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.height_bound_framework_2 bounded_height_framework_2.recursive_bound_theorems.approximation_condition_weighted_triple_approximation

theorem growth_condition_monotone_ackermann_iterate_bounds_3 {e e' : ℕ → ℕ} (h : height_bound_multivariable e e) (le : ∀ g, e g ≤ e' g) : height_bound_multivariable e' e' :=
  fun g σ ν _ _ _ _ ρ h₁ h₂ F _ _ h₃ x v h₄ => (h g σ ν ρ h₁ h₂ F h₃ x v h₄).imp
    (fun ⟨H, h₀, hB, hH⟩ => ⟨H, h₀, ⟨hB.1.trans (le g), hB.2.trans (Nat.pow_le_pow_right two_pos (le g))⟩, hH⟩)
    fun k a b ha hb => (k a b ha hb).trans (add_le_add le_rfl (Nat.cast_le.2 (le g)))

theorem iterate_bound_ackermann_iterate_bounds_3 {K : ℕ → ℕ} (h : good_basis_data K) (g : ℕ) : V.height_bound_roth_theorem.error_schedule_g g ≤ K^[99 ^ 1] g :=
  have a : 10 ^ 8 * (g + 1) ^ 3 ≤ K^[5] g := h.valuation_mul_mono (h.up ((by norm_num : 10 ^ 8 ≤ 10 ^ 9).trans (h.billion_le_triple_iterate g))
    (by omega)) (h.two_pow_q_le_C (h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.iterate_G_ge_b 2 g) (iterate_ge_thousand h (by omega) le_rfl))
      (iterate_ge_thousand h (by omega) (by omega)))
  h.up (h.two_pow_le_V_pow (h.two_pow_le_V_pow (h.two_pow_le_V_pow (h.two_pow_le_V_pow (h.two_pow_le_V_pow a))))) (by omega)

theorem tower_growth_bound_iteration {K : ℕ → ℕ} (h : good_basis_data K) : weighted_family.multivariate_height_bound_height_bounds_transfer K^[99 ^ 2] :=
  weighted_family.lift_implies_property_b_height_bounds_transfer_2 _ _ (h.lift_from_iterate_dominates 1 fun _ => le_rfl) (lift_preserves_height_bound_algebraic_independence_bounding_3 _ _ (h.lift_from_iterate_dominates 0 fun _ => le_rfl))
    (growth_condition_monotone_ackermann_iterate_bounds_3 V.height_bound_roth_theorem.is_height_bound_conjectures_and_lattice_reduction_2.1 (iterate_bound_ackermann_iterate_bounds_3 h))

theorem gauss_norm {K : ℕ → ℕ} (h : good_basis_data K) : shift_difference_property (iterated_99_composition K) :=
  diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds.mono_implies diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds.monotonicity_of_height_bound V.height_bound_system.vanishing_on_nonbranch_image _ _
    (h.lift_from_iterate_dominates 2 fun b => h.pow_99_iterate_bounded_by_f_omega (by norm_num) b) (tower_growth_bound_iteration h)
    (height_bound_implication_chain.lift_implication_chain_step_three _ _ (h.lift_from_iterate_dominates 1 fun _ => le_rfl))
    (height_bound_implication_chain.implication_chain_step_four _ _ (h.lift_from_iterate_dominates 1 fun _ => le_rfl))

end bounded_height_framework_2.recursive_bound_theorems.tower_growth_iteration_bounds
