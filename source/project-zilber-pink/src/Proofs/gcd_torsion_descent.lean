import Proofs.growth_bound_predicates_2
import Proofs.bounded_existence_chains
import Proofs.approximation_valuation_bounds

set_option autoImplicit false
set_option synthInstance.maxSize 99999
set_option synthInstance.maxHeartbeats 200000
set_option pp.maxSteps 200
noncomputable section
namespace fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.is_vanishing_on_set
open matrix_quadratic_form_bounds.N
variable [Sc]
theorem gcd_succ_eq_9999 (g : ℕ) : shift_le_x (theta_function_properties_trace_identities_and_valuation_bounds g) (theta_function_properties_trace_identities_and_valuation_bounds (truncated_composition_in_kernel g)) 9999 := by unfold truncated_composition_in_kernel; infer_instance
theorem gcd_variant_eq_1 (g : ℕ) : shift_le_x (theta_function_properties_trace_identities_and_valuation_bounds g) (theta_function_properties_trace_identities_and_valuation_bounds (approximation_growth_bounds.tag_of g)) (tower_10_pow_100 1) := by
  have b : shift_le_x (theta_function_properties_trace_identities_and_valuation_bounds g) (theta_function_properties_trace_identities_and_valuation_bounds (g + 99)) 99 := inferInstance
  have : shift_le_x (theta_function_properties_trace_identities_and_valuation_bounds g) (theta_function_properties_trace_identities_and_valuation_bounds (ack 5 (g + 99))) 100 := ⟨fun R s => (ack_le_ack (by omega) (b.le R s)).trans ((Sc.le _).trans_eq (shift_add_growth_bound_predicates 1 99 R).symm)⟩
  unfold approximation_growth_bounds.tag_of
  generalize ack 5 (g + 99) = x at this
  infer_instance
theorem gcd_pair_eq_1 (g n : ℕ) : shift_le_x ((theta_function_properties_trace_identities_and_valuation_bounds g).tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds n)) (theta_function_properties_trace_identities_and_valuation_bounds (product_bound_gn g n)) (tower_10_pow_100 1) := by
  have r := gcd_succ_eq_9999 g
  unfold product_bound_gn composite_bound_g_siegel_theta_bound factorial_bound_siegel_theta_bound height_lower_approx auxiliary_bound_g_squared auxiliary_bound_gn auxiliary_bound_n
  generalize truncated_composition_in_kernel g = x at r
  infer_instance
theorem truncated_composition_in_kernel (h : reduction_main_conjunction) : self_referential_property := fun g => .up (.intro (1 / matrix_quadratic_form_bounds.N.truncated_composition_in_kernel g : ℝ) (b := ⟨fun R s => show |(1 / (matrix_quadratic_form_bounds.N.truncated_composition_in_kernel g : ℝ))⁻¹| ≤ _ by
  rw [one_div, inv_inv, Nat.abs_cast]; exact Nat.cast_le.2 ((gcd_succ_eq_9999 g).le R s)⟩)
    ⟨one_div_pos.2 (Nat.cast_pos.2 (positivity_siegel_theta_bound_2 g)), fun τ m => ((h g).1 τ m).imp fun _ => (h g).2 _⟩)
theorem lift_to_extended_index (h : divisibility_and_base_condition) : divisibility_base_property := fun g c c0 => by
  have n0 : 0 < ⌈c⁻¹⌉₊ := Nat.ceil_pos.2 (inv_pos.2 c0)
  have l : (1 : ℝ) / ⌈c⁻¹⌉₊ ≤ c := (one_div _).trans_le (inv_le_of_inv_le₀ c0 (Nat.le_ceil _))
  refine .intro (product_bound_gn g ⌈c⁻¹⌉₊) (b := ⟨fun R s => (gcd_pair_eq_1 g _).le R ⟨s.1, Nat.ceil_le.2 ((le_abs_self _).trans s.2)⟩⟩) ⟨positivity_siegel_theta_bound_4 _ _, fun M m d => ?_⟩
  obtain ⟨a, b, -⟩ := h g _ M n0 m d
  exact ⟨a, _, { b with decay := b.decay.imp fun _ => .imp fun _ => .imp_right fun k τ r => k τ ⟨r.1, fun i => l.trans (r.2.1 i),
    fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (r.2.2.1 i j), fun v => (mul_le_mul_of_nonneg_right l
      (Finset.sum_nonneg fun i _ => mul_nonneg (c0.le.trans (r.2.1 i)) (sq_nonneg _))).trans (r.2.2.2.1 v), r.2.2.2.2⟩ }⟩
variable (h : approximation_valuation_bounds.divisibility_property_approximation_valuation_bounds_2)
include h
theorem existence_of_torus_fourier_theta_series : self_referential_minimal_divisor := fun g => .intro _ (b := gcd_variant_eq_1 g) ⟨Nat.factorial_pos _, fun M m d => (h g M m d).1.p_adic_main_theorem⟩
theorem compatible_structure_canonical_family : self_referential_minimal_divisor_alt := fun g => .intro _ (b := gcd_variant_eq_1 g) ⟨Nat.factorial_pos _, fun M m d => ⟨_, (h g M m d).1.compatible_structure_canonical_family⟩⟩
theorem ht : number_theoretic_transfer := fun g => .intro _ (b := gcd_variant_eq_1 g) ⟨Nat.factorial_pos _, fun M m d => .up (j := 90) (.intro (approximation_growth_bounds.E 90 M)
  (b := ⟨fun _ s => (fast_growing_bounds_algebraic.H.E_one_le_A_one 90 M).trans ((infl_bound_via_A 90 M).trans (tower_index_monotone le_rfl s.2))⟩) (h g M m d).2)⟩
end fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.is_vanishing_on_set
