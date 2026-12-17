import Proofs.complexity_bound_estimates
import Proofs.tower_function_monotonicity

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open diophantine_approximation_height_bounds NumberField Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_roth_theorem bounded_height_framework.height_bound_counting_lift bounded_height_framework.height_bound_valuation_framework complexity_error_bound_estimates

namespace parametric_bound_transfer
variable {S C N E E' : ℕ → ℕ} {T : ℕ → ℕ → ℕ}

theorem bound_on_scaled_expression {T S C l A E d : ℕ} {L ℓ : ℝ} (hT : 1 ≤ T) (hA : S ≤ A) (hE : S * (C + l + 3) * T ≤ E)
    (hd : 1 ≤ d) (hL : 0 ≤ L) (hℓ : ℓ ≤ l + 1) : (S : ℝ) * ((L + T) / d + ℓ + 1) ≤ A * (L / d) + E := by
  have h₁ : S * (T + l + 2) ≤ E := by
    have : T + l + 2 ≤ (C + l + 3) * T := by nlinarith
    exact ((Nat.mul_le_mul_left S this).trans_eq (mul_assoc _ _ _).symm).trans hE
  have h₂ : (S : ℝ) * (T + l + 2) ≤ E := by exact_mod_cast h₁
  have h₃ : (T : ℝ) / d ≤ T := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hd)
  have h₄ : (S : ℝ) * (L / d) ≤ A * (L / d) := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hA) (by positivity)
  have h₅ : (S : ℝ) * (T / d + ℓ + 1) ≤ S * (T + l + 2) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  rw [add_div]
  linarith

theorem main_bound_via_parametric (hT : ∀ g d, 1 ≤ T g d) (hS : ∀ g, 4 * g + 2 ≤ S g)
    (hE : ∀ g d, S g * (C g + Nat.log 2 (N g) + 3) * T g d ≤ E (g + d))
    (h : height_bound_with_linear_coefficient (fun _ P m f => ∀ i, valuation_ring_condition_height_bound_valuation_framework P m 0 (f i)) S (fun g d => T g d + C g) fun g d L =>
      S g * ((L + T g d) / d + Real.log (N g) + 1)) : height_bound_valuation_framework.counting_bound_ratio_form E := by
  intro g P T' m f hF hQ hI F _ _ y hy
  have hA : S g ≤ E g := S_le_E (hT g 0) (hE g 0)
  refine (h g P T' m f hF hQ hI F y hy).imp (bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor.eval_vanishes_monotone
    (B_plus_C_le_E (hT g _) (by have := hS g; omega) (hE g _))) fun hH => hH.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hA) (derivation_vanishing_height_bounds.pair_quadratic_form_nonneg P y)
  · exact bound_on_scaled_expression (hT g _) hA (hE g _) Module.finrank_pos (derivation_vanishing_height_bounds.log_discriminant_nonneg_lift_growth_bounds F)
      (real_log_le_nat_log2_plus_one _)

theorem monotone_error_bound_transfer (mono : Monotone E) (hE : ∀ g, E ((g + 2) ^ 2) ≤ E' g)
    (h : main_error_bound_statement_transcendence_degree_height_bounds (fun g => shifted_bound_function_algebraic_independence_bounding E ((g + 2) ^ 2)) fun g d L =>
      E ((g + 2) ^ 2) * (L / d) + E ((g + 2) ^ 2 + d)) :
    main_error_bound_statement_transcendence_degree_height_bounds (shifted_bound_function_algebraic_independence_bounding E') fun g d L => E' g * (L / d) + E' (g + d) := by
  have le : ∀ g d, E ((g + 2) ^ 2 + d) ≤ E' (g + d) := fun g d =>
    (mono (by nlinarith [Nat.zero_le (g * d), Nat.zero_le (d * d)])).trans (hE (g + d))
  intro g k _ _ θ V b hb n m T f w t h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy F _ _ _ x hx hxb
  exact (h g k θ V b hb n m T f h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy F x hx hxb).imp (bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor.eval_vanishes_monotone (le g _))
    fun hH => hH.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hE g))
      (div_nonneg (derivation_vanishing_height_bounds.log_discriminant_nonneg_lift_growth_bounds F) (Nat.cast_nonneg _))) (Nat.cast_le.2 (le g _)))

end parametric_bound_transfer

theorem namespace_assembly_transcendence_degree_height_bounds_3 : transcendence_degree_height_bounds.parametric_bound_transfer := by
  intro hT
  have hB : ∀ a β, 1 ≤ error_schedule_ab a β := fun a β => by unfold error_schedule_ab; exact functor_object_lower_bound _ (by norm_num)
  have mono : Monotone functor_natural_number_computation := fun a b hab => by
    unfold functor_natural_number_computation
    exact tower_function_monotonicity.tower_monotone_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hab) 2))
  unfold error_bound_conclusion_a_transcendence_degree_height_bounds_3 error_bound_conclusion_b_transcendence_degree_height_bounds_3 error_bound_with_additive_error_transcendence_degree_height_bounds_3
  dsimp only
  exact ⟨invariant_2 (S := fun g => size (depth g)) (C := fun g => size (fiber_card g + 1)) (N := fun g => positive_bound g)
      (T := fun g d => error_schedule_ab (g + 1 + d) (size_bound_transcendence_degree_height_bounds g)) (fun _ _ => hB _ _) (fun g => (hT g 0).2.2.1)
      fun g d => (hT g d).2.1,
    parametric_bound_transfer.main_bound_via_parametric (S := fun g => size (depth g)) (C := fun g => size (fiber_card g + 1)) (N := fun g => positive_bound g)
      (T := fun g d => error_schedule_ab (g + 1 + d) (size_bound_transcendence_degree_height_bounds g)) (fun _ _ => hB _ _) (fun g => (hT g 0).2.2.1)
      fun g d => (hT g d).2.1,
    parametric_bound_transfer.monotone_error_bound_transfer mono fun g => (hT g 0).2.2.2⟩

end bounded_height_framework.transcendence_degree_height_bounds
