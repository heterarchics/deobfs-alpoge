import Proofs.weighted_approximation_bounds_3
import Proofs.growth_norm_estimates
import Proofs.vanishing_order_regularization

open MvPolynomial Metric Filter Topology bounded_height_framework_2 bounded_height_framework_2.main_multivariable_approximation

namespace ideal_saturation_main_theorems
open vanishing_order_preservation

theorem main_implication_chain_to_abstract_proliferation : field_generation_and_discriminant_condition → nonvanishing_density_property → second_order_local_max_bound → vanishing_weight_divisibility → evaluation_surjectivity_property → abstract_proliferation_with_weight := by
  intro pointwise_eq_of_set_family dp s_component_2 mv_poly_zero_coeff cp E _ _ p m A τ δ₀ δ y box_power box_scalar_multiple card_le_two_pow_threshold W π B c ⟨φ₀, p0⟩ subring_of_pairs sh
  have sigma_tendsto_at_top : ∀ φ : A →ₐ[ℂ] ℂ, ∃ R, 1 ≤ R ∧ ∀ i, ‖φ (y i)‖ ≤ R := fun φ => ⟨1 + ‖fun i => φ (y i)‖, le_add_of_nonneg_right (norm_nonneg _),
    fun i => (norm_le_pi_norm (fun i => φ (y i)) i).trans (le_add_of_nonneg_left zero_le_one)⟩
  have trivial_type_class : ∀ φ, 0 ≤ W φ := fun φ => let ⟨R, a, b⟩ := sigma_tendsto_at_top φ; (subring_of_pairs φ R a b).1
  have den : ∀ g : A, g ≠ 0 → ∃ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 ∧ 0 < W φ := fun g g_at_base => by
    obtain ⟨B₀, c₀, symmetry_condition, pointwise_eq_of_set_family⟩ := pointwise_eq_of_set_family ℂ E p m A τ δ₀ δ y box_power box_scalar_multiple card_le_two_pow_threshold
    obtain ⟨R, good_pair_condition_algebraic_independence_heights_3, hR⟩ := sigma_tendsto_at_top φ₀
    obtain ⟨Φ, s, e, -⟩ := pointwise_eq_of_set_family φ₀ R good_pair_condition_algebraic_independence_heights_3 hR
    have m₀ := mem_ball_self (x := fun i => φ₀ (τ i)) (show 0 < (B₀ * R ^ c₀)⁻¹ by positivity)
    have ev := (sh _ Φ s _ m₀).1.eventually (lt_mem_nhds (show 0 < W (Φ fun i => φ₀ (τ i)) from e.symm ▸ p0))
    obtain ⟨w, hw⟩ := (((dp ℂ E p m A τ δ₀ δ y box_power box_scalar_multiple card_le_two_pow_threshold g g_at_base).2 _ Φ s _ m₀).and_eventually ev).exists
    exact ⟨Φ w, hw⟩
  have step : ∀ g₀ : A, g₀ ≠ 0 → (∃ f : A, f ≠ 0 ∧ ∀ φ : A →ₐ[ℂ] ℂ, φ f ≠ 0 → 0 < W φ) ∧ ((∀ φ : A →ₐ[ℂ] ℂ, φ g₀ ≠ 0 → 0 < W φ) →
      ∃ f g : A, g ≠ 0 ∧ ∀ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 → 0 < W φ ∧ π φ = φ f / φ g) := fun g₀ h0 => by
    obtain ⟨Z, ev, g₁, B', c', g1, h1, h2, h3, h4⟩ := cp E p m A τ δ₀ δ y box_power box_scalar_multiple card_le_two_pow_threshold g₀ h0
    obtain ⟨B'', d, -, hd⟩ := growth_bounds_and_analytic_estimates.function_growth_bounds Z.field_sum_sq_bound
    have u0 : ∀ q ∈ Z.matrix_factorization_consequence, (eval q.1 Z.field_sum_sq_bound ^ ((d + c') * c))⁻¹ ≠ 0 := fun q hq => inv_ne_zero (pow_ne_zero _ hq.2)
    have bound_card_product_function_space : ∀ U t, Z.valid_local_branch U t → ContinuousOn (fun ξ => W (ev (ξ, t ξ)) * ‖(eval ξ Z.field_sum_sq_bound ^ ((d + c') * c))⁻¹‖) U := fun U t s ξ hξ =>
      ((sh U _ (h2 U t s) ξ hξ).1.mul (and_of_pred Z.field_sum_sq_bound _ (s.2.2 ξ hξ).2).continuousAt.norm).continuousWithinAt
    obtain ⟨S, ⟨q₀, m₀, S0⟩, S1, kth_power_subalgebra_galois_action⟩ := mv_poly_zero_coeff p ((d + c') * c + c) Z (fun q => W (ev q) * ‖(eval q.1 Z.field_sum_sq_bound ^ ((d + c') * c))⁻¹‖) (fun q => π (ev q))
      (|B| * (|B''| + |B'|) ^ c)
      ⟨fun q _ => mul_nonneg (trivial_type_class _) (norm_nonneg _), by
        obtain ⟨φ, a, b⟩ := den g₁ g1
        obtain ⟨q, hq, rfl⟩ := h3 φ a
        exact ⟨q, hq, mul_pos b (norm_pos_iff.2 (u0 q hq))⟩, bound_card_product_function_space, fun ε ε0 U t s =>
        ⟨⟨(((bound_card_product_function_space U t s).sup continuousOn_const).log fun ξ _ => (lt_max_of_lt_right ε0).ne').upperSemicontinuousOn,
          fun ξ _ => ⟨Real.log ε, .of_forall fun _ => Real.log_le_log ε0 (le_max_right _ _)⟩⟩,
        fun ξ hξ ψ a b v => s_component_2 p _ ψ ξ v 0 (computable_binary_composition_computable_function_closure_5 a ξ) b
          (combined_regularization_vanishing_order (W := fun ξ => W (ev (ξ, t ξ))) (and_of_pred Z.field_sum_sq_bound _ (s.2.2 ξ hξ).2) (u0 _ (s.2.2 ξ hξ)) ε0 v fun h => ((sh U _ (h2 U t s) ξ hξ).2.2 h).2 v)⟩⟩
      (fun U t s ξ hξ w => by
        obtain ⟨C, hC⟩ := (sh U _ (h2 U t s) ξ hξ).2.1 ((mul_eq_zero.1 w).resolve_right (norm_ne_zero_iff.2 (u0 _ (s.2.2 ξ hξ))))
        exact bounded_times_continuous_vanishing (W := fun ξ => W (ev (ξ, t ξ))) (and_of_pred Z.field_sum_sq_bound _ (s.2.2 ξ hξ).2).continuousAt hC)
      fun q hq => grow_function hq.2 (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (h1 q hq).2 (hd q.1) fun R a b => (subring_of_pairs (ev q) R a b).2
    obtain ⟨f, g, -, e, pair_zero_eq_eq⟩ := h4 S
    have pair_zero_eq_eq : f ≠ 0 := fun h => S0 (pair_zero_eq_eq h q₀ m₀)
    refine ⟨⟨f * g₁, mul_ne_zero pair_zero_eq_eq g1, fun φ h => ?_⟩, fun pos => ?_⟩
    · rw [map_mul, mul_ne_zero_iff] at h
      obtain ⟨q, hq, rfl⟩ := h3 φ h.2
      refine (trivial_type_class _).lt_of_ne' fun w => h.1 ?_
      rw [e q hq, S1 q hq (mul_eq_zero_of_left w _), mul_zero]
    · obtain ⟨S', hS'⟩ := kth_power_subalgebra_galois_action (fun U t s ξ hξ => ((sh U _ (h2 U t s) ξ hξ).2.2 (pos _ (h1 _ (s.2.2 ξ hξ)).1)).1.differentiableAt.differentiableWithinAt)
        fun q hq => mul_pos (pos _ (h1 q hq).1) (norm_pos_iff.2 (u0 q hq))
      obtain ⟨f', g', g_at_base, e', -⟩ := h4 S'
      refine ⟨f' * g * g₁, g' * f * g₁, mul_ne_zero (mul_ne_zero g_at_base pair_zero_eq_eq) g1, fun φ h => ?_⟩
      obtain ⟨q, hq, rfl⟩ := h3 φ (right_ne_zero_of_mul (map_mul φ _ g₁ ▸ h))
      refine ⟨pos _ (h1 q hq).1, eq_div_of_mul_eq h ?_⟩
      simp only [map_mul, e q hq, e' q hq, hS' q hq]
      ring
  obtain ⟨f, pair_zero_eq_eq, h⟩ := (step 1 one_ne_zero).1
  exact (step f pair_zero_eq_eq).2 h

end ideal_saturation_main_theorems
