module
public import Proofs.length_bound_composition
public import Mathlib.Computability.Ackermann

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.height_discriminant_degree_bounds

open NumberField Module

theorem complexity_class_upward_closed {C C' : ℕ → ℕ → ℕ → ℕ} (h : height_bound_with_density C)
    (hC : ∀ g n d, C g n d ≤ C' g n d) : height_bound_with_density C' := by
  intro g n d K _ A hd hg every_mv_polynomial_is_bounded S hS m hm
  refine (h g n d K A hd hg every_mv_polynomial_is_bounded S hS m hm).trans (EReal.coe_le_coe_iff.mpr ?_)
  have : (C g n d : ℝ) ≤ C' g n d := by exact_mod_cast hC g n d
  linarith

def shifted_ackermann (r x : ℕ) : ℕ := ack r (x + 5)

def bounded_growth_prop : Prop :=
  ∀ (r : ℕ) (M₁ : ℕ → ℕ → ℕ) (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (L₁ L₂ R : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ)
    (b : ℕ → ℕ → ℝ), r ≤ 26 → (∀ g n, M₁ g n ≤ shifted_ackermann r (g + n)) →
    (∀ g n M d, C₁ g n M d ≤ shifted_ackermann r (g + n + M + d)) → (∀ g, L₁ g ≤ shifted_ackermann r g) →
    (∀ g, L₂ g ≤ shifted_ackermann r g) → (∀ g, R g ≤ shifted_ackermann r g) →
    (∀ g M, N g M ≤ shifted_ackermann r (g + M)) → (∀ g M, δ g M ≤ shifted_ackermann r (g + M)) →
    (∀ g M, 1 ≤ b g M * shifted_ackermann r (g + M)) → ∀ g n d,
      explicit_height_constant_height_discriminant_degree_bounds (fun g n => M₁ g n * ((L₁ g * L₂ g * R g) * (L₁ g * L₂ g * R g)))
        (fun g n M d => C₁ g n M d + ⌈counting_error_term N δ b g M d⌉₊) explicit_degree_bound_height_discriminant_degree_bounds
        discriminant_error_term g n d ≤ ack 40 (g + n + d + 5)

theorem bounded_growth_main_theorem (hA : bounded_growth_prop) {r : ℕ} {M₁ : ℕ → ℕ → ℕ}
    {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L₁ L₂ R : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (hθ : height_bound_with_constants M₁ C₁) (hP : level_function_existence L₁ N) (hT : good_sequence_condition_height_discriminant_degree_bounds L₂ δ b)
    (hR : ∀ g, 0 < R g) (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → range_membership_from_ae_constancy g M hM)
    (hD : degree_bound_with_explicit_formula) (hb : theta_ratio_linear_combination_property) (hgen : homogeneous_rational_function_property_gaussian_theta_transformations_2)
    (homog_vanishing : dense_preimage_property) (hr : r ≤ 26) (h_ackermann_bound_3 : ∀ g n, M₁ g n ≤ shifted_ackermann r (g + n))
    (ackermann_bound : ∀ g n M d, C₁ g n M d ≤ shifted_ackermann r (g + n + M + d))
    (l1_le_ackermann : ∀ g, L₁ g ≤ shifted_ackermann r g) (h_l2_bound : ∀ g, L₂ g ≤ shifted_ackermann r g)
    (h_block_diag_support : ∀ g, R g ≤ shifted_ackermann r g) (bN : ∀ g M, N g M ≤ shifted_ackermann r (g + M))
    (delta_ratio_valuation_bound : ∀ g M, δ g M ≤ shifted_ackermann r (g + M)) (tower_function_growth_tower_construction : ∀ g M, 1 ≤ b g M * shifted_ackermann r (g + M)) :
    height_bound_with_density fun g n d => ack 40 (g + n + d + 5) :=
  complexity_class_upward_closed (main_composition_triple_product hθ hP hT hR hC hD hb hgen homog_vanishing)
    (hA r M₁ C₁ L₁ L₂ R N δ b hr h_ackermann_bound_3 ackermann_bound l1_le_ackermann h_l2_bound h_block_diag_support bN delta_ratio_valuation_bound tower_function_growth_tower_construction)

end bounded_height_framework.gaussian_theta_transformations.height_discriminant_degree_bounds
