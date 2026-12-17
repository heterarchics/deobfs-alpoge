module
public import Proofs.integral_element_height_bound

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework
open entropy_decomposition_determinant NumberField

theorem cubic_lower_bound_on_function (d : ℕ) : 4 * ((d : ℝ) + 1) ^ 3 ≤ (cubic_degree_bound_bounded_height_framework d : ℝ) := by
  unfold cubic_degree_bound_bounded_height_framework
  push_cast
  have : 0 ≤ ((d : ℝ) + 1) ^ 3 := by positivity
  linarith

theorem linear_lower_bound_on_function (d : ℕ) : 2 * ((d : ℝ) + 1) ≤ (cubic_degree_bound_bounded_height_framework d : ℝ) := by
  unfold cubic_degree_bound_bounded_height_framework
  push_cast
  have h1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h2 : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 3 := le_self_pow₀ h1 (by norm_num)
  linarith

theorem chain_of_propositions_holds : chain_of_propositions_bounded_height_framework := by
  intro h_denom_clearing hMin padic_lie_hyp h_cond_3 F _ _ d hd
  have hX : 0 ≤ minkowski_bound_base F := zero_le_one.trans (discriminant_lower_bound_number_field F)
  obtain ⟨θ, total_coeff_degree, hθ⟩ := h_denom_clearing F d hd
  obtain ⟨f, h_nat_degree_bound_3, hfd, bounded_integral_power_and_root, hind, h_min_bound⟩ := hMin F d θ hd total_coeff_degree hθ
  obtain ⟨Δ, kernel_nonzero, h_bezout, h_last_intro_3, hypothesis_name⟩ := padic_lie_hyp F d θ f hd h_nat_degree_bound_3 hfd bounded_integral_power_and_root hind hθ
  choose c hc using hypothesis_name
  have huniq : ∀ v w : Fin d → ℤ,
      ∑ a : Fin d, v a • θ ^ (a : ℕ) = ∑ a : Fin d, w a • θ ^ (a : ℕ) → v = w := by
    intro v w h
    have h0 : ∑ a : Fin d, (v - w) a • θ ^ (a : ℕ) = 0 := by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self]
    funext a
    have := Fintype.linearIndependent_iff.1 hind (v - w) h0 a
    simpa [sub_eq_zero] using this
  have bound_add_diophantine_approximation_bounds_7 : ∀ x y : 𝓞 F, c (x + y) = c x + c y := by
    intro x y
    apply huniq
    rw [← hc (x + y)]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [← hc x, ← hc y, mul_add]
  let co : 𝓞 F →+ (Fin d → ℤ) := AddMonoidHom.mk' c bound_add_diophantine_approximation_bounds_7
  have co_intertwining : ∀ x, co x = c x := fun _ => rfl
  refine ⟨θ, f, Δ, co, ?_⟩
  exact
    { rank := hd
      monic := h_nat_degree_bound_3
      nat_degree_eq_3 := hfd
      root := bounded_integral_power_and_root
      indep := hind
      bezout_identity_for_norm_derivative := h_bezout
      ne := kernel_nonzero
      negation_vector_bound_5 := le_trans h_last_intro_3 (mul_le_mul_of_nonneg_right (cubic_lower_bound_on_function d) hX)
      coeff_negation_bound := h_min_bound
      hθ := le_trans hθ (mul_le_mul_of_nonneg_right (linear_lower_bound_on_function d) hX)
      coord := fun x => by rw [co_intertwining]; exact hc x
      w_negation_bound := fun x a => by
        rw [co_intertwining]
        exact h_cond_3 F d θ f Δ hd h_nat_degree_bound_3 hfd bounded_integral_power_and_root hind hθ kernel_nonzero h_last_intro_3 x (c x) (hc x) a }

end bounded_height_framework
