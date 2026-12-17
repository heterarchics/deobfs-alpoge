module
public import Proofs.quadratic_field_height_bounds_4

@[expose] public section

namespace valuation_height_bounds_4.quadratic_field_height_bounds

open Module

variable {K : Type} [Field K] [NumberField K] {σ : K ≃ₐ[ℚ] K}

private theorem one_theta_linear_independent_over_Q {θ : K} (hθ : θ ≠ 0) (h_sigma_neg : σ θ = -θ) :
    LinearIndependent ℚ ![1, θ] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h₁ : (s : K) + t * θ = 0 := by simpa [Rat.smul_def] using h
  have h₂ : (s : K) + t * σ θ = 0 := by simpa using congrArg σ h₁
  rw [h_sigma_neg] at h₂
  have hs : (s : K) = 0 := by linear_combination (h₁ + h₂) / 2
  have ht : (t : K) * θ = 0 := by linear_combination (h₁ - h₂) / 2
  exact ⟨by exact_mod_cast hs, by exact_mod_cast (mul_eq_zero.1 ht).resolve_right hθ⟩

private theorem span_one_theta_eq_K (h_involution : ∀ x, σ (σ x) = x)
    (hfix : ∀ x, σ x = x → ∃ q : ℚ, x = q) {θ : K} (hθ : θ ≠ 0) (h_sigma_neg : σ θ = -θ) (y : K) :
    ∃ a b : ℚ, (a : K) + b * θ = y := by
  obtain ⟨a, ha⟩ := hfix ((y + σ y) / 2) (by
    rw [map_div₀, map_add, h_involution, map_ofNat, add_comm])
  obtain ⟨b, hb⟩ := hfix ((y - σ y) / (2 * θ)) (by
    rw [map_div₀, map_sub, map_mul, h_involution, h_sigma_neg, map_ofNat, mul_neg, div_neg, ← neg_div, neg_sub])
  refine ⟨a, b, ?_⟩
  rw [← ha, ← hb]
  field_simp
  ring

theorem involution_fixed_points_degree_two : involution_fixed_points_quadratic := by
  intro K _ _ σ h_involution hfix ⟨x, hx⟩
  have hθ : x - σ x ≠ 0 := sub_ne_zero.2 hx.symm
  have h_sigma_neg : σ (x - σ x) = -(x - σ x) := by rw [map_sub, h_involution, neg_sub]
  have homogeneous_submodule_as_span : ⊤ ≤ Submodule.span ℚ (Set.range ![1, x - σ x]) := by
    rintro y -
    rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair]
    obtain ⟨a, b, h⟩ := span_one_theta_eq_K h_involution hfix hθ h_sigma_neg y
    exact ⟨a, b, by simpa [Rat.smul_def] using h⟩
  simpa using finrank_eq_card_basis (Basis.mk (one_theta_linear_independent_over_Q hθ h_sigma_neg) homogeneous_submodule_as_span)

end valuation_height_bounds_4.quadratic_field_height_bounds
