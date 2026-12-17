module
public import Proofs.rational_adjoin_wronskian
public import Proofs.gaussian_weighted_polynomial

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

private theorem polynomial_bound_monotone_constants {c C C' : ℝ} {D D' : ℕ} {F : localized_ring_gaussian_theta_transformations g}
    (h : ∀ x : invertible_matrix_opens g, positive_definite_imaginary_bound c (matrix_from_extended_function x.1) → ‖F.1 x‖ ≤ C * (1 + ‖x.1 none‖) ^ D)
    (hC : C ≤ C') (hC' : 0 ≤ C') (hD : D ≤ D') :
    ∀ x : invertible_matrix_opens g, positive_definite_imaginary_bound c (matrix_from_extended_function x.1) → ‖F.1 x‖ ≤ C' * (1 + ‖x.1 none‖) ^ D' := by
  intro x hx
  have h1 : (1 : ℝ) ≤ 1 + ‖x.1 none‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hp : (0 : ℝ) ≤ (1 + ‖x.1 none‖) ^ D := by positivity
  calc ‖F.1 x‖ ≤ C * (1 + ‖x.1 none‖) ^ D := h x hx
    _ ≤ C' * (1 + ‖x.1 none‖) ^ D := mul_le_mul_of_nonneg_right hC hp
    _ ≤ C' * (1 + ‖x.1 none‖) ^ D' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hD) hC'

private theorem algebra_map_rational_eval (r : ℚ) (x : invertible_matrix_opens g) :
    (algebraMap ℚ (localized_ring_gaussian_theta_transformations g) r).1 x = (r : ℂ) := by
  have h : algebraMap ℚ (localized_ring_gaussian_theta_transformations g) = (algebraMap ℂ (localized_ring_gaussian_theta_transformations g)).comp (algebraMap ℚ ℂ) :=
    RingHom.ext_rat _ _
  rw [h]
  rfl

private theorem eval_multiset_construction (s : Multiset (Fin g)) (M : ℕ) (c : derivation_rank_kernel_structure g M) (x : invertible_matrix_opens g) :
    (matrix_function_in_ring s M c).1 x = shifted_lattice_sum s (matrix_from_extended_function x.1) (fun j => ((c.1 j : ℕ) : ℝ) / M)
      fun j => ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  show rational_point_lattice_term s M (matrix_from_extended_function x.1) 0 c = _
  unfold rational_point_lattice_term
  congr 1
  funext j
  push_cast
  simp

theorem polynomial_growth_bound_exists {M : ℕ} {F : localized_ring_gaussian_theta_transformations g} (hF : F ∈ rational_adjoin_subalgebra g M) {c : ℝ}
    (hc : 0 < c) : ∃ (C : ℝ) (D : ℕ), ∀ x : invertible_matrix_opens g, positive_definite_imaginary_bound c (matrix_from_extended_function x.1) →
      ‖F.1 x‖ ≤ C * (1 + ‖x.1 none‖) ^ D := by
  unfold rational_adjoin_subalgebra at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    rcases hF with rfl | rfl | ⟨p, rfl⟩
    · refine ⟨‖root_of_unity_exponential M‖, 0, fun x _ => ?_⟩
      have h : (algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (root_of_unity_exponential M)).1 x = root_of_unity_exponential M := rfl
      rw [h, pow_zero, mul_one]
    · refine ⟨1, 1, fun x _ => ?_⟩
      have h : (scalar_at_none g).1 x = x.1 none := rfl
      rw [h, pow_one, one_mul]
      linarith
    · obtain ⟨C, hC⟩ := uniform_bound_complex_gaussian p.1 hc
      refine ⟨C, 0, fun x hx => ?_⟩
      rw [eval_multiset_construction, pow_zero, mul_one]
      exact hC _ hx _ _
  | algebraMap r =>
    refine ⟨‖(r : ℂ)‖, 0, fun x _ => ?_⟩
    rw [algebra_map_rational_eval, pow_zero, mul_one]
  | add F G _ _ hF hG =>
    obtain ⟨C₁, D₁, h₁⟩ := hF
    obtain ⟨C₂, D₂, h₂⟩ := hG
    have h₁' := polynomial_bound_monotone_constants h₁ (le_max_left C₁ 0) (le_max_right C₁ 0) (le_max_left D₁ D₂)
    have h₂' := polynomial_bound_monotone_constants h₂ (le_max_left C₂ 0) (le_max_right C₂ 0) (le_max_right D₁ D₂)
    refine ⟨max C₁ 0 + max C₂ 0, max D₁ D₂, fun x hx => ?_⟩
    have h : (F + G).1 x = F.1 x + G.1 x := rfl
    rw [h, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₁' x hx) (h₂' x hx))
  | mul F G _ _ hF hG =>
    obtain ⟨C₁, D₁, h₁⟩ := hF
    obtain ⟨C₂, D₂, h₂⟩ := hG
    refine ⟨C₁ * C₂, D₁ + D₂, fun x hx => ?_⟩
    have h : (F * G).1 x = F.1 x * G.1 x := rfl
    rw [h, norm_mul, pow_add]
    calc ‖F.1 x‖ * ‖G.1 x‖ ≤ (C₁ * (1 + ‖x.1 none‖) ^ D₁) * (C₂ * (1 + ‖x.1 none‖) ^ D₂) :=
          mul_le_mul (h₁ x hx) (h₂ x hx) (norm_nonneg _) ((norm_nonneg _).trans (h₁ x hx))
      _ = C₁ * C₂ * ((1 + ‖x.1 none‖) ^ D₁ * (1 + ‖x.1 none‖) ^ D₂) := by ring

end bounded_height_framework_2.gaussian_theta_transformations
