import Mathlib
import Proofs.abc_approximation_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.A

open Complex Metric

noncomputable section

def monotonicity_in_parameters_abc_approximation_bounds : Prop :=
  ∀ (μ μ' : ℕ) (κ κ' ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ),
    rank_bound_inequality μ κ ρ f ζ → μ ≤ μ' → κ ≤ κ' → rank_bound_inequality μ' κ' ρ f ζ

theorem monotonicity_in_parameters_holds : monotonicity_in_parameters_abc_approximation_bounds := by
  intro μ μ' κ κ' ρ f ζ h hμ hκ
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := h
  refine ⟨h1.trans hκ, hd, l, hl.trans hμ, ha, fun t ht => ?_⟩
  have hρ : 0 ≤ ρ := le_trans dist_nonneg (mem_closedBall.1 ht)
  calc ‖f t‖ ≤ κ * ‖complex_adjoint_map l f ζ‖ * ρ ^ l := hb t ht
    _ ≤ κ' * ‖complex_adjoint_map l f ζ‖ * ρ ^ l := by gcongr

theorem kappa_at_least_one_abc_approximation_bounds {μ : ℕ} {κ ρ : ℝ} {f : ℂ → ℂ} {ζ : ℂ} (h : rank_bound_inequality μ κ ρ f ζ) : 1 ≤ κ := h.1

def weighted_sum_evaluation {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (i : Fin (δ + 1)) (q : ℂ) :
    ℂ :=
  ∑ j, w i j * g j q

def iterated_weighted_evaluation {N δ : ℕ} (K : ℕ) (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) :
    Fin (K + 1) → Fin (δ + 1) → ℂ :=
  fun k i => complex_adjoint_map (k : ℕ) (weighted_sum_evaluation g w i) 0

def weighted_sum_expansion_abc_approximation_bounds {δ K : ℕ} (e : Fin (K + 1) → Fin (δ + 1) → ℂ) (u : ℂ) : ℂ :=
  ∑ k : Fin (K + 1), ∑ i : Fin (δ + 1), e k i * u ^ (i : ℕ) * e_anticommutation ((k : ℂ) * u)

def approximation_via_transformed_coefficients {N δ : ℕ} (K : ℕ) (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) : ℂ :=
  weighted_sum_expansion_abc_approximation_bounds (iterated_weighted_evaluation K g w) u

def main_approximation_bound_statement : Prop :=
  ∀ (N δ : ℕ) (g : Fin N → ℂ → ℂ), (∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) →
    ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w : Fin (δ + 1) → Fin N → ℂ,
      (∀ u : ℂ, ‖e_anticommutation u‖ ≤ 1 / 4 →
        ‖weighted_polynomial_sum_abc_approximation_bounds g w u - approximation_via_transformed_coefficients K g w u‖ ≤
          C * ‖iterated_weighted_evaluation K g w‖ * ‖e_anticommutation u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ) ∧
      ((∃ u ∈ upper_half_plane_abc_analytic_foundation, weighted_polynomial_sum_abc_approximation_bounds g w u ≠ 0) → iterated_weighted_evaluation K g w ≠ 0)

theorem expansion_decomposition {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) :
    weighted_polynomial_sum_abc_approximation_bounds g w u = ∑ i : Fin (δ + 1), u ^ (i : ℕ) * weighted_sum_evaluation g w i (e_anticommutation u) := rfl

theorem exp_mul_power_law (k : ℕ) (u : ℂ) : e_anticommutation ((k : ℂ) * u) = e_anticommutation u ^ k := by
  unfold e_anticommutation
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem transform_zero_coefficients_gives_zero {N δ : ℕ} (K : ℕ) (g : Fin N → ℂ → ℂ) :
    iterated_weighted_evaluation K g (0 : Fin (δ + 1) → Fin N → ℂ) = 0 := by
  funext k i
  have h0 : weighted_sum_evaluation g (0 : Fin (δ + 1) → Fin N → ℂ) i = 0 := by
    funext q
    simp [weighted_sum_evaluation]
  simp only [iterated_weighted_evaluation, h0, complex_adjoint_map, Pi.zero_apply]
  rw [iteratedDeriv_eq_iteratedFDeriv]
  simp

theorem transform_nonzero_base_case :
    iterated_weighted_evaluation 0 (fun _ : Fin 1 => fun _ : ℂ => (1 : ℂ)) (fun _ _ => (1 : ℂ)) ≠ (0 : Fin 1 → Fin 1 → ℂ) := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  simp [iterated_weighted_evaluation, weighted_sum_evaluation, complex_adjoint_map] at h0

end

end abc_analytic_foundation.A
