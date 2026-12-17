module

public import Proofs.weighted_ratio_integral_bounds
public import Proofs.essential_variation_bounds

@[expose] public section

namespace spectral_character_approximation.bump_function_integral_bounds

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem multiple_integral_factorization {φ : G → ℕ → ℕ → ℕ → ℝ} {η β ε T Δ c1 γ : ℝ} {ψ : G → ℂ} {m R : ℕ}
    (hm : 4 ≤ m) (hΔ : Δ = 1 / (m : ℝ)) (hη : 0 < η) (h_vanishing : η ≤ β) (h_beta_in_span : β ≤ 1 / (4 * m))
    (hRT : (R : ℝ) * Δ ≤ T) :
    group_indexed_weighted_sum η φ (fun i : G × Fin R => i.1) (fun i : G × Fin R => step_count_bound_bump_function_integral_bounds ε T Δ i.2) (fun i : G × Fin R => finset_grid_indices η β ((i.2 : ℕ) * Δ) Δ) (fun (i : G × Fin R) (s : ℕ) => ratio_of_integrals φ η β ε T Δ γ ψ i.1 i.2 * scaling_constant ε T Δ c1 * Real.exp ((s : ℝ) * η / 2)) =
      fun τ u => scaling_constant ε T Δ c1 * exponentially_weighted_function (summed_weighted_ratio φ η β ε T Δ γ ψ R) τ u := by
  classical
  funext τ u
  have hfl : ∀ r : ℕ, ∀ s ∈ finset_grid_indices η β ((r : ℝ) * Δ) Δ, ⌊(s : ℝ) * η⌋₊ = ⌊(r : ℝ) * Δ⌋₊ := by
    intro r s hs
    unfold finset_grid_indices at hs
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hs
    rw [hΔ] at h1 h2 ⊢
    refine floor_eq_at_grid_point (by omega) h1 ?_
    have : (0 : ℝ) ≤ β := by linarith
    nlinarith
  have he : ∀ u : ℝ, Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := fun u => by
    rw [← Real.exp_add]; simp
  calc group_indexed_weighted_sum η φ (fun i : G × Fin R => i.1) (fun i : G × Fin R => step_count_bound_bump_function_integral_bounds ε T Δ i.2) (fun i : G × Fin R => finset_grid_indices η β ((i.2 : ℕ) * Δ) Δ) (fun (i : G × Fin R) (s : ℕ) => ratio_of_integrals φ η β ε T Δ γ ψ i.1 i.2 * scaling_constant ε T Δ c1 * Real.exp ((s : ℝ) * η / 2)) τ u
      = ∑ r : Fin R, ∑ s ∈ finset_grid_indices η β (((r : ℕ) : ℝ) * Δ) Δ,
          ratio_of_integrals φ η β ε T Δ γ ψ τ r * scaling_constant ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
            stepped_function_value η (φ τ ⌊(s : ℝ) * η⌋₊ (step_count_bound_bump_function_integral_bounds ε T Δ r)) s u := by
        unfold group_indexed_weighted_sum
        rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single τ]
        · simp
        · intro τ' _ h
          simp [h]
        · simp
    _ = ∑ r ∈ Finset.range R, ∑ s ∈ finset_grid_indices η β ((r : ℝ) * Δ) Δ,
          ratio_of_integrals φ η β ε T Δ γ ψ τ r * scaling_constant ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
            stepped_function_value η (φ τ ⌊(s : ℝ) * η⌋₊ (step_count_bound_bump_function_integral_bounds ε T Δ r)) s u :=
        Fin.sum_univ_eq_sum_range (fun r : ℕ => ∑ s ∈ finset_grid_indices η β ((r : ℝ) * Δ) Δ,
          ratio_of_integrals φ η β ε T Δ γ ψ τ r * scaling_constant ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
            stepped_function_value η (φ τ ⌊(s : ℝ) * η⌋₊ (step_count_bound_bump_function_integral_bounds ε T Δ r)) s u) R
    _ = ∑ r ∈ Finset.range R, scaling_constant ε T Δ c1 * (Real.exp (u / 2) *
          (ratio_of_integrals φ η β ε T Δ γ ψ τ r * weight_function_composition φ η β ε T Δ τ r u)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        unfold weight_function_composition weighted_exp_sum_over_grid phi_eval_at_threshold
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [hfl r s hs]
        calc _ = ratio_of_integrals φ η β ε T Δ γ ψ τ r * scaling_constant ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
              stepped_function_value η (φ τ ⌊(r : ℝ) * Δ⌋₊ (step_count_bound_bump_function_integral_bounds ε T Δ r)) s u *
                (Real.exp (u / 2) * Real.exp (-(u / 2))) := by rw [he, mul_one]
          _ = _ := by ring
    _ = scaling_constant ε T Δ c1 * exponentially_weighted_function (summed_weighted_ratio φ η β ε T Δ γ ψ R) τ u := by
        unfold exponentially_weighted_function summed_weighted_ratio
        rw [Finset.mul_sum, Finset.mul_sum]

end spectral_character_approximation.bump_function_integral_bounds
