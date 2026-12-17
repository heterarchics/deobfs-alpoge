module

public import Proofs.weighted_grid_sum_defs
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace spectral_character_approximation.bump_function_integral_bounds.weighted_sum_exponential_bounds

open MeasureTheory

namespace stepped_function_measurability

theorem measurable_approximation_function (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) : Measurable (stepped_function_value η ψ s) := by
  unfold stepped_function_value
  refine Measurable.ite (measurableSet_Ici : MeasurableSet (Set.Ici ((s : ℝ) * η))) ?_
    measurable_const
  exact (measurable_from_nat (f := ψ)).comp
    (Nat.measurable_floor.comp ((measurable_id.sub_const ((s : ℝ) * η)).div_const η))

theorem kernel_function_nonneg {ψ : ℕ → ℝ} (psi_zero_eq : ∀ k, 0 ≤ ψ k) (η : ℝ) (s : ℕ) (u : ℝ) :
    0 ≤ stepped_function_value η ψ s u := by
  unfold stepped_function_value
  split_ifs
  · exact psi_zero_eq _
  · exact le_rfl

end stepped_function_measurability

theorem bump_function_properties_weighted_sum_exponential_bounds {η β a Δ : ℝ} (hη : 0 < η) (h_vanishing : η ≤ β) (h_beta_le_delta : 4 * β ≤ Δ)
    (hΔ : Δ ≤ 1) (ha : 0 ≤ a) {ψ : ℕ → ℝ} (psi_zero_eq : ∀ k, 0 ≤ ψ k)
    (h_vanish_3 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) :
    Measurable (weighted_exp_sum_over_grid η β a Δ ψ) ∧
      (∀ u, 0 ≤ weighted_exp_sum_over_grid η β a Δ ψ u ∧ weighted_exp_sum_over_grid η β a Δ ψ u ≤ partial_sum_up_to_beta η β ψ) ∧
      (∀ u, u ∉ Set.Ico a (a + Δ) → weighted_exp_sum_over_grid η β a Δ ψ u = 0) := by
  refine ⟨?_, fun u => ⟨?_, ?_⟩, fun u hu => ?_⟩
  · unfold weighted_exp_sum_over_grid
    exact (Real.measurable_exp.comp (measurable_id.div_const 2).neg).mul
      (Finset.measurable_sum _ fun s _ =>
        measurable_const.mul (stepped_function_measurability.measurable_approximation_function η ψ s))
  · unfold weighted_exp_sum_over_grid
    exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun s _ =>
      mul_nonneg (Real.exp_pos _).le (stepped_function_measurability.kernel_function_nonneg psi_zero_eq η s u))
  · have log_height_bound : ∀ s ∈ finset_grid_indices η β a Δ,
        Real.exp (-(u / 2)) * (Real.exp ((s : ℝ) * η / 2) * stepped_function_value η ψ s u) ≤
          if (s : ℝ) * η ≤ u then ψ (⌊u / η⌋₊ - s) else 0 := by
      intro s _
      unfold stepped_function_value
      split_ifs with h
      · have hk : ⌊(u - (s : ℝ) * η) / η⌋₊ = ⌊u / η⌋₊ - s := by
          rw [sub_div, mul_div_cancel_right₀ _ hη.ne', Nat.floor_sub_natCast]
        rw [hk, ← mul_assoc, ← Real.exp_add]
        have he : Real.exp (-(u / 2) + (s : ℝ) * η / 2) ≤ 1 :=
          Real.exp_le_one_iff.2 (by linarith)
        exact mul_le_of_le_one_left (psi_zero_eq _) he
      · simp
    calc weighted_exp_sum_over_grid η β a Δ ψ u
        = ∑ s ∈ finset_grid_indices η β a Δ,
            Real.exp (-(u / 2)) * (Real.exp ((s : ℝ) * η / 2) * stepped_function_value η ψ s u) := by
          unfold weighted_exp_sum_over_grid
          rw [Finset.mul_sum]
      _ ≤ ∑ s ∈ finset_grid_indices η β a Δ, if (s : ℝ) * η ≤ u then ψ (⌊u / η⌋₊ - s) else 0 :=
          Finset.sum_le_sum log_height_bound
      _ = ∑ s ∈ (finset_grid_indices η β a Δ).filter (fun s : ℕ => (s : ℝ) * η ≤ u), ψ (⌊u / η⌋₊ - s) :=
          (Finset.sum_filter _ _).symm
      _ = ∑ k ∈ ((finset_grid_indices η β a Δ).filter (fun s : ℕ => (s : ℝ) * η ≤ u)).image
            (fun s : ℕ => ⌊u / η⌋₊ - s), ψ k := by
          rw [Finset.sum_image]
          intro x hx y hy hxy
          have hx' := (Finset.mem_filter.1 hx).2
          have hy' := (Finset.mem_filter.1 hy).2
          have hxn : x ≤ ⌊u / η⌋₊ := Nat.le_floor ((le_div_iff₀ hη).2 hx')
          have h_y_pow_ne_zero : y ≤ ⌊u / η⌋₊ := Nat.le_floor ((le_div_iff₀ hη).2 hy')
          simp only at hxy
          omega
      _ ≤ partial_sum_up_to_beta η β ψ := by
          unfold partial_sum_up_to_beta
          rw [← Finset.sum_filter_of_ne (p := fun k => k < ⌊β / η⌋₊ + 1) ?_]
          · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => psi_zero_eq k
            intro k hk
            exact Finset.mem_range.2 (Finset.mem_filter.1 hk).2
          · intro k _ hk
            by_contra hlt
            apply hk
            apply h_vanish_3
            have h1 : β / η < k := lt_of_lt_of_le (Nat.lt_floor_add_one _)
              (by exact_mod_cast not_lt.1 hlt)
            have h2 : β < k * η := (div_lt_iff₀ hη).1 h1
            nlinarith
  · unfold weighted_exp_sum_over_grid
    rw [Finset.sum_eq_zero, mul_zero]
    intro s hs
    simp only [finset_grid_indices, Finset.mem_filter] at hs
    obtain ⟨-, hs1, pfaffian_as_determinant_of_submatrix⟩ := hs
    rw [Set.mem_Ico, not_and_or, not_le, not_lt] at hu
    unfold stepped_function_value
    split_ifs with h
    · rcases hu with hu | hu
      · linarith
      · have hfl := Nat.lt_floor_add_one ((u - (s : ℝ) * η) / η)
        have h3 : u - (s : ℝ) * η < ((⌊(u - (s : ℝ) * η) / η⌋₊ : ℝ) + 1) * η :=
          (div_lt_iff₀ hη).1 hfl
        rw [h_vanish_3 _ (by linarith), mul_zero]
    · rw [mul_zero]

end spectral_character_approximation.bump_function_integral_bounds.weighted_sum_exponential_bounds
