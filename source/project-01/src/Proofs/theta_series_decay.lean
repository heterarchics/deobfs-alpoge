module
public import Proofs.gaussian_weighted_polynomial
public import Proofs.gauss_sum_norm_inequality

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private theorem discrete_sum_equals_continuous_integral (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g M) :
    theta_series_zero_linear_term M τ c = shifted_lattice_sum 0 τ (fun j => ((c.1 j : ℕ) : ℝ) / M)
      fun j => ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  rw [theta_series_zero_linear_term, eq_zero_gaussian_theta_transformations, rational_point_lattice_term]
  congr 1
  funext j
  simp

private theorem fractional_part_lower_bound_gaussian_theta_transformations_2 {M' x : ℕ} (hM' : 0 < M') (hx : x % (2 * M') = M') (n : ℤ) :
    1 / 4 ≤ |(n : ℝ) + (x : ℝ) / ((4 * M' : ℕ) : ℝ)| := by
  obtain ⟨q, rfl⟩ : ∃ q, x = 2 * M' * q + M' :=
    ⟨x / (2 * M'), by have := Nat.div_add_mod x (2 * M'); omega⟩
  have hM : (0 : ℝ) < M' := by exact_mod_cast hM'
  have key : (n : ℝ) + ((2 * M' * q + M' : ℕ) : ℝ) / ((4 * M' : ℕ) : ℝ) =
      ((4 * n + 2 * q + 1 : ℤ) : ℝ) / 4 := by
    push_cast
    field_simp
    ring
  have h1 : (1 : ℤ) ≤ |4 * n + 2 * (q : ℤ) + 1| := Int.one_le_abs (by omega)
  have h2 : (1 : ℝ) ≤ |((4 * n + 2 * q + 1 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast h1
  rw [key, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

theorem uniform_boundedness_of_discrete_sum (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), positive_definite_imaginary_bound c τ → ‖theta_series_zero_linear_term M τ‖ ≤ C := by
  obtain ⟨C, hC⟩ := uniform_bound_complex_gaussian (0 : Multiset (Fin g)) hc
  refine ⟨max C 0, fun M τ hτ => (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun x => ?_⟩
  rw [discrete_sum_equals_continuous_integral]
  exact (hC τ hτ _ _).trans (le_max_left _ _)

theorem exponential_decay_estimate (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C c' : ℝ, 0 < c' ∧ ∀ M : ℕ, 0 < M → 4 ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, positive_definite_imaginary_bound c τ →
      ∀ σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M, section_satisfies_quadrant_condition σ →
        ‖product_theta_series_over_sigma M τ σ‖ ≤ C * Real.exp (-c' * trace_imaginary τ) := by
  obtain ⟨C₀, hC₀⟩ := uniform_boundedness_of_discrete_sum g hc
  obtain ⟨C₁, c', hc', hC₁⟩ := matrix_norm_exponential_decay_bound g hc
  set K := max C₀ 1
  refine ⟨C₁ * K ^ Fintype.card (derivation_rank_kernel_structure g 2), c', hc', fun M hM log_height_division_bound τ hτ σ hσ => ?_⟩
  obtain ⟨M', rfl⟩ := log_height_division_bound
  have hM' : 0 < M' := by omega
  set s₀ : derivation_rank_kernel_structure g 2 := (fun _ => 1, fun _ => 0)
  have h₀ : ‖theta_series_zero_linear_term (4 * M') τ (σ s₀)‖ ≤ C₁ * Real.exp (-c' * trace_imaginary τ) := by
    rw [discrete_sum_equals_continuous_integral]
    refine hC₁ τ hτ _ _ fun j n => ?_
    have h := (hσ s₀ j).1
    rw [show ((s₀.1 j : Fin 2) : ℕ) = 1 from rfl, show 4 * M' / 2 = 2 * M' by omega,
      show 4 * M' / 4 = M' by omega, one_mul] at h
    exact fractional_part_lower_bound_gaussian_theta_transformations_2 hM' h n
  have h₁ : ∀ s, ‖theta_series_zero_linear_term (4 * M') τ (σ s)‖ ≤ K := fun s =>
    ((norm_le_pi_norm (theta_series_zero_linear_term (4 * M') τ) (σ s)).trans (hC₀ _ τ hτ)).trans (le_max_left _ _)
  have h_prod_bound : ∏ s ∈ Finset.univ.erase s₀, ‖theta_series_zero_linear_term (4 * M') τ (σ s)‖ ≤
      K ^ Fintype.card (derivation_rank_kernel_structure g 2) :=
    calc _ ≤ ∏ _s ∈ Finset.univ.erase s₀, K :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ => h₁ s
      _ = K ^ (Finset.univ.erase s₀).card := Finset.prod_const K
      _ ≤ K ^ Fintype.card (derivation_rank_kernel_structure g 2) :=
          pow_le_pow_right₀ (le_max_right _ _) (Finset.card_erase_le.trans_eq Finset.card_univ)
  rw [product_theta_series_over_sigma, norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
  calc _ ≤ C₁ * Real.exp (-c' * trace_imaginary τ) * K ^ Fintype.card (derivation_rank_kernel_structure g 2) :=
        mul_le_mul h₀ h_prod_bound (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans h₀)
    _ = _ := by ring

end bounded_height_framework_2.gaussian_theta_transformations
