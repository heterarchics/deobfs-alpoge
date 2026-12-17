module
public import Proofs.theta_function_lattice_sum

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

def triangular_number_gaussian_theta_transformations (g : ℕ) : ℕ := g * (g + 1) / 2

def bound_expression (g : ℕ) : ℕ := 2 * (g + 1) ^ 2 * 4 ^ g * ((2 + 2 * g ^ 2 * 2 ^ g) ^ g + 1)

def factorial_bound_gaussian_theta_transformations (g : ℕ) : ℕ := 2 * (triangular_number_gaussian_theta_transformations g + 1).factorial * (triangular_number_gaussian_theta_transformations g + 1) * 2 ^ (triangular_number_gaussian_theta_transformations g + 1)

def discriminant_bound_gaussian_theta_transformations_3 (g D : ℕ) : ℕ := 1 + 4 * g * D ^ 2 + 48 * 3 ^ (g + 16 * g * D ^ 2) * D ^ 6 * factorial_bound_gaussian_theta_transformations g

def dual_bound_is_twice_factorial_bound_times_expression (g : ℕ) : ℕ := 2 * discriminant_bound_gaussian_theta_transformations_3 g (bound_expression g)

def approximation_error_bound_gaussian_theta_transformations_4 (g : ℕ) (c δ : ℝ) (M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, positive_definite_imaginary_bound c τ →
    ∀ (v : Fin g → ℤ), (∀ j, |v j| ≤ 1) → ∀ s : Multiset (Fin g), s.card ≤ 2 →
      ‖scaled_lattice_sum s M τ (fun j => (v j : ℝ) / M) 0 -
          multiset_product_of_reals s (fun j => (v j : ℝ) / M) * theta_term_theta_series_summability_2 τ 0 fun j => (v j : ℝ) / M‖ ≤
        δ / M ^ 2 * ‖theta_term_theta_series_summability_2 τ 0 fun j => (v j : ℝ) / M‖

def norm_lower_bound_gaussian_theta_transformations (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, positive_definite_imaginary_bound c τ →
    ∀ (u b : Fin g → ℝ), (∀ j, |(M : ℝ) * u j| ≤ 1) →
      ‖theta_term_theta_series_summability_2 τ 0 u‖ / 2 ≤ ‖scaled_lattice_sum 0 M τ u fun j => (b j : ℂ)‖

def combined_approximation_property_gaussian_theta_transformations (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∀ g' ≤ g, approximation_error_bound_gaussian_theta_transformations_4 g' c (1 / factorial_bound_gaussian_theta_transformations g') M ∧ norm_lower_bound_gaussian_theta_transformations g' c M

theorem positive_definite_imaginary_bound.prop_antitone_in_c {g : ℕ} {c c' : ℝ} (h : c' ≤ c) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : positive_definite_imaginary_bound c τ) :
    positive_definite_imaginary_bound c' τ := by
  obtain ⟨hS, hq, hd, ho⟩ := hτ
  refine ⟨hS, fun x => ?_, fun j => h.trans (hd j), fun i j => ?_⟩
  · have h0 : 0 ≤ ∑ j, (τ j j).im * x j ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg hS.2.diag_pos.le (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right h h0).trans (hq x)
  · exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (ho i j)

theorem approximation_error_bound_gaussian_theta_transformations_4.mono {g M : ℕ} {c δ δ' : ℝ} (h : approximation_error_bound_gaussian_theta_transformations_4 g c δ M) (hδ : δ ≤ δ') :
    approximation_error_bound_gaussian_theta_transformations_4 g c δ' M := by
  intro τ hτ v fatou_component s hs
  refine (h τ hτ v fatou_component s hs).trans ?_
  gcongr

theorem combined_approximation_property_gaussian_theta_transformations.mono {g g' M : ℕ} {c c' : ℝ} (h : combined_approximation_property_gaussian_theta_transformations g c M) (hg : g' ≤ g) (hc : c ≤ c') :
    combined_approximation_property_gaussian_theta_transformations g' c' M := by
  intro g'' h_in_radical
  obtain ⟨h₁, h₂⟩ := h g'' (h_in_radical.trans hg)
  exact ⟨fun τ hτ => h₁ τ (positive_definite_imaginary_bound.prop_antitone_in_c hc hτ), fun τ hτ => h₂ τ (positive_definite_imaginary_bound.prop_antitone_in_c hc hτ)⟩

theorem factorial_bound_at_least_two (g : ℕ) : 2 ≤ factorial_bound_gaussian_theta_transformations g := by
  unfold factorial_bound_gaussian_theta_transformations
  have h₁ := (triangular_number_gaussian_theta_transformations g + 1).factorial_pos
  have h₂ : 0 < 2 ^ (triangular_number_gaussian_theta_transformations g + 1) := by positivity
  have h₃ : 0 < triangular_number_gaussian_theta_transformations g + 1 := Nat.succ_pos _
  calc 2 = 2 * 1 * 1 * 1 := by norm_num
    _ ≤ _ := by gcongr <;> omega

theorem option_card_eq_succ_gaussian_theta_transformations (g : ℕ) : Fintype.card (Option (upper_triangle_indices g)) = triangular_number_gaussian_theta_transformations g + 1 := by
  rw [Fintype.card_option, triangular_number_gaussian_theta_transformations, ← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card,
    Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

theorem bound_expression_is_positive (g : ℕ) : 0 < bound_expression g := by
  unfold bound_expression
  positivity

theorem opaque_quantity_monotone_in_g {g g' : ℕ} (h : g' ≤ g) : bound_expression g' ≤ bound_expression g := by
  unfold bound_expression
  have hb : 2 + 2 * g' ^ 2 * 2 ^ g' ≤ 2 + 2 * g ^ 2 * 2 ^ g := by
    have := Nat.pow_le_pow_right (show 2 > 0 by norm_num) h
    gcongr
  have hp : (2 + 2 * g' ^ 2 * 2 ^ g') ^ g' ≤ (2 + 2 * g ^ 2 * 2 ^ g) ^ g :=
    (Nat.pow_le_pow_left hb g').trans (Nat.pow_le_pow_right (by positivity) h)
  have h4 := Nat.pow_le_pow_right (show 4 > 0 by norm_num) h
  gcongr

theorem opaque_count_monotone_in_g {g g' : ℕ} (h : g' ≤ g) : factorial_bound_gaussian_theta_transformations g' ≤ factorial_bound_gaussian_theta_transformations g := by
  have hs : triangular_number_gaussian_theta_transformations g' + 1 ≤ triangular_number_gaussian_theta_transformations g + 1 :=
    Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))) 1
  unfold factorial_bound_gaussian_theta_transformations
  have h₁ := Nat.factorial_le hs
  have h₂ := Nat.pow_le_pow_right (show 2 > 0 by norm_num) hs
  gcongr

end bounded_height_framework.gaussian_theta_transformations
