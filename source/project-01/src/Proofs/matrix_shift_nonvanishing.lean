module
public import Proofs.theta_function_identities
public import Proofs.gaussian_theta_transformation_2
public import Proofs.gauss_sum_norm_inequality

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

theorem matrix_shift_nonvanishing {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (a : Fin g → ℝ)
    (z : Fin g → ℂ) : ∃ α β : Fin g → Fin 2,
      shifted_lattice_sum 0 τ (fun j => a j + ((α j : ℕ) : ℝ) / 2) (fun j => z j + ((β j : ℕ) : ℂ) / 2) ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  set b : Fin g → ℝ := fun j => 2 * a j with hb
  have H_product_rule : ∀ w : Fin g → ℂ,
      shifted_lattice_sum 0 τ b (fun j => 2 * z j - 3 * w j) * shifted_lattice_sum 0 τ 0 w ^ 3 = 0 := by
    intro w
    have hR := decomposition_of_gaussian_theta_transformations hτ ![b, 0, 0, 0] ![fun j => 2 * z j - 3 * w j, w, w, w]
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ α β : Fin g → Fin 2,
        product_of_terms 0 τ (shifted_real_transform ![b, 0, 0, 0] α)
          (shifted_complex_transform ![fun j => 2 * z j - 3 * w j, w, w, w] β) = 0 := by
      intro α β
      refine Finset.prod_eq_zero (Finset.mem_univ 0) ?_
      have h1 : shifted_real_transform ![b, 0, 0, 0] α 0 = fun j => a j + ((α j : ℕ) : ℝ) / 2 := by
        funext j
        simp [shifted_real_transform, hadamard_matrix_four, Fin.sum_univ_four, hb]
      have h2 : shifted_complex_transform ![fun j => 2 * z j - 3 * w j, w, w, w] β 0 =
          fun j => z j + ((β j : ℕ) : ℂ) / 2 := by
        funext j
        simp [shifted_complex_transform, hadamard_matrix_four, Fin.sum_univ_four]
        ring
      simp only [Pi.zero_apply]
      rw [h1, h2]
      exact hcon α β
    simp only [house_zero_eq_zero_house_function_and_theta_polynomials, mul_zero, Finset.sum_const_zero] at hR
    rw [product_of_terms, Fin.prod_univ_four] at hR
    rw [← hR]
    change _ = shifted_lattice_sum 0 τ b (fun j => 2 * z j - 3 * w j) * shifted_lattice_sum 0 τ 0 w *
      shifted_lattice_sum 0 τ 0 w * shifted_lattice_sum 0 τ 0 w
    ring
  obtain ⟨w₁, hw₁⟩ := nonvanishing_theta_function hτ
  set zp : Fin g → ℂ := w₁ - τ *ᵥ fun j => (b j : ℂ) with h_z_pow_eq
  have h_shifted_ne_zero : shifted_lattice_sum 0 τ b zp ≠ 0 := by
    have h := theta_function_shift_identity_gaussian_theta_transformations hτ.1 0 b zp
    rw [zero_add, h_z_pow_eq, sub_add_cancel] at h
    rw [h_z_pow_eq, h]
    exact mul_ne_zero (Complex.exp_ne_zero _) hw₁
  set w₀ : Fin g → ℂ := fun j => (2 * z j - zp j) / 3 with hw₀
  set u : Fin g → ℂ := w₁ - w₀ with hu
  set v : Fin g → ℂ := fun j => -3 * u j with ratio_le_sum_cross
  have pair_fst_arg : ∀ t : ℂ, (fun j => 2 * z j - 3 * (w₀ + t • u) j) = zp + t • v := by
    intro t
    funext j
    simp only [hw₀, ratio_le_sum_cross, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hf : AnalyticOnNhd ℂ (fun t : ℂ => shifted_lattice_sum 0 τ b (zp + t • v)) Set.univ :=
    analyticOnNhd_univ_iff_differentiable.mpr fun t =>
      (has_deriv_at_multiset_shift 0 hτ b zp v t).differentiableAt
  have hh : AnalyticOnNhd ℂ (fun t : ℂ => shifted_lattice_sum 0 τ 0 (w₀ + t • u) ^ 3) Set.univ :=
    analyticOnNhd_univ_iff_differentiable.mpr fun t =>
      ((has_deriv_at_multiset_shift 0 hτ 0 w₀ u t).differentiableAt).pow 3
  have hfh : ∀ t ∈ (Set.univ : Set ℂ),
      shifted_lattice_sum 0 τ b (zp + t • v) * shifted_lattice_sum 0 τ 0 (w₀ + t • u) ^ 3 = 0 := by
    intro t _
    rw [← pair_fst_arg t]
    exact H_product_rule _
  rcases hf.eq_zero_or_eq_zero_of_mul_eq_zero hh hfh isPreconnected_univ with h | h
  · have h0 := h 0 (Set.mem_univ _)
    rw [zero_smul, add_zero] at h0
    exact h_shifted_ne_zero h0
  · have h1 := h 1 (Set.mem_univ _)
    rw [one_smul, hu, add_sub_cancel] at h1
    exact hw₁ (pow_eq_zero_iff (by norm_num) |>.mp h1)

theorem matrix_embedding_nonvanishing {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) : ∃ σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M,
      section_satisfies_quadrant_condition σ ∧ product_theta_series_over_sigma M τ σ ≠ 0 := by
  obtain ⟨N, rfl⟩ := h4
  have hN : 0 < N := by omega
  have hex : ∀ s : derivation_rank_kernel_structure g 2, ∃ α β : Fin g → Fin 2,
      shifted_lattice_sum 0 τ (fun j => ((s.1 j : ℕ) : ℝ) / 4 + ((α j : ℕ) : ℝ) / 2)
        (fun j => ((s.2 j : ℕ) : ℂ) / 4 + ((β j : ℕ) : ℂ) / 2) ≠ 0 :=
    fun s => matrix_shift_nonvanishing hτ (fun j => ((s.1 j : ℕ) : ℝ) / 4)
      (fun j => ((s.2 j : ℕ) : ℂ) / 4)
  choose α β hαβ using hex
  have hlt : ∀ x y : Fin 2, (x : ℕ) * N + (y : ℕ) * (2 * N) < 4 * N := by
    intro x y
    have hx : (x : ℕ) ≤ 1 := by omega
    have hy : (y : ℕ) ≤ 1 := by omega
    nlinarith
  have infimum_related_value : ∀ x y : Fin 2, ((x : ℕ) * N + (y : ℕ) * (2 * N)) % (4 * N / 2) = (x : ℕ) * (4 * N / 4) := by
    intro x y
    have hx : (x : ℕ) ≤ 1 := by omega
    rw [show 4 * N / 2 = 2 * N by omega, show 4 * N / 4 = N by omega, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by nlinarith)
  have h_reduction_bound : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h_n_ne_zero_2 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨fun s => (fun j => ⟨(s.1 j : ℕ) * N + (α s j : ℕ) * (2 * N), hlt _ _⟩,
    fun j => ⟨(s.2 j : ℕ) * N + (β s j : ℕ) * (2 * N), hlt _ _⟩), fun s j => ⟨infimum_related_value _ _, infimum_related_value _ _⟩, ?_⟩
  rw [product_theta_series_over_sigma, Finset.prod_ne_zero_iff]
  intro s _
  rw [theta_series_zero_linear_term, eq_zero_gaussian_theta_transformations, rational_point_lattice_term]
  convert hαβ s using 2
  · funext j
    push_cast
    field_simp
    ring
  · funext j
    simp only [Pi.zero_apply, zero_add]
    push_cast
    field_simp
    ring

end bounded_height_framework_2.gaussian_theta_transformations
