module
public import Proofs.reduction_set_span

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open NumberField IsDedekindDomain diophantine_approximation_height_bounds Module

theorem halving_descent_existence {P : ℝ → Prop} {B : ℝ} (hB : 0 < B) (h₀ : ∃ J, P J)
    (h : ∀ J, P J → B ≤ J → P (J / 2)) : ∃ J ≤ B, P J := by
  obtain ⟨J₀, hJ₀⟩ := h₀
  have key : ∀ k : ℕ, (∃ J ≤ B, P J) ∨ P (J₀ / 2 ^ k) := by
    intro k
    induction k with
    | zero => exact Or.inr (by simpa using hJ₀)
    | succ k ih =>
      rcases ih with hex | hk
      · exact Or.inl hex
      rcases le_or_gt (J₀ / 2 ^ k) B with hle | hlt
      · exact Or.inl ⟨_, hle, hk⟩
      · right
        have := h _ hk hlt.le
        rwa [div_div, ← pow_succ] at this
  obtain ⟨k, hk⟩ := exists_nat_gt (J₀ / B)
  rcases key k with hex | hP
  · exact hex
  refine ⟨_, ?_, hP⟩
  have two_pow_k_bound : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hB] at hk
  nlinarith

theorem geometric_setup_linear_recurrence_and_polynomial_bounds.generating_condition_with_local.mono {g d : ℕ} {X : geometric_setup_linear_recurrence_and_polynomial_bounds g d} {J J' : ℝ} {e : Fin (basis_count_formula g d) → X.K}
    (h : X.generating_condition_with_local J e) (left_kernel_of_one_minus_eps : J ≤ J') : X.generating_condition_with_local J' e :=
  ⟨⟨h.span_eq, h.bounded_gen_prop.mono left_kernel_of_one_minus_eps⟩, h.integral_span_eq⟩

theorem linear_bound_linear_recurrence_and_polynomial_bounds (g d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (X : geometric_setup_linear_recurrence_and_polynomial_bounds g d) (B : ℝ), 0 ≤ B →
    X.integrality_condition_matrix_quadratic_forms_3 B → ∃ e, X.generating_condition_with_local (C * (B + X.size)) e := by
  obtain ⟨group_action_orbit_separation, orbit_separation, hgen⟩ := number_field_lattice_bound d
  obtain ⟨pair_zmod_function_space, twisted_period_cond, hcomp⟩ := bounded_condition_sum_uniform (8 * g - 8) (7 * (g - 1))
  set m : ℝ := ((8 * g - 8 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  refine ⟨pair_zmod_function_space * (2 * m + 8 + group_action_orbit_separation + 1) + 1, by positivity, ?_⟩
  intro X B hB ⟨Λ, Λ', N, N', n', f, lam, f', h_poly_witness, hf, hf', hloc, hΛ, hN, hmul, is_homogeneous_2, h_norm_pos_2⟩
  have h_log_height_4 := bounded_condition_transfer hB hf hf' hΛ hN hmul is_homogeneous_2 h_norm_pos_2
  obtain ⟨N₀, hN₀, h_index_bound_5, hidx⟩ := hf.index
  obtain ⟨P, hP, h_deformation, h_local_var⟩ :=
    hgen X.F X.K X.finrank_eq _ f Λ N₀ hf.linearIndependent hf.mem hN₀ hidx
  have hsize : 1 ≤ X.size := conductor_lower_bound_one _
  have hD : 1 + Real.log |(discr X.F : ℝ)| ≤ X.size := conductor_lower_bound_discriminant _
  have nonvanishing_log_representation : Real.log N₀ ≤ B := by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast hN₀)]
    exact h_index_bound_5
  set B₁ := (2 * m + 8) * B + group_action_orbit_separation * (B + X.size)
  have linear_bound_b1 : (2 * m + 8) * B ≤ B₁ := le_add_of_nonneg_right (by nlinarith)
  have ht_pa_bound : ∀ i a, ht (P i a) ≤ B₁ := fun i a =>
    (hP i a).trans (by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log N₀ + Real.log
      |(discr X.F : ℝ)| ≤ B + X.size) orbit_separation])
  have he := hcomp X.F X.K (Fin ((d + 1) * (7 * (g - 1)))) f P B₁ (by positivity)
    (h_log_height_4.mono linear_bound_b1) ht_pa_bound
  refine ⟨fun i => ∑ a, P i a • f a, ⟨⟨h_local_var.trans hf.span_eq, he.mono ?_⟩, fun l hl => ?_⟩⟩
  · have h1 : B₁ + 1 ≤ (2 * m + 8 + group_action_orbit_separation + 1) * (B + X.size) := by
      simp only [B₁]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * m + 8) (by linarith : (0 : ℝ) ≤ X.size)]
    calc pair_zmod_function_space * (B₁ + 1) ≤ pair_zmod_function_space * ((2 * m + 8 + group_action_orbit_separation + 1) * (B + X.size)) := mul_le_mul_of_nonneg_left h1 twisted_period_cond
      _ ≤ _ := by nlinarith
  · obtain ⟨hle, hfl_result⟩ := hloc l hl
    exact unit_ball_eq_submodule_iff h_deformation hle (fun c hc h hh => (X.place l hl).valuation_module_smul_closed hc hh) hfl_result

theorem filtration_height_bounds.exponent_bound_growth_step (h : filtration_height_bounds) {g d : ℕ} (hg : 2 ≤ g) : ∃ (c : ℕ) (C : ℝ), 0 < C ∧
    ∀ X : geometric_setup_linear_recurrence_and_polynomial_bounds g d, X.coprime_to_exceptional_primes c → (∃ J e, X.generating_condition_with_local J e) → ∃ e, X.generating_condition_with_local (C * X.size) e := by
  obtain ⟨C₀, hC₀, h_u_exists_4⟩ := linear_bound_linear_recurrence_and_polynomial_bounds g d
  obtain ⟨c, ρ, hρ, hc⟩ := h g d hg (1 / (4 * C₀)) (by positivity)
  refine ⟨c, max (1 / ρ) (4 * C₀), by positivity, fun X hX ⟨J, e, he⟩ => ?_⟩
  have hsize : 1 ≤ X.size := conductor_lower_bound_one _
  obtain ⟨J', hJ', e', coroot_commutes_with_other_e⟩ := halving_descent_existence (P := fun J => ∃ e, X.generating_condition_with_local J e)
    (B := max (1 / ρ) (4 * C₀) * X.size) (by positivity) ⟨J, e, he⟩ fun J ⟨e, he⟩ left_kernel_of_one_minus_eps => by
      have h1 : 1 / ρ * X.size ≤ J := (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans left_kernel_of_one_minus_eps
      have h2 : 4 * C₀ * X.size ≤ J := (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans left_kernel_of_one_minus_eps
      have j_squared_eq_neg_one : 0 ≤ J := le_trans (by positivity) h2
      have witness_not_subset : X.size ≤ ρ * J := by
        rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hρ] at h1
        linarith
      obtain ⟨e', coroot_commutes_with_other_e⟩ := h_u_exists_4 X _ (by positivity) (hc X hX J e he witness_not_subset)
      refine ⟨e', coroot_commutes_with_other_e.mono ?_⟩
      have : C₀ * (1 / (4 * C₀) * J) = J / 4 := by field_simp
      nlinarith
  exact ⟨e', coroot_commutes_with_other_e.mono hJ'⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
