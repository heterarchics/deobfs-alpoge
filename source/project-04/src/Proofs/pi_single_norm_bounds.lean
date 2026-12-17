import Mathlib

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds.pi_single_norm_and_approximation_bounds

private lemma norm_pi_single_eq_abs (i : Fin 3) (t : ℝ) : ‖(Pi.single i t : Fin 3 → ℝ)‖ = |t| := by
  rw [← Real.norm_eq_abs]
  exact Pi.norm_single (G := fun _ : Fin 3 => ℝ) t

private lemma norm_add_pi_single_le (z : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) :
    ‖z + Pi.single i t‖ ≤ ‖z‖ + |t| := by
  rw [← norm_pi_single_eq_abs i t]
  exact norm_add_le z _

private lemma norm_sub_pi_single_le (z : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) :
    ‖z - Pi.single i t‖ ≤ ‖z‖ + |t| := by
  rw [← norm_pi_single_eq_abs i t]
  exact norm_sub_le z _

private lemma continuous_linear_map_pi_single (D : (Fin 3 → ℝ) →L[ℝ] ℝ) (i : Fin 3) (t : ℝ) :
    D (Pi.single i t) = t * D (Pi.single i 1) := by
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem approximation_error_bounds_pi_single_norm_and_approximation_bounds {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} {D : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {δ r l : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 < r) (hl : 1 ≤ l) (h_choice_5 : 1 ≤ min r 1 / 2 * l * δ)
    (lead_neq_r : 2 * (1 + c) ≤ r * l)
    (hE : ∀ z : Fin 3 → ℝ, ‖z‖ ≤ r * l →
      |v (l • x + z) - l ^ (n + 1) * v x - l ^ n * D z| ≤ δ * l ^ n * ‖z‖)
    {y : Fin 3 → ℝ} (hy : ‖y - l • x‖ ≤ 1) {h h' b' : ℝ} {b : Fin 3 → ℝ}
    (h1 : v (y - Pi.single 0 l⁻¹) ≤ h') (h2 : ∀ t, h' + t * b' ≤ v (y + Pi.single 0 t))
    (h3 : h' + c * b' ≤ h) (h4 : ∀ i t, h + t * b i ≤ v (y + Pi.single 0 (c : ℝ) + Pi.single i t)) :
    l ^ n * (c * D (Pi.single 0 1) - (1 + c) * (‖D‖ + 4) * δ) ≤
        h - l ^ (n + 1) * v x - l ^ n * D (y - l • x) ∧
      h - l ^ (n + 1) * v x - l ^ n * D (y - l • x) ≤ l ^ n * (c * D (Pi.single 0 1) + (1 + c) * δ) ∧
      ∀ i, |b i - l ^ n * D (Pi.single i 1)| ≤ l ^ n * ((2 + c + (1 + c) * (‖D‖ + 4)) * δ) := by
  set τ := min r 1 / 2 with tau_def_proof
  set e := y - l • x with euler_eval_def
  set G := ‖D‖ with h_zero
  set L := l ^ n with hessian_def
  set P := l ^ (n + 1) with h_p_def_3
  set V := v x with h_eval_2
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h_last_bound_2 : 0 < l := by linarith
  have l_pos : 0 < L := pow_pos h_last_bound_2 n
  have h_min_spec : 0 ≤ G := norm_nonneg D
  have g_nonzero_tau : 0 < τ := by
    have : 0 < min r 1 := lt_min hr one_pos
    linarith
  have imag_part_lower_bound : τ ≤ r / 2 := by
    have : min r 1 ≤ r := min_le_left r 1
    linarith
  have hτ1 : τ ≤ 1 / 2 := by
    have : min r 1 ≤ 1 := min_le_right r 1
    linarith
  set u := τ * l with hu_def
  have hu0 : 0 < u := mul_pos g_nonzero_tau h_last_bound_2
  have h_mem_weight_ge : 1 ≤ u * δ := by rw [hu_def]; linarith
  have hu1 : 1 ≤ u := by nlinarith
  have rl_ge_two : 2 ≤ r * l := by nlinarith
  have nonvanishing_on_closed_ball : u ≤ r * l / 2 := by
    rw [hu_def]
    have := mul_le_mul_of_nonneg_right imag_part_lower_bound h_last_bound_2.le
    linarith
  have h_inv_pos : 0 < l⁻¹ := inv_pos.mpr h_last_bound_2
  have h_inv_le_one : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
  have l_inv_le_delta : l⁻¹ ≤ δ := by
    have h' : l⁻¹ ≤ τ * δ := by
      rw [inv_le_iff_one_le_mul₀ h_last_bound_2]
      nlinarith
    nlinarith
  have hbound : ∀ z, |D z| ≤ G * ‖z‖ := fun z => by
    simpa [Real.norm_eq_abs] using D.le_opNorm z
  have hgi : ∀ i, |D (Pi.single i 1)| ≤ G := fun i => by
    have := hbound (Pi.single i 1)
    rwa [norm_pi_single_eq_abs, abs_one, mul_one] at this
  have independent_on_Z : |D e| ≤ G := by
    have := hbound e
    nlinarith [norm_nonneg e]
  have ideal_restriction_norm_bound : ∀ z, ‖z‖ ≤ r * l → P * V + L * D z - δ * L * ‖z‖ ≤ v (l • x + z) := fun z hz => by
    have := (abs_le.mp (hE z hz)).1
    linarith
  have entropy_upper : ∀ z, ‖z‖ ≤ r * l → v (l • x + z) ≤ P * V + L * D z + δ * L * ‖z‖ := fun z hz => by
    have := (abs_le.mp (hE z hz)).2
    linarith
  have hy' : y = l • x + e := by rw [euler_eval_def]; abel
  set degree_bound_s := D (Pi.single 0 1) with h_g_at_base_2
  have hv1 : P * V + L * D e - L * (l⁻¹ * degree_bound_s) - 2 * δ * L ≤ v (y - Pi.single 0 l⁻¹) := by
    have hz : ‖e - Pi.single 0 l⁻¹‖ ≤ 2 := by
      have := norm_sub_pi_single_le e 0 l⁻¹
      rw [abs_of_pos h_inv_pos] at this
      linarith
    have := ideal_restriction_norm_bound (e - Pi.single 0 l⁻¹) (by linarith)
    rw [map_sub, continuous_linear_map_pi_single] at this
    have existence_special_eigenvector : l • x + (e - Pi.single 0 l⁻¹) = y - Pi.single 0 l⁻¹ := by rw [hy']; abel
    rw [existence_special_eigenvector] at this
    have : δ * L * ‖e - Pi.single 0 l⁻¹‖ ≤ δ * L * 2 :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    linarith
  have global_presentation_existence_conjecture_trivial : v (y + Pi.single 0 (-u)) ≤ P * V + L * D e - L * (u * degree_bound_s) + δ * L * (1 + u) := by
    have hz : ‖e + Pi.single 0 (-u)‖ ≤ 1 + u := by
      have := norm_add_pi_single_le e 0 (-u)
      rw [abs_neg, abs_of_pos hu0] at this
      linarith
    have := entropy_upper (e + Pi.single 0 (-u)) (by linarith)
    rw [map_add, continuous_linear_map_pi_single] at this
    have existence_special_eigenvector : l • x + (e + Pi.single 0 (-u)) = y + Pi.single 0 (-u) := by rw [hy']; abel
    rw [existence_special_eigenvector] at this
    have : δ * L * ‖e + Pi.single 0 (-u)‖ ≤ δ * L * (1 + u) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    nlinarith
  have hb' : L * (degree_bound_s - (G + 4) * δ) ≤ b' := by
    have h2' := h2 (-u)
    have key : u * (L * (degree_bound_s - (G + 4) * δ)) ≤ u * b' := by
      have hg0 : l⁻¹ * degree_bound_s ≤ G := by
        have h' : l⁻¹ * degree_bound_s ≤ l⁻¹ * |degree_bound_s| := mul_le_mul_of_nonneg_left (le_abs_self degree_bound_s) h_inv_pos.le
        have h'' : l⁻¹ * |degree_bound_s| ≤ 1 * G := mul_le_mul h_inv_le_one (hgi 0) (abs_nonneg _) zero_le_one
        linarith
      have log_bound : L * (u * degree_bound_s) - L * (l⁻¹ * degree_bound_s) - δ * L * (3 + u) ≤ u * b' := by linarith
      have field_descent_to_valuation : L * (G + 3) ≤ L * ((G + 3) * (u * δ)) := by
        apply mul_le_mul_of_nonneg_left _ l_pos.le
        exact le_mul_of_one_le_right (by linarith) h_mem_weight_ge
      have h_indicator_sum : L * (l⁻¹ * degree_bound_s) ≤ L * G := mul_le_mul_of_nonneg_left hg0 l_pos.le
      have h_lower_bound_2 : δ * L ≤ 1 * L := mul_le_mul_of_nonneg_right hδ1 l_pos.le
      linarith
    exact le_of_mul_le_mul_left key hu0
  have h_phi_q_bound : L * (c * degree_bound_s - (1 + c) * (G + 4) * δ) ≤ h - P * V - L * D e := by
    have hg0 : l⁻¹ * degree_bound_s ≤ G * δ := by
      have := hgi 0
      have : l⁻¹ * degree_bound_s ≤ l⁻¹ * |degree_bound_s| := mul_le_mul_of_nonneg_left (le_abs_self degree_bound_s) h_inv_pos.le
      have : l⁻¹ * |degree_bound_s| ≤ δ * G := mul_le_mul l_inv_le_delta (hgi 0) (abs_nonneg _) hδ.le
      linarith
    have hcb : c * (L * (degree_bound_s - (G + 4) * δ)) ≤ c * b' := mul_le_mul_of_nonneg_left hb' hc0
    have : L * (l⁻¹ * degree_bound_s) ≤ L * (G * δ) := mul_le_mul_of_nonneg_left hg0 l_pos.le
    have : 0 ≤ δ * L := by positivity
    linarith
  refine ⟨h_phi_q_bound, ?_, ?_⟩
  ·
    have h_bound_63 := h4 0 0
    rw [Pi.single_zero, add_zero, zero_mul, add_zero] at h_bound_63
    have hz : ‖e + Pi.single 0 (c : ℝ)‖ ≤ 1 + c := by
      have := norm_add_pi_single_le e 0 (c : ℝ)
      rw [abs_of_nonneg hc0] at this
      linarith
    have := entropy_upper (e + Pi.single 0 (c : ℝ)) (by linarith)
    rw [map_add, continuous_linear_map_pi_single] at this
    have existence_special_eigenvector : l • x + (e + Pi.single 0 (c : ℝ)) = y + Pi.single 0 (c : ℝ) := by rw [hy']; abel
    rw [existence_special_eigenvector] at this
    have : δ * L * ‖e + Pi.single 0 (c : ℝ)‖ ≤ δ * L * (1 + c) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    linarith
  ·
    intro i
    set gi := D (Pi.single i 1) with h_gi_def
    set C1 := (1 + c) * (G + 4) with spectrum_map_comp_2
    have spectrum_map_comp_2 : 0 ≤ C1 := by positivity
    have depth_bound_hypothesis : ∀ s : ℝ, |s| = u →
        v (y + Pi.single 0 (c : ℝ) + Pi.single i s) ≤ P * V + L * D e + L * (c * degree_bound_s) + L * (s * gi)
          + δ * L * (1 + c + u) := by
      intro s hs
      have hz : ‖e + Pi.single 0 (c : ℝ) + Pi.single i s‖ ≤ 1 + c + u := by
        have h_coeff_eq_10 := norm_add_pi_single_le (e + Pi.single 0 (c : ℝ)) i s
        have h2' := norm_add_pi_single_le e 0 (c : ℝ)
        rw [abs_of_nonneg hc0] at h2'
        rw [hs] at h_coeff_eq_10
        linarith
      have := entropy_upper (e + Pi.single 0 (c : ℝ) + Pi.single i s) (by linarith)
      rw [map_add, map_add, continuous_linear_map_pi_single D 0, continuous_linear_map_pi_single D i] at this
      have existence_special_eigenvector : l • x + (e + Pi.single 0 (c : ℝ) + Pi.single i s) =
          y + Pi.single 0 (c : ℝ) + Pi.single i s := by rw [hy']; abel
      rw [existence_special_eigenvector] at this
      have : δ * L * ‖e + Pi.single 0 (c : ℝ) + Pi.single i s‖ ≤ δ * L * (1 + c + u) :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      linarith
    have det_function_exists := depth_bound_hypothesis u (abs_of_pos hu0)
    have h_weyl_neg_inv := depth_bound_hypothesis (-u) (by rw [abs_neg, abs_of_pos hu0])
    have h4_applied := h4 i u
    have h4_neg_u := h4 i (-u)
    have bound_monotone_exponent : u * (b i - L * gi) ≤ L * δ * (1 + c + C1 + u) := by linarith
    have hdn : -(L * δ * (1 + c + C1 + u)) ≤ u * (b i - L * gi) := by linarith
    have hfin : L * δ * (1 + c + C1 + u) ≤ u * (L * ((2 + c + C1) * δ)) := by
      have h' : (1 + c + C1) * 1 ≤ (1 + c + C1) * u := mul_le_mul_of_nonneg_left hu1 (by positivity)
      have nonneg_product_4 : 0 ≤ L * δ := by positivity
      have := mul_le_mul_of_nonneg_left h' nonneg_product_4
      linarith
    rw [abs_le]
    constructor
    · have : u * (-(L * ((2 + c + C1) * δ))) ≤ u * (b i - L * gi) := by linarith
      exact le_of_mul_le_mul_left this hu0
    · exact le_of_mul_le_mul_left (by linarith) hu0

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds.pi_single_norm_and_approximation_bounds
