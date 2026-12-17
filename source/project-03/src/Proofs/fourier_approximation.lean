import Proofs.poisson_summation_quadratic_forms
import Proofs.theta_function_lattice_bound

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {M : ℕ}

private theorem lower_bound_on_M (hM : def_factorial_power_bound g ≤ M) : 5 ≤ M := by
  have h₁ : 2 ^ 4 ≤ 2 ^ (g + 4) := Nat.pow_le_pow_right two_pos (Nat.le_add_left 4 g)
  have h₂ := Nat.factorial_pos (g + 2)
  unfold def_factorial_power_bound at hM
  nlinarith

private theorem exp_times_polynomial_lt_one (hM : def_factorial_power_bound g ≤ M) : Real.exp (-((g + 2) * M)) * (6 * M ^ 2) < 1 := by
  have m : (5 : ℝ) ≤ M := by exact_mod_cast lower_bound_on_M hM
  have h₁ := Real.pow_div_factorial_le_exp (2 * M : ℝ) (by positivity) 3
  have h₂ : Real.exp (2 * M) ≤ Real.exp ((g + 2) * M) :=
    Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _), mul_one]
  norm_num [Nat.factorial] at h₁
  nlinarith [mul_pos (show (0 : ℝ) < M ^ 2 by positivity) (show (0 : ℝ) < 2 * M - 9 by linarith)]

private theorem exp_lt_half (hM : def_factorial_power_bound g ≤ M) : Real.exp (-((g + 2) * M)) < 1 / 2 := by
  have m : (5 : ℝ) ≤ M := by exact_mod_cast lower_bound_on_M hM
  have := exp_times_polynomial_lt_one hM
  nlinarith [Real.exp_pos (-((g + 2 : ℝ) * M)), mul_self_nonneg (M - 5 : ℝ),
    mul_pos (Real.exp_pos (-((g + 2 : ℝ) * M))) (show (0 : ℝ) < 6 * M ^ 2 - 2 by nlinarith)]

private theorem symm_weight_one_identity (h : Ω.IsSymm) (a : V (Fin g)) : (power_sum_x Ω a fun _ => 1) = gaussian_lattice_product Ω a :=
  (as_matrix_quadratic_forms a none).symm.trans (theta_at_none_equals_base h a)

private theorem witt_polynomial_data.fourier_approximation_bound (h : witt_polynomial_data Ω) (hM : def_factorial_power_bound g ≤ M) {p : (Fin g → ℝ) → ℂ} (hp : exp_growth_bound_matrix_quadratic_forms p)
    {c : ℂ} (k : ∀ b : connected_decomposition_group_action (Fin g) M, power_sum_x Ω (scaled_base_point b) p = c * power_sum_x Ω (scaled_base_point b) fun _ => 1) {m : Fin g → ℤ}
    (hm : ∀ i, |m i| ≤ 2) : ‖p (fun i => m i / M) - c‖ ≤ Real.exp (-((g + 2) * M)) * (1 + ‖c‖) := by
  have transfer_integral_closure := lower_bound_on_M hM
  have m0 : (0 : ℝ) < M := by positivity [show 0 < M by omega]
  obtain ⟨u, -, hu⟩ := matrix_coefficient_decomposition_matrix_quadratic_forms (N := M) (by omega) (0 : V (Fin g)) m
  have one : exp_growth_bound_matrix_quadratic_forms fun _ : Fin g → ℝ => 1 := option_elim_has_property none
  have e₁ := hu Ω _ p h.gen_set_at_j hp
  have e₂ := hu Ω _ _ h.gen_set_at_j one
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at e₁ e₂
  have boolean_component_weight (i) : |(m i : ℝ) / M| ≤ 2 / M := by
    rw [abs_div, abs_of_pos m0]
    gcongr
    exact_mod_cast hm i
  have b₁ := h.truncated_theta_approximates_polynomial_times_theta hM boolean_component_weight hp 0
  have b₂ := h.truncated_theta_approximates_polynomial_times_theta hM boolean_component_weight one 0
  have e : theta_series_sum_matrix_quadratic_forms M Ω 0 (fun i => m i / M) p = c * theta_series_sum_matrix_quadratic_forms M Ω 0 (fun i => m i / M) fun _ => 1 := by
    rw [← e₁, ← e₂, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [k, mul_left_comm]
  have quaternion_complex_linear_matrix : 0 < ‖gaussian_kernel Ω 0 fun i => m i / M‖ := norm_pos_iff.2 (complex_exp_ne_zero_complex_exponential_fundamentals _)
  rw [e] at b₁
  generalize theta_series_sum_matrix_quadratic_forms M Ω 0 (fun i => m i / M) (fun _ => 1) = S at b₁ b₂
  generalize (gaussian_kernel Ω 0 fun i => m i / M) = G at b₁ b₂ quaternion_complex_linear_matrix
  refine le_of_mul_le_mul_right ?_ quaternion_complex_linear_matrix
  calc _ = ‖c * (S - 1 * G) - (c * S - p (fun i => m i / M) * G)‖ := by
        rw [← norm_mul]
        congr 1
        ring
    _ ≤ ‖c‖ * (Real.exp (-((g + 2) * M)) * ‖G‖) + Real.exp (-((g + 2) * M)) * ‖G‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ b₁)
        rw [norm_mul]
        gcongr
    _ = _ := by ring

private theorem witt_polynomial_data.norm_product_lt_one (h : witt_polynomial_data Ω) (hM : def_factorial_power_bound g ≤ M) {D : Matrix (Fin g) (Fin g) ℂ}
    (hD : D.IsSymm) (d : ∀ i j, ‖D i j‖ ≤ 1) {c : ℂ} (k : ∀ b : connected_decomposition_group_action (Fin g) M,
      power_sum_x Ω (scaled_base_point b) (fun x => embed_real_to_complex_complex_exponential_fundamentals x ⬝ᵥ D *ᵥ embed_real_to_complex_complex_exponential_fundamentals x) = c * power_sum_x Ω (scaled_base_point b) fun _ => 1) (i j : Fin g) : ‖D i j‖ < 1 := by
  have m0 : (0 : ℝ) < M := by positivity [show 0 < M by have := lower_bound_on_M hM; omega]
  have hδ := exp_lt_half hM
  have h_delta_prime_bound := exp_times_polynomial_lt_one hM
  have δ0 := Real.exp_pos (-((g + 2 : ℝ) * M))
  have key := fun m => h.fourier_approximation_bound hM (bounded_matrix_quadratic_form_matrix_quadratic_forms_2 d) k (m := m)
  generalize Real.exp (-((g + 2 : ℝ) * M)) = δ at hδ h_delta_prime_bound δ0 key
  have c0 : ‖c‖ ≤ δ * (1 + ‖c‖) := by simpa [embed_real_to_complex_complex_exponential_fundamentals, dotProduct] using key 0 (by simp)
  have c1 : ‖c‖ ≤ 1 := by nlinarith [norm_nonneg c]
  have bound (m : Fin g → ℤ) (hm : ∀ i, |m i| ≤ 2) :
      ‖(fun i => (m i : ℂ)) ⬝ᵥ D *ᵥ fun i => (m i : ℂ)‖ ≤ 4 * δ * M ^ 2 := by
    have e : embed_real_to_complex_complex_exponential_fundamentals (fun i => (m i : ℝ) / M) = (M : ℂ)⁻¹ • fun i => (m i : ℂ) := by
      funext i
      simp [embed_real_to_complex_complex_exponential_fundamentals, div_eq_inv_mul]
    have := (norm_le_norm_sub_add _ c).trans (add_le_add (key m hm) c0)
    rw [e, mulVec_smul, dotProduct_smul, smul_dotProduct, norm_smul, norm_smul, norm_inv, norm_natCast,
      inv_mul_le_iff₀ m0, inv_mul_le_iff₀ m0] at this
    refine this.trans ?_
    nlinarith [mul_nonneg (mul_pos δ0 (pow_pos m0 2)).le (sub_nonneg.2 c1)]
  have cast (l : Fin g) : (fun i => ((Pi.single l 1 : Fin g → ℤ) i : ℂ)) = Pi.single l 1 := by
    funext i
    simp [Pi.single_apply]
  have small (l i : Fin g) : |(Pi.single l 1 : Fin g → ℤ) i| ≤ 1 := by
    rw [Pi.single_apply]
    split_ifs <;> simp
  have diag (l : Fin g) : ‖D l l‖ ≤ 4 * δ * M ^ 2 := by
    simpa [cast] using bound (Pi.single l 1) fun i => (small l i).trans one_le_two
  have off : ‖D i i + D j j + 2 * D i j‖ ≤ 4 * δ * M ^ 2 := by
    have := bound (Pi.single i 1 + Pi.single j 1) fun l =>
      (abs_add_le _ _).trans ((add_le_add (small i l) (small j l)).trans_eq one_add_one_eq_two)
    have e : (fun l => ((Pi.single i 1 + Pi.single j 1 : Fin g → ℤ) l : ℂ)) = Pi.single i 1 + Pi.single j 1 := by
      rw [← cast, ← cast]
      funext l
      simp
    rw [e] at this
    convert this using 2
    simp [mulVec_add, hD.apply i j]
    ring
  have two : ‖2 * D i j‖ ≤ ‖D i i + D j j + 2 * D i j‖ + ‖D i i‖ + ‖D j j‖ := by
    refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _))
    congr 1
    ring
  rw [norm_mul, Complex.norm_ofNat] at two
  linarith [diag i, diag j]

theorem witt_polynomial_data.exists_bounded_evaluation (h : witt_polynomial_data Ω) (hM : def_factorial_power_bound g ≤ M) :
    ∃ b : connected_decomposition_group_action (Fin g) M, 1 / 2 ≤ ‖gaussian_lattice_product Ω (scaled_base_point b)‖ := by
  by_contra! n
  have transfer_integral_closure := lower_bound_on_M hM
  obtain ⟨u, u1, hu⟩ := matrix_coefficient_decomposition_matrix_quadratic_forms (N := M) (by omega) (0 : V (Fin g)) 0
  have one : exp_growth_bound_matrix_quadratic_forms fun _ : Fin g → ℝ => 1 := option_elim_has_property none
  have e := hu Ω _ _ h.gen_set_at_j one
  have b := h.truncated_theta_approximates_polynomial_times_theta hM (v := fun _ => 0) (fun _ => by rw [abs_zero]; positivity) one 0
  have G : gaussian_kernel Ω 0 (fun _ => 0) = 1 := by simp [gaussian_kernel, embed_real_to_complex_complex_exponential_fundamentals, dotProduct, complex_exp_at_zero_equals_one]
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Int.cast_zero, zero_div, symm_weight_one_identity h.symm] at e
  rw [← e, G, mul_one, norm_one, mul_one] at b
  have s : ‖∑ b, u b * gaussian_lattice_product Ω (scaled_base_point b)‖ ≤ (∑ b, ‖u b‖) * (1 / 2) := by
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun b _ => ?_
    rw [norm_mul]
    gcongr
    exact (n b).le
  have t := norm_sub_norm_le 1 (∑ b, u b * gaussian_lattice_product Ω (scaled_base_point b))
  rw [norm_one, norm_sub_rev] at t
  linarith [exp_lt_half hM]

theorem witt_polynomial_data.symmetric_matrix_zero_from_proportionality (h : witt_polynomial_data Ω) (hM : def_factorial_power_bound g ≤ M) {D : Matrix (Fin g) (Fin g) ℂ}
    (hD : D.IsSymm) {c : ℂ} (k : ∀ b : connected_decomposition_group_action (Fin g) M,
      power_sum_x Ω (scaled_base_point b) (fun x => embed_real_to_complex_complex_exponential_fundamentals x ⬝ᵥ D *ᵥ embed_real_to_complex_complex_exponential_fundamentals x) = c * power_sum_x Ω (scaled_base_point b) fun _ => 1) : D = 0 := by
  by_contra n
  obtain ⟨i₀, j₀, n⟩ : ∃ i j, D i j ≠ 0 := by
    by_contra! z
    exact n (Matrix.ext z)
  have : Nonempty (Fin g × Fin g) := ⟨(i₀, j₀)⟩
  obtain ⟨⟨i, j⟩, height_max_height_cardinality_instances⟩ := Finite.exists_max fun p : Fin g × Fin g => ‖D p.1 p.2‖
  have poly_f : 0 < ‖D i j‖ := (norm_pos_iff.2 n).trans_le (height_max_height_cardinality_instances (i₀, j₀))
  have nm (s t) : ‖((D i j)⁻¹ • D) s t‖ = ‖D i j‖⁻¹ * ‖D s t‖ := by simp
  have := h.norm_product_lt_one hM (hD.smul (D i j)⁻¹) (c := (D i j)⁻¹ * c)
    (fun s t => by rw [nm, inv_mul_le_one₀ poly_f]; exact height_max_height_cardinality_instances (s, t)) (fun b => by
      rw [mul_assoc, ← k]
      simp only [lattice_sum_formula, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc, tsum_mul_left]) i j
  rw [nm, inv_mul_cancel₀ poly_f.ne'] at this
  exact this.false

theorem witt_polynomial_data.symmetric_perturbation_is_zero (h : witt_polynomial_data Ω) (hM : def_factorial_power_bound g ≤ M) {D : Matrix (Fin g) (Fin g) ℂ}
    (hD : D.IsSymm) {c : ℂ}
    (k : ∀ b : connected_decomposition_group_action (Fin g) M, HasDerivAt (fun t : ℂ => gaussian_lattice_product (Ω + t • D) (scaled_base_point b)) (c * gaussian_lattice_product Ω (scaled_base_point b)) 0) : D = 0 := by
  have pi_ne_zero_3 : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  refine h.symmetric_matrix_zero_from_proportionality hM hD (c := (Real.pi * I)⁻¹ * c) fun b => ?_
  have d := has_deriv_at_matrix_deformation h.symm_implies.2 D (scaled_base_point b)
  simp only [fun t : ℂ => theta_at_none_equals_base (h.symm.add (hD.smul t)) (scaled_base_point b)] at d
  have e (l : Fin g → ℤ) : (embed_real_to_complex_complex_exponential_fundamentals fun i => (l i : ℝ) + (scaled_base_point b).1 i) = prepend_relation (scaled_base_point b) l := by
    funext i
    simp [embed_real_to_complex_complex_exponential_fundamentals, prepend_relation]
  rw [symm_weight_one_identity h.symm, mul_assoc, ← d.unique (k b), inv_mul_cancel_left₀ pi_ne_zero_3, lattice_sum_formula]
  simp only [e]

end matrix_quadratic_forms
