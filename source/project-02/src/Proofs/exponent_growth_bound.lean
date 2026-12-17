module
public import Proofs.bounded_integral_basis
public import Proofs.linear_combination_height
public import Proofs.bounded_model_cocycle
public import Proofs.bounded_poly_approximation_mono
public import Proofs.halving_descent_bounds

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain diophantine_approximation_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {G : ℕ → ℕ} {i b g d : ℕ} {X : geometric_setup_linear_recurrence_and_polynomial_bounds g d}

theorem geometric_setup_linear_recurrence_and_polynomial_bounds.integrality_condition_matrix_quadratic_forms_3.exponent_bound_growth_step (hG : good_function_structure_probabilistic_independence_bounds G) (hg : g ≤ G^[i] b) (hd : d ≤ G^[i] b) {B : ℝ}
    (hB : 0 ≤ B) (h : X.integrality_condition_matrix_quadratic_forms_3 B) : ∃ e, X.generating_condition_with_local ((G^[i + 20] b : ℕ) * (B + X.size)) e := by
  obtain ⟨Λ, Λ', N, N', n', f, lam, f', h_poly_witness, hf, hf', hloc, hΛ, hN, hmul, is_homogeneous_2, h_norm_pos_2⟩ := h
  have h_log_height_4 := bounded_condition_transfer hB hf hf' hΛ hN hmul is_homogeneous_2 h_norm_pos_2
  obtain ⟨N₀, hN₀, h_index_bound_5, hidx⟩ := hf.index
  obtain ⟨P, hP, h_deformation, h_local_var⟩ := bounded_integral_basis_existence hG X.finrank_eq hd hf.mem hN₀ hidx
  set L : ℕ := G^[i + 10] b with hL
  set T : ℕ := G^[i + 15] b with hT
  have hm : 8 * g - 8 ≤ L := hG.up (eight_g_minus_eight_bound hG hg) (by omega)
  have hn : 7 * (g - 1) ≤ L :=
    hG.up (hG.entropy_subadditive (hG.iterate_bound_1000 (i := i) (by norm_num)) (hG.up (hG.height_bound_sub hg) (by omega))) (by omega)
  have h_sub_ne_zero : 9 ≤ L := hG.up (hG.iterate_bound_1000 (i := i) (by norm_num)) (by omega)
  have hC : T * (8 * L) ≤ G^[i + 20] b :=
    hG.up (hG.entropy_subadditive (le_refl T) (hG.up (hG.entropy_subadditive (hG.iterate_bound_1000 (i := i + 8) (by norm_num)) (le_refl L))
      (by omega))) (by omega)
  have cramer_rule_det : (T : ℝ) * (8 * L) ≤ (G^[i + 20] b : ℕ) := by exact_mod_cast hC
  have h_m_le_n : ((8 * g - 8 : ℕ) : ℝ) ≤ L := by exact_mod_cast hm
  have h_l_ge_nine : (9 : ℝ) ≤ L := by exact_mod_cast h_sub_ne_zero
  have hsize : 1 ≤ X.size := conductor_lower_bound_one _
  have hD : 1 + Real.log |(discr X.F : ℝ)| ≤ X.size := conductor_lower_bound_discriminant _
  have nonvanishing_log_representation : Real.log N₀ ≤ B := by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast hN₀)]
    exact h_index_bound_5
  set m : ℝ := ((8 * g - 8 : ℕ) : ℝ)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have l_pos : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  set B₁ := (2 * m + 8) * B + L * (B + X.size)
  have linear_bound_b1 : (2 * m + 8) * B ≤ B₁ := le_add_of_nonneg_right (by nlinarith)
  have ht_pa_bound : ∀ j a, ht (P j a) ≤ B₁ := fun j a =>
    (hP j a).trans (by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log N₀ + Real.log
      |(discr X.F : ℝ)| ≤ B + X.size) l_pos])
  have he := bounded_generation_property.comp_size_bound (i := i + 10) hG (h_log_height_4.mono linear_bound_b1) hm hn (by positivity) ht_pa_bound
  refine ⟨fun j => ∑ a, P j a • f a, ⟨⟨h_local_var.trans hf.span_eq, he.mono ?_⟩, fun l hl => ?_⟩⟩
  · have h1 : B₁ + 1 ≤ 8 * L * (B + X.size) := by
      simp only [B₁]
      nlinarith [mul_nonneg l_pos hB, mul_nonneg l_pos (by linarith : (0 : ℝ) ≤ X.size)]
    have valuation_subring_integral_2 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    show (T : ℝ) * (B₁ + 1) ≤ _
    calc (T : ℝ) * (B₁ + 1) ≤ T * (8 * L * (B + X.size)) := mul_le_mul_of_nonneg_left h1 valuation_subring_integral_2
      _ = T * (8 * L) * (B + X.size) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right cramer_rule_det (by linarith)
  · obtain ⟨hle, hfl_result⟩ := hloc l hl
    exact unit_ball_eq_submodule_iff h_deformation hle (fun c hc h hh => (X.place l hl).valuation_module_smul_closed hc hh) hfl_result

theorem growth_bound_condition_linear_recurrence_and_polynomial_bounds.exponent_bound_growth_step (hG : good_function_structure_probabilistic_independence_bounds G) (h : growth_bound_condition_linear_recurrence_and_polynomial_bounds G) (hg₂ : 2 ≤ g) (hg : g ≤ G^[i] b)
    (hd : d ≤ G^[i] b) (hX : X.coprime_to_exceptional_primes (degree_bound_polynomial_linear_recurrence_and_polynomial_bounds g)) (he : ∃ J e, X.generating_condition_with_local J e) :
    ∃ e, X.generating_condition_with_local ((G^[i + 30] b : ℕ) * X.size) e := by
  obtain ⟨J, e, j_le_exp_t⟩ := he
  set C₀ : ℕ := G^[i + 20] b with hC₀
  set b' : ℕ := G^[i + 23] b with hb'
  have c_ge_one : 1 ≤ C₀ := hG.up (hG.lam_ge_1 (i := i)) (by omega)
  have hm : 4 * C₀ ≤ b' := hG.up (hG.entropy_subadditive (hG.iterate_bound_1000 (i := i + 19) (by norm_num)) (hG.up le_rfl (by omega)))
    (by omega)
  have h_log_height_bound_3 : G b' = G^[i + 24] b := (Function.iterate_succ_apply' G (i + 23) b).symm
  have h_iterate_growth_2 : 4 * C₀ ≤ G^[i + 24] b := hm.trans (hG.lift_iterate_monotone (by omega) le_rfl)
  have hgb : g ≤ b' := hG.up hg (by omega)
  have hdb : d ≤ b' := hG.up hd (by omega)
  have hsize : 1 ≤ X.size := conductor_lower_bound_one _
  have h_t_pos_2 : (1 : ℝ) ≤ (G^[i + 24] b : ℕ) := by exact_mod_cast (hG.up (hG.lam_ge_1 (i := i)) (by omega) :
    1 ≤ G^[i + 24] b)
  have h_height_error_eq : ((4 * C₀ : ℕ) : ℝ) ≤ (G^[i + 24] b : ℕ) := by exact_mod_cast h_iterate_growth_2
  have one_le_c0 : (1 : ℝ) ≤ C₀ := by exact_mod_cast c_ge_one
  obtain ⟨J', hJ', e', coroot_commutes_with_other_e⟩ := halving_descent_existence (P := fun J => ∃ e, X.generating_condition_with_local J e)
    (B := (G^[i + 24] b : ℕ) * X.size) (by positivity) ⟨J, e, j_le_exp_t⟩ fun J ⟨e, he⟩ left_kernel_of_one_minus_eps => by
      have h_det_product_inverse : (G b' : ℝ) * X.size ≤ J := by rw [h_log_height_bound_3]; exact left_kernel_of_one_minus_eps
      have h_u_exists_4 := h g d (4 * C₀) b' hg₂ (by omega) hgb hdb hm X hX J e he h_det_product_inverse
      have h4 : (4 * C₀ : ℝ) * X.size ≤ J := by
        push_cast at h_height_error_eq
        nlinarith
      have j_squared_eq_neg_one : 0 ≤ J := le_trans (by positivity) h4
      obtain ⟨e', coroot_commutes_with_other_e⟩ := geometric_setup_linear_recurrence_and_polynomial_bounds.integrality_condition_matrix_quadratic_forms_3.exponent_bound_growth_step hG hg hd (by positivity) h_u_exists_4
      refine ⟨e', coroot_commutes_with_other_e.mono ?_⟩
      have hq : (C₀ : ℝ) * (J / ((4 * C₀ : ℕ) : ℝ)) = J / 4 := by
        push_cast
        field_simp
      calc ((G^[i + 20] b : ℕ) : ℝ) * (J / ((4 * C₀ : ℕ) : ℝ) + X.size)
          = J / 4 + C₀ * X.size := by rw [← hC₀, mul_add, hq]
        _ ≤ J / 2 := by linarith
  refine ⟨e', coroot_commutes_with_other_e.mono (hJ'.trans (mul_le_mul_of_nonneg_right ?_ (by linarith)))⟩
  exact_mod_cast hG.lift_iterate_monotone (by omega) le_rfl

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
