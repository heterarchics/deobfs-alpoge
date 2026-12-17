import Proofs.theta_series_quadratic_forms_3
import Proofs.theta_two_modular
import Proofs.zero_set_measure

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix Complex bounded_height_framework.gaussian_theta_transformations

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem dual_pairing_gaussian (h : symmetric_positive_definite_imaginary Ω) (a : V (Fin g)) (b : connected_decomposition_group_action (Fin g) M) :
    theta_series_with_shift_gaussian_theta_transformations_3 M Ω (affine_transform Ω a) b = ex (-(embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a)) * bilinear_form_evaluation_matrix_quadratic_forms b * alg_ev_map 1 (scaled_base_point b) (gaussian_lattice_product Ω) a := by
  have e := congrFun (theta_inr_evaluation (P := (Ω, affine_transform Ω a)) h b) (.inl (.inl true))
  simp only [derivative_coefficient_map, evaluation_map_matrix_quadratic_forms, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, theta_series_term_matrix_quadratic_forms,
    basis_expansion_function, one_mul] at e
  rw [e, symmetric_form_expansion h.1, mul_mul_mul_comm, ← complex_exp_add_complex_exponential_fundamentals, neg_add_cancel, complex_exp_at_zero_equals_one, one_mul]

theorem theta_function_proportional_to_lattice_sum (h : symmetric_positive_definite_imaginary Ω) (a : V (Fin g)) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ b : connected_decomposition_group_action (Fin g) M, theta_series_with_shift_gaussian_theta_transformations_3 M Ω (affine_transform Ω a) b = d * bilinear_form_evaluation_matrix_quadratic_forms b * lift_to_away_den M Ω a b := by
  exact ⟨_, complex_exp_ne_zero_complex_exponential_fundamentals _, fun b => by rw [dual_pairing_gaussian h, theta_shift_identity_matrix_quadratic_forms_2 h]⟩

theorem differentiability_of_complex_matrix_function (h : symmetric_positive_definite_imaginary Ω) (b : connected_decomposition_group_action (Fin g) M) :
    Differentiable ℂ fun z => theta_series_with_shift_gaussian_theta_transformations_3 M Ω z b := by
  obtain ⟨f, f₁, f₂⟩ := h.gaussians_is_gaussian.alg_ev_map h (scaled_base_point b)
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  have e : (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M Ω z b) = fun z => bilinear_form_evaluation_matrix_quadratic_forms b * f z := by
    funext z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, dual_pairing_gaussian h, f₂, ofReal_one, one_mul, mul_mul_mul_comm, ← complex_exp_add_complex_exponential_fundamentals, neg_add_cancel,
      complex_exp_at_zero_equals_one, one_mul]
  rw [e]
  exact f₁.const_mul _

theorem theta_function_nonvanishing_matrix_quadratic_forms (h : symmetric_positive_definite_imaginary Ω) (b : connected_decomposition_group_action (Fin g) M) : (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M Ω z b) ≠ 0 := by
  refine fun e => h.nonzero_complex_exponential_fundamentals (funext fun a => ?_)
  have e₁ := congrFun e (affine_transform Ω (a - scaled_base_point b))
  rw [dual_pairing_gaussian h, alg_ev_map, sub_add_cancel] at e₁
  simpa [bilinear_form_evaluation_matrix_quadratic_forms, complex_exp_ne_zero_complex_exponential_fundamentals] using e₁

private theorem lattice_sum_scalar_compatibility (h : symmetric_positive_definite_imaginary Ω) (hM : M ≠ 0) {a a' : V (Fin g)} {c : ℂ}
    (e : lift_to_away_den M Ω a = c • lift_to_away_den M Ω a') (u : (Fin g → ℤ) × (Fin g → ℤ)) :
    alg_ev_map 1 (scaled_lattice_vector_matrix_quadratic_forms_2 M u) (gaussian_lattice_product Ω) a = c * alg_ev_map 1 (scaled_lattice_vector_matrix_quadratic_forms_2 M u) (gaussian_lattice_product Ω) a' := by
  have : NeZero M := ⟨hM⟩
  obtain ⟨r, hr⟩ := lift_to_residue_field (m := M) u
  obtain ⟨v, boolean_component_weight⟩ := hr 0
  have e₀ : up (0 : connected_decomposition_group_action (Fin g) M) = 0 := by ext <;> simp [up]
  rw [e₀, zero_add, zero_add] at boolean_component_weight
  have e₁ : scaled_lattice_vector_matrix_quadratic_forms_2 M u = scaled_base_point r + energy_vector v := by
    rw [scaled_lattice_vector_matrix_quadratic_forms_2, boolean_component_weight, embed_additive_theta_exponential_symmetry, embed_int_smul, smul_add, eq_scaled_up, Int.cast_natCast,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 hM)]
  have e₂ := gaussian_shift_composition 1 (scaled_base_point r) (energy_vector v) (gaussian_lattice_product Ω)
  rw [h.gaussian_shift_on_base, smul_compat_theta_exponential_symmetry] at e₂
  have e₃ := congrFun e r
  rw [Pi.smul_apply, theta_shift_identity_matrix_quadratic_forms_2 h, theta_shift_identity_matrix_quadratic_forms_2 h, smul_eq_mul] at e₃
  have e₄ := congrFun e₂ a
  have e₅ := congrFun e₂ a'
  simp only [Pi.smul_apply, smul_eq_mul] at e₄ e₅
  rw [e₁]
  refine mul_left_cancel₀ (ex_never_zero_periodic_function_fourier ((1 : ℝ) * sym (energy_vector v) (scaled_base_point r))) ?_
  rw [mul_left_comm, ← e₄, ← e₅, e₃, mul_left_comm]

theorem proportional_characteristics_differ_by_lattice (h : symmetric_positive_definite_imaginary Ω) (hM : M ≠ 0) (h₂ : Even M) {a a' : V (Fin g)} {c : ℂ}
    (e : lift_to_away_den M Ω a = c • lift_to_away_den M Ω a') : ∃ l, a - a' = (M : ℝ) • energy_vector l := by
  have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  obtain ⟨j, hj⟩ := h₂
  have pair_of_fin2 (u) (t : connected_decomposition_group_action (Fin g) 2) : scaled_lattice_vector_matrix_quadratic_forms_2 M (u + (j : ℤ) • up t) = scaled_lattice_vector_matrix_quadratic_forms_2 M u + scaled_base_point t := by
    rw [scaled_lattice_vector_matrix_quadratic_forms_2, scaled_lattice_vector_matrix_quadratic_forms_2, embed_additive_theta_exponential_symmetry, embed_int_smul, smul_add, eq_scaled_up, smul_smul]
    congr 2
    rw [inv_mul_eq_iff_eq_mul₀ M₀, hj]
    push_cast
    ring
  have zero : scaled_lattice_vector_matrix_quadratic_forms_2 M (0 : (Fin g → ℤ) × (Fin g → ℤ)) = 0 := by rw [scaled_lattice_vector_matrix_quadratic_forms_2, zero_eq_zero_theta_exponential_symmetry, smul_zero]
  obtain ⟨m, hm⟩ := h.theta_level2_proportional_lattice (a := (2 : ℝ)⁻¹ • a) (a' := (2 : ℝ)⁻¹ • a') (c := c) (funext fun t => by
    have e₁ := lattice_sum_scalar_compatibility h hM e (0 + (j : ℤ) • up t)
    rw [pair_of_fin2, zero, zero_add] at e₁
    simpa only [ring_automorphism_lifting.K.one_point_coords, Nat.cast_ofNat, smul_inv_smul₀ (two_ne_zero' ℝ), Pi.smul_apply, smul_eq_mul] using e₁)
  have ha : a = a' + energy_vector ((2 : ℤ) • m) := by
    rw [inv_smul_eq_iff₀ two_ne_zero, smul_add, smul_inv_smul₀ two_ne_zero] at hm
    rw [hm, embed_int_smul, Int.cast_ofNat]
  set l := (2 : ℤ) • m with hl
  have phase (u) : (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(sym (energy_vector l) a' : ℝ)) *
      ex ((2 * sym (scaled_lattice_vector_matrix_quadratic_forms_2 M u) (energy_vector l) : ℝ) : ℂ) = c := by
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (evaluation_nonzero_hensel_lift_main_2 h even_two two_ne_zero (a' + scaled_lattice_vector_matrix_quadratic_forms_2 M u))
    have e₁ := lattice_sum_scalar_compatibility h hM e (u + (j : ℤ) • up t)
    rw [pair_of_fin2, ha, theta_quasi_periodicity_complex_exponential_fundamentals h] at e₁
    have n₁ : alg_ev_map 1 (scaled_lattice_vector_matrix_quadratic_forms_2 M u + scaled_base_point t) (gaussian_lattice_product Ω) a' ≠ 0 := by
      rw [theta_shift_identity_matrix_quadratic_forms_2 h, alg_ev_map, add_assoc] at ht
      exact mul_ne_zero (ex_never_zero_periodic_function_fourier _) (right_ne_zero_of_mul ht)
    have e₂ : sym (scaled_base_point t) (energy_vector l) = sym (energy_vector (up t)) (energy_vector m) := by
      rw [hl, embed_int_smul, eq_scaled_up, sym_smul_left_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry]
      push_cast
      ring
    rw [← mul_right_cancel₀ n₁ e₁, sym_add_left_theta_exponential_symmetry, e₂, sym_of_embed_pair_formula]
    congr 1
    refine (ex_periodic_mod_two ((up t).1 ⬝ᵥ m.2 - (up t).2 ⬝ᵥ m.1) ?_).symm
    push_cast
    ring
  have int (u) : ∃ k : ℤ, sym (energy_vector u) (energy_vector l) = M * k := by
    have e₁ := (phase u).trans (phase 0).symm
    rw [zero, sym_antisymmetric_complex_exponential_fundamentals (energy_vector l) 0, sym_zero_right, neg_zero, mul_zero, ofReal_zero, ex_zero,
      mul_right_inj' (mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (ex_never_zero_periodic_function_fourier _))] at e₁
    obtain ⟨k, hk⟩ := ex_eq_one_implies_integer_complex_exponential_fundamentals e₁
    rw [scaled_lattice_vector_matrix_quadratic_forms_2, sym_smul_left_theta_exponential_symmetry, inv_mul_eq_iff_eq_mul₀ M₀] at hk
    exact ⟨k, hk⟩
  choose k₂ hk₂ using fun i => int (Pi.single i 1, 0)
  choose k₁ hk₁ using fun i => int (0, Pi.single i 1)
  refine ⟨(-k₁, k₂), ?_⟩
  rw [ha, add_sub_cancel_left]
  ext i
  · have := hk₁ i
    rw [embedding_second_component] at this
    simp [sym, energy_vector] at this ⊢
    linarith
  · have := hk₂ i
    rw [embedding_first_component] at this
    simpa [sym, energy_vector] using this

theorem distinct_theta_ratios_on_fundamental_domain (h : symmetric_positive_definite_imag Ω) (hM : M ≠ 0) (h₂ : Even M) (b : derivation_rank_kernel_structure g M) :
    ∃ Z : Set (Fin g → ℂ), MeasureTheory.volume Z = 0 ∧ (∀ z ∉ Z, theta_series_with_shift_gaussian_theta_transformations_3 M Ω z b ≠ 0) ∧
      ∀ p q p' q' : Fin g → ℝ, (∀ j, p j ∈ Set.Ico (0 : ℝ) M ∧ q j ∈ Set.Ico (0 : ℝ) M) →
        (∀ j, p' j ∈ Set.Ico (0 : ℝ) M ∧ q' j ∈ Set.Ico (0 : ℝ) M) → ∀ z ∉ Z, ∀ z' ∉ Z,
          z = (fun j => (p j : ℂ)) + Ω *ᵥ (fun j => (q j : ℂ)) → z' = (fun j => (p' j : ℂ)) + Ω *ᵥ (fun j => (q' j : ℂ)) →
          z ≠ z' → ∃ c, theta_series_with_shift_gaussian_theta_transformations_3 M Ω z c / theta_series_with_shift_gaussian_theta_transformations_3 M Ω z b ≠
            theta_series_with_shift_gaussian_theta_transformations_3 M Ω z' c / theta_series_with_shift_gaussian_theta_transformations_3 M Ω z' b := by
  refine ⟨_, zero_set_measure_zero_matrix_quadratic_forms (differentiability_of_complex_matrix_function (M := M) h b) (theta_function_nonvanishing_matrix_quadratic_forms h b),
    fun _ hz => hz, fun p q p' q' hp hp' z hz z' hz' int_mv_polynomial_eval w_relation_result ne => ?_⟩
  by_contra hc
  push Not at hc
  have z_eq_ae_main : z = affine_transform Ω (q, p) := int_mv_polynomial_eval.trans (add_comm _ _)
  have z_eq_main_result : z' = affine_transform Ω (q', p') := w_relation_result.trans (add_comm _ _)
  obtain ⟨d, d₀, hd⟩ := theta_function_proportional_to_lattice_sum (M := M) h (q, p)
  obtain ⟨d', -, hd'⟩ := theta_function_proportional_to_lattice_sum (M := M) h (q', p')
  rw [← z_eq_ae_main] at hd
  rw [← z_eq_main_result] at hd'
  obtain ⟨l, hl⟩ := proportional_characteristics_differ_by_lattice h hM h₂ (a := (q, p)) (a' := (q', p'))
    (c := d' * theta_series_with_shift_gaussian_theta_transformations_3 M Ω z b / (d * theta_series_with_shift_gaussian_theta_transformations_3 M Ω z' b)) (funext fun c => by
      have e := hc c
      have n₁ : theta_series_with_shift_gaussian_theta_transformations_3 M Ω z b ≠ 0 := hz
      have n₂ : theta_series_with_shift_gaussian_theta_transformations_3 M Ω z' b ≠ 0 := hz'
      have n₃ : bilinear_form_evaluation_matrix_quadratic_forms c ≠ 0 := complex_exp_ne_zero_complex_exponential_fundamentals _
      rw [div_eq_div_iff n₁ n₂, hd c, hd' c] at e
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero d₀ n₂)]
      exact mul_left_cancel₀ n₃ (by linear_combination e))
  have key {x y : ℝ} {k : ℤ} (hx : x ∈ Set.Ico (0 : ℝ) M) (hy : y ∈ Set.Ico (0 : ℝ) M) (e : x - y = M * k) :
      x = y := by
    have M₀ : (0 : ℝ) < M := hx.1.trans_lt hx.2
    have k₁ : (k : ℝ) < 1 := lt_of_mul_lt_mul_left (by linarith [hx.2, hy.1]) M₀.le
    have k₂ : (-1 : ℝ) < k := lt_of_mul_lt_mul_left (by linarith [hx.1, hy.2]) M₀.le
    have k₀ : k = 0 := by
      have : k < 1 := by exact_mod_cast k₁
      have : -1 < k := by exact_mod_cast k₂
      omega
    simpa [k₀, sub_eq_zero] using e
  have e₁ : q = q' := funext fun i => key (hp i).2 (hp' i).2 (congrFun (congrArg Prod.fst hl) i)
  have e₂ : p = p' := funext fun i => key (hp i).1 (hp' i).1 (congrFun (congrArg Prod.snd hl) i)
  exact ne (by rw [int_mv_polynomial_eval, w_relation_result, e₁, e₂])

end matrix_quadratic_forms
