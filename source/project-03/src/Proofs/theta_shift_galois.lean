import Proofs.theta_function_lattice_2
import Proofs.modular_form_existence

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K galois_stabilizer_arithmetic lattice_reindexing_linear_maps.galois_lattice_torsion

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

open approximation_hypotheses_valuation_definitions in
theorem theta_shift_formula_matrix_quadratic_forms (h : symmetric_positive_definite_imaginary Ω) {b b' : connected_decomposition_group_action (Fin g) M} {l} (e : scaled_base_point b' = -scaled_base_point b + energy_vector l) :
    bounded_height_framework.gaussian_theta_transformations.theta_series_zero_linear_term M Ω b' = ex (-2 * ((scaled_base_point b).1 ⬝ᵥ (energy_vector l).2) : ℝ) * bounded_height_framework.gaussian_theta_transformations.theta_series_zero_linear_term M Ω b := by
  have c : ((l.1 ⬝ᵥ l.2 : ℤ) : ℝ) = (energy_vector l).1 ⬝ᵥ (energy_vector l).2 := by simp [energy_vector, dotProduct]
  rw [twisted_eval_symmetric_case h.1, twisted_eval_symmetric_case h.1, bilinear_form_evaluation_matrix_quadratic_forms, bilinear_form_evaluation_matrix_quadratic_forms, e, gaussian_shift_identity_complex_exponential_fundamentals h,
    gaussian_even_symmetry, ← ex_two_mul_int_eq_one, real_to_complex_dot_product, real_to_complex_dot_product, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ex_add_periodic_function_fourier, ← ex_add_periodic_function_fourier, ← ex_add_periodic_function_fourier,
    ex_periodic_mod_two (l.1 ⬝ᵥ l.2)]
  rw [← Complex.ofReal_intCast, c]
  simp only [sym, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, add_dotProduct, dotProduct_add,
    neg_dotProduct, dotProduct_neg, dotProduct_comm (energy_vector l).2 (scaled_base_point b).1]
  push_cast
  ring

theorem existence_of_b_with_given_projection {m : ℕ} (m₀ : m ≠ 0) (o : Fin g) (t : connected_decomposition_group_action (Fin g) 2) :
    ∃ b : connected_decomposition_group_action (Fin g) (4 * m), scaled_base_point b = (Pi.single o (1 / 4), fun _ => 1 / 4) + scaled_base_point t := by
  have lt (x : Fin 2) {k : ℕ} (hk : k ≤ m) : k + 2 * m * x < 4 * m := by
    have : 2 * m * x ≤ 2 * m * 1 := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ x.2)
    omega
  have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀
  refine ⟨(fun j => ⟨(if j = o then m else 0) + 2 * m * t.1 j, lt _ (by split_ifs <;> omega)⟩,
    fun j => ⟨m + 2 * m * t.2 j, lt _ le_rfl⟩), Prod.ext (funext fun j => ?_) (funext fun j => ?_)⟩
  · by_cases hj : j = o <;> simp [scaled_base_point, hj] <;> field_simp <;> ring
  · simp [scaled_base_point]; field_simp; ring

open approximation_hypotheses_valuation_definitions in
theorem exists_x_mapping_to_I (g₀ : g ≠ 0) (h : symmetric_positive_definite_imaginary Ω) (M₀ : M ≠ 0) (h4 : 4 ∣ M) {L : Type} [Field L] {i : L →+* ℂ} {y}
    (hy : bounded_height_framework.gaussian_theta_transformations.proportional_to_embedding i (bounded_height_framework.gaussian_theta_transformations.theta_series_zero_linear_term M Ω) y) : ∃ x, i x = Complex.I := by
  obtain ⟨m, rfl⟩ := h4
  have m₀ : m ≠ 0 := right_ne_zero_of_mul M₀
  let o : Fin g := ⟨0, Nat.pos_of_ne_zero g₀⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (evaluation_nonzero_hensel_lift_main_2 h even_two two_ne_zero (Pi.single o (1 / 4), fun _ => 1 / 4))
  obtain ⟨b, hb⟩ := existence_of_b_with_given_projection m₀ o t
  obtain ⟨b', hb'⟩ := existence_of_b_with_given_projection m₀ o (fun j => if j = o then (t.1 j).rev else t.1 j, fun j => (t.2 j).rev)
  have rev (x : Fin 2) : ((x.rev : ℕ) : ℝ) = 1 - x := by fin_cases x <;> simp
  have e := theta_shift_formula_matrix_quadratic_forms h (b := b) (b' := b')
    (l := (fun j => if j = o then 1 else (t.1 j : ℕ), fun _ => 1)) (by
      rw [hb, hb']
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · by_cases hj : j = o <;> simp [scaled_base_point, energy_vector, hj, rev, -Fin.val_rev] <;> ring
      · simp [scaled_base_point, energy_vector, rev, -Fin.val_rev]; ring)
  have n : bounded_height_framework.gaussian_theta_transformations.theta_series_zero_linear_term (4 * m) Ω b ≠ 0 := by
    rw [theta_shift_identity_matrix_quadratic_forms_2 h, alg_ev_map, ← hb] at ht
    rw [twisted_eval_symmetric_case h.1]
    exact mul_ne_zero (ex_never_zero_periodic_function_fourier _) (right_ne_zero_of_mul ht)
  obtain ⟨κ, hκ⟩ := hy
  rw [← div_eq_iff n, hκ] at e
  rw [hκ] at n
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at e n
  rw [mul_div_mul_left _ _ (left_ne_zero_of_mul n), ← map_div₀] at e
  have sq : i (y b' / y b) ^ 2 = Complex.I ^ 2 := by
    rw [e, Complex.I_sq, pow_two, ← ex_add_periodic_function_fourier, ← zpow_one (-1 : ℂ), ← ex_two_mul_int_eq_one, ex_periodic_mod_two (-1 - ∑ j, (t.1 j : ℕ))]
    have u : (scaled_base_point b).1 ⬝ᵥ (fun _ => 1) = 1 / 4 + (∑ j, ((t.1 j : ℕ) : ℝ)) / 2 := by
      rw [hb, Prod.fst_add, add_dotProduct, single_dotProduct]
      simp [scaled_base_point, dotProduct, Finset.sum_div]
    simp only [energy_vector, Int.cast_one, u]
    push_cast
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 sq with k | k
  · exact ⟨_, k⟩
  · exact ⟨-_, by rw [map_neg, k, neg_neg]⟩

theorem galois_fixes_eighth_root (g₀ : g ≠ 0) {K : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField K] {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 A e}
    (t : periodicity_data_structure A Ω j) (principal : ∀ l, j (energy_vector l) = 0) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z)
    (hI : σ Complex.I = Complex.I) (fixed : ∀ P, 256 • P = 0 → tau_power_action A hσ P = P) : σ (ex (1 / 8)) = ex (1 / 8) := by
  obtain ⟨φ, ga, mor, -⟩ := existence_of_compatible_homomorphism t
  have fx (a) (ha : j (256 • a) = 0) : φ ⟨σ, sigma_decomposition_and_lattice.J.galois_orbit_integer_forms.fixes_image_membership hσ⟩ (j a) = j a :=
    (kz_exponential_property.tree_truncation_data.ext (mor _ _)).trans (fixed _ (by rw [← map_nsmul, ha]))
  have pr := number_field_kernel_relation ga ⟨σ, sigma_decomposition_and_lattice.J.galois_orbit_integer_forms.fixes_image_membership hσ⟩ (fun a ha => fx a (by
    rw [show 256 • a = 32 • 8 • a from mul_nsmul' a 32 8, map_nsmul, ha, nsmul_zero])) hI
  let o : Fin g := ⟨0, Nat.pos_of_ne_zero g₀⟩
  have tor (l) : j (256 • (256 : ℝ)⁻¹ • energy_vector l) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_inv_smul₀ (by norm_num), principal]
  have k := pr 256 _ _ _ _ (by norm_num) (tor (Pi.single o 1, 0)) (tor (0, Pi.single o 1)) ⟨_, fx _ (tor _)⟩
    ⟨_, fx _ (tor _)⟩
  have s : sym ((256 : ℝ)⁻¹ • energy_vector (Pi.single o 1, 0)) ((256 : ℝ)⁻¹ • energy_vector (0, Pi.single o 1)) = 1 / 65536 := by
    rw [approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_of_embed_pair_formula]
    simp
    norm_num
  rw [group_action_lifting.T.polarization_lattice_span.scaled_symmetric_bilinear_form, LinearMap.mk₂_apply, s, ← complex_exp_mul_nat, ← complex_exp_mul_nat] at k
  convert k using 2 <;> push_cast <;> norm_num

end matrix_quadratic_forms
