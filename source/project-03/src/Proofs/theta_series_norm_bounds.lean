import Proofs.theta_matrix_transformation
import Proofs.exponential_factorial_bound
import Proofs.fourier_approximation

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework.gaussian_theta_transformations

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : matrix_vector_pair g}

private theorem basis_vector_norm_one (b : connected_decomposition_group_action (Fin g) M) : ‖bilinear_form_evaluation_matrix_quadratic_forms b‖ = 1 := by
  rw [bilinear_form_evaluation_matrix_quadratic_forms, real_to_complex_dot_product, exp_norm_eq_one]

private theorem exponential_term_norm_formula (b : V (Fin g)) (l : Fin g → ℤ) : ‖ex (2 * (prepend_relation b l ⬝ᵥ P.2)) * term P.1 b l‖ =
    Real.exp (-(Real.pi * real_part_with_imaginary_correction P fun i => l i + b.1 i)) := by
  rw [norm_mul, theta_term_norm_matrix_quadratic_forms, complex_exp_norm_complex_exponential_fundamentals, ← Real.exp_add, real_part_with_imaginary_correction, imaginary_quadratic_form_matrix_quadratic_forms]
  simp [prepend_relation, dotProduct, im_sum, mul_add, add_comm]

private theorem transformed_vector_norm_bound (e : Bool) (x : Fin g → ℝ) (t : extended_index_type_matrix_quadratic_forms_3 g) :
    ‖basis_expansion_function e (embed_real_to_complex_complex_exponential_fundamentals x) t‖ ≤ Real.exp (2 * ∑ i, |x i|) := by
  have h0 : 0 ≤ ∑ i, |x i| := by positivity
  have h1 : 1 ≤ Real.exp (∑ i, |x i|) := Real.one_le_exp h0
  have h2 (j) : ‖embed_real_to_complex_complex_exponential_fundamentals x j‖ ≤ Real.exp (∑ i, |x i|) := option_elim_has_property (some j) x
  rw [two_mul, Real.exp_add]
  rcases t with (e' | j) | p
  · simp only [basis_expansion_function]
    split_ifs
    · simpa using one_le_mul_of_one_le_of_one_le h1 h1
    · rw [norm_zero]
      positivity
  · simp only [basis_expansion_function]
    split_ifs
    · exact (h2 j).trans (le_mul_of_one_le_right (by positivity) h1)
    · rw [norm_zero]
      positivity
  · exact (norm_mul_le _ _).trans (mul_le_mul (h2 _) (h2 _) (norm_nonneg _) (by positivity))

private theorem bounded_below_structure.iterated_transform_norm_bound {R : ℕ} (hM : M ≠ 0) (hR : R ≠ 0) (h : bounded_below_structure M R P) (e : Bool)
    (b : connected_decomposition_group_action (Fin g) M) (t : extended_index_type_matrix_quadratic_forms_3 g) :
    ‖theta_series_term_matrix_quadratic_forms e P.1 P.2 (scaled_base_point b) t‖ ≤ Real.exp ((g + 4) * R) * 4 ^ g := by
  obtain ⟨h1, h2⟩ := summable_exp_neg_abs_shift_bound (scaled_base_point b).1
  rw [Fintype.card_fin] at h2
  refine (tsum_of_norm_bounded (h1.hasSum.mul_left (Real.exp ((g + 4) * R))) fun l => ?_).trans (by gcongr)
  have poly_f : (0 : ℝ) < R := by positivity
  have k := h.le fun i => M * l i + (b.1 i : ℕ)
  have e1 (i) : ((M * l i + (b.1 i : ℕ) : ℤ) : ℝ) / M = l i + (scaled_base_point b).1 i := by
    simp only [scaled_base_point]
    push_cast
    field_simp
  have e2 : prepend_relation (scaled_base_point b) l = embed_real_to_complex_complex_exponential_fundamentals fun i => l i + (scaled_base_point b).1 i := by
    funext i
    simp [prepend_relation, embed_real_to_complex_complex_exponential_fundamentals]
  rw [norm_mul, exponential_term_norm_formula, e2]
  refine (mul_le_mul_of_nonneg_right (transformed_vector_norm_bound e _ t) (by positivity)).trans ?_
  simp only [e1] at k
  simp only [add_comm ((scaled_base_point b).1 _)]
  have h3 : 3 * ∑ i, |l i + (scaled_base_point b).1 i| ≤ 3 * ((∑ i, (l i + (scaled_base_point b).1 i) ^ 2) / R) + g * R := by
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, show (g : ℝ) * R = ∑ _ : Fin g, (R : ℝ) by simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs, ← mul_div_assoc, ← sub_le_iff_le_add, le_div_iff₀ poly_f]
    nlinarith [sq_nonneg (2 * |l i + (scaled_base_point b).1 i| - R)]
  have h4 : 0 ≤ (∑ i, (l i + (scaled_base_point b).1 i) ^ 2) / R := by positivity
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left k Real.pi_pos.le, mul_le_mul_of_nonneg_right Real.pi_gt_three.le h4,
    mul_le_mul_of_nonneg_right Real.pi_lt_four.le poly_f.le]

theorem main_norm_bound_natural (g : ℕ) (hM : M ≠ 0) {R : ℕ} (hR : R ≠ 0) : ∀ P : matrix_vector_pair g, symmetric_positive_definite_imaginary P.1 →
    bounded_below_structure M R P → ∀ r t, ‖derivative_coefficient_map M P r t‖ ≤ (3 ^ ((g + 4) * R) * 4 ^ g : ℕ) := by
  refine fun P hP h r t => le_trans (b := Real.exp ((g + 4) * R) * 4 ^ g) ?_ ?_
  swap
  · rw [show ((g + 4) * R : ℝ) = ((g + 4) * R : ℕ) by push_cast; ring, ← Real.exp_one_pow]
    push_cast
    gcongr
    exact Real.exp_one_lt_three.le
  cases r with
  | inl b =>
    rw [theta_inl_evaluation hP, Pi.smul_apply, norm_smul, basis_vector_norm_one, one_mul]
    refine bounded_below_structure.iterated_transform_norm_bound (P := (P.1, 0)) hM hR ⟨h.imaginary_part_bound, fun l => ?_⟩ _ _ _
    have := h.imaginary_part_bound fun i => l i / M
    simp only [real_part_with_imaginary_correction, imaginary_quadratic_form_matrix_quadratic_forms, Pi.zero_apply, zero_im, mul_zero, Finset.sum_const_zero, add_zero, sq]
    rw [one_div_mul_eq_div] at this
    exact (sub_le_self _ R.cast_nonneg).trans this
  | inr b =>
    rw [theta_inr_evaluation hP, Pi.smul_apply, norm_smul, basis_vector_norm_one, one_mul]
    exact h.iterated_transform_norm_bound hM hR _ _ _

private theorem up_decomposition_additive (h : symmetric_positive_definite_imaginary Ω) (a c : V (Fin g)) (j : Option (Fin g)) : ex (sym c a) * truncation_submodule Ω (a + c) j =
    ex (embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a) * (j.elim 0 (fun i => theta_series_term_matrix_quadratic_forms true Ω (affine_transform Ω a) c (.inl (.inr i))) +
      j.elim 1 (embed_real_to_complex_complex_exponential_fundamentals a.1) * theta_series_term_matrix_quadratic_forms true Ω (affine_transform Ω a) c (.inl (.inl true))) := by
  have hs t := (theta_term_summable_matrix_quadratic_forms h.2 true (affine_transform Ω a) c t).of_norm
  rw [basis_map_eq_lifted, ← tsum_mul_left]
  simp only [mul_left_comm (ex (sym c a)), symmetric_term_factorization h.1, mul_left_comm _ (ex (embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a)), tsum_mul_left]
  congr 1
  cases j with
  | none => simp [theta_series_term_matrix_quadratic_forms, basis_expansion_function]
  | some i =>
    simp only [Option.elim_some, theta_series_term_matrix_quadratic_forms]
    rw [← tsum_mul_left, ← (hs _).tsum_add ((hs _).mul_left _)]
    refine tsum_congr fun l => ?_
    simp only [basis_expansion_function, prepend_relation, embed_real_to_complex_complex_exponential_fundamentals, Prod.fst_add, Pi.add_apply, ofReal_add, ite_true]
    ring

private theorem theta_series_modular_reduction (h : symmetric_positive_definite_imaginary P.1) (b : connected_decomposition_group_action (Fin g) M) :
    theta_series_with_shift_gaussian_theta_transformations_3 M P.1 P.2 b = bilinear_form_evaluation_matrix_quadratic_forms b * theta_series_term_matrix_quadratic_forms true P.1 P.2 (scaled_base_point b) (.inl (.inl true)) :=
  congrFun (theta_inr_evaluation h b) (.inl (.inl true))

private theorem symmetric_function_shift_identity (h : Ω.IsSymm) (a : V (Fin g)) (x : Fin g → ℝ) :
    (imaginary_quadratic_form_matrix_quadratic_forms Ω fun i => a.1 i + x i) = imaginary_quadratic_form_matrix_quadratic_forms Ω a.1 + real_part_with_imaginary_correction (Ω, affine_transform Ω a) x := by
  have e (i) : (affine_transform Ω a i).im = (Ω.map im *ᵥ a.1) i := by simp [affine_transform, embed_real_to_complex_complex_exponential_fundamentals, mulVec, dotProduct, im_sum]
  have s : a.1 ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ a.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  change imaginary_quadratic_form_matrix_quadratic_forms Ω (a.1 + x) = _
  simp only [real_part_with_imaginary_correction, imaginary_quadratic_form_matrix_quadratic_forms, e, mulVec_add, add_dotProduct, dotProduct_add, s]
  rw [two_mul, ← dotProduct]
  ring

private theorem reduced_nonnegative_structure.scaled_integer_sum_lower_bound (h : reduced_nonnegative_structure M P) (hM : def_factorial_power_bound g ≤ M) (n : Fin g → ℤ) :
    (2 * g + 2) * ∑ i, |(n i : ℝ)| ≤ real_part_with_imaginary_correction P fun i => M * n i := by
  have f1 : (1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have m : 16 * ((g + 2) * (g + 1).factorial : ℝ) ≤ M := by
    have : 2 ^ 4 ≤ 2 ^ (g + 4) := Nat.pow_le_pow_right two_pos (Nat.le_add_left 4 g)
    exact_mod_cast (Nat.mul_le_mul_right _ this).trans hM
  have g_at_base : (0 : ℝ) ≤ g := g.cast_nonneg
  have double_poly_map : (2 : ℝ) ≤ M := by nlinarith
  have k := h.nonneg n
  have e (c : ℝ) : (real_part_with_imaginary_correction P fun i => c * n i) =
      c ^ 2 * imaginary_quadratic_form_matrix_quadratic_forms P.1 (fun i => n i) + 2 * (c * ∑ i, n i * (P.2 i).im) := by
    change real_part_with_imaginary_correction P (c • fun i => (n i : ℝ)) = _
    simp only [real_part_with_imaginary_correction, imaginary_quadratic_form_matrix_quadratic_forms, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, Pi.smul_apply, mul_assoc,
      ← Finset.mul_sum, sq]
  simp only [div_eq_inv_mul, e] at k ⊢
  have a := h.reduced.gen_set_at_j fun i => n i
  have b : ∑ i, |(n i : ℝ)| ≤ ∑ i, (n i : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => by
    exact_mod_cast (Int.le_self_sq _).trans (sq_abs _).le
  have s : 0 ≤ ∑ i, |(n i : ℝ)| := by positivity
  push_cast at a
  generalize imaginary_quadratic_form_matrix_quadratic_forms P.1 (fun i => n i) = y at k a ⊢
  have residual_vector : 0 ≤ y := nonneg_of_mul_nonneg_right (s.trans (b.trans a)) (by positivity)
  have degree_formula_local_embedding_approximation := mul_nonneg (sq_nonneg (M : ℝ)) k
  rw [mul_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, one_mul, mul_left_comm, sq,
    mul_assoc, mul_inv_cancel_left₀ (by positivity)] at degree_formula_local_embedding_approximation
  have unit_shift_lemma := mul_le_mul_of_nonneg_left (b.trans a) (show (0 : ℝ) ≤ 2 * g + 2 by positivity)
  have pair_four_eq_neg_2 : (2 * g + 2) * (2 * (g + 1).factorial) ≤ (M : ℝ) ^ 2 - 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right pair_four_eq_neg_2 residual_vector]

theorem reduced_nonnegative_structure.exists_bounded_evaluation (h : reduced_nonnegative_structure M P) (hM : def_factorial_power_bound g ≤ M) :
    ∃ b, 1 / 2 ≤ ‖theta_series_with_shift_gaussian_theta_transformations_3 M P.1 P.2 b‖ := by
  obtain ⟨Ω, z⟩ := P
  have sym_implies : symmetric_positive_definite_imaginary Ω := h.reduced.symm_implies
  have omega1_relation : M ≠ 0 := ((show 0 < def_factorial_power_bound g by unfold def_factorial_power_bound; positivity).trans_le hM).ne'
  obtain ⟨E, hE⟩ := sym_implies.lift_equiv_from_images
  obtain ⟨a, rfl⟩ : ∃ a, affine_transform Ω a = z := hE ▸ E.surjective z
  have := NeZero.mk omega1_relation
  obtain ⟨b, hb⟩ := Finite.exists_max fun b : connected_decomposition_group_action (Fin g) M => ‖theta_series_with_shift_gaussian_theta_transformations_3 M Ω (affine_transform Ω a) b‖
  refine ⟨b, ?_⟩
  obtain ⟨u, u1, hu⟩ := matrix_coefficient_decomposition_matrix_quadratic_forms omega1_relation a 0
  have one : exp_growth_bound_matrix_quadratic_forms fun _ : Fin g → ℝ => 1 := option_elim_has_property none
  have e := hu Ω _ _ h.reduced.gen_set_at_j one
  have hs := h.reduced.gen_set_at_j.summable_shifted_product one omega1_relation a.2 a.1
  simp only [theta_series_sum_matrix_quadratic_forms, Pi.zero_apply, Int.cast_zero, zero_div, add_zero, one_mul] at e hs
  set G := Real.exp (-(Real.pi * imaginary_quadratic_form_matrix_quadratic_forms Ω a.1)) with hG
  have quaternion_complex_linear_matrix : 0 < G := Real.exp_pos _
  have up (c : connected_decomposition_group_action (Fin g) M) : ‖power_sum_x Ω (a + scaled_base_point c) fun _ => 1‖ = G * ‖theta_series_with_shift_gaussian_theta_transformations_3 M Ω (affine_transform Ω a) c‖ := by
    have k := congrArg norm (up_decomposition_additive sym_implies a (scaled_base_point c) none)
    rw [as_matrix_quadratic_forms, norm_mul, exp_norm_eq_one, one_mul] at k
    rw [theta_series_modular_reduction (P := (Ω, affine_transform Ω a)) sym_implies, norm_mul, basis_vector_norm_one, one_mul]
    refine k.trans ?_
    simp [complex_exp_norm_complex_exponential_fundamentals, hG, affine_transform, imaginary_quadratic_form_matrix_quadratic_forms, embed_real_to_complex_complex_exponential_fundamentals, dotProduct, mulVec, im_sum]
  have primrec_snd_unpair : ‖∑' n : Fin g → ℤ, gaussian_kernel Ω a.2 fun i => a.1 i + M * n i‖ ≤ G * ‖theta_series_with_shift_gaussian_theta_transformations_3 M Ω (affine_transform Ω a) b‖ := by
    rw [← e]
    refine (norm_sum_le_of_le _ fun c _ => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((up c).trans_le (mul_le_mul_of_nonneg_left (hb c) quaternion_complex_linear_matrix.le)) (norm_nonneg _))).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (by positivity) u1
  obtain ⟨h1, h2⟩ := summable_exp_neg_abs_shift_bound (0 : Fin g → ℝ)
  simp only [Pi.zero_apply, zero_add, Fintype.card_fin] at h1 h2
  have witt_vector_generator_root_height_bounds_3_2 := tsum_of_norm_bounded (h1.hasSum.mul_left (G * Real.exp (-(2 * g + 1))))
    (f := fun n => if n = 0 then 0 else gaussian_kernel Ω a.2 fun i => a.1 i + M * n i) fun n => by
      split_ifs with hn
      · rw [norm_zero]
        positivity
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
      have ceiling_quotient_formula : 1 ≤ ∑ i, |(n i : ℝ)| := le_trans (by exact_mod_cast Int.one_le_abs hi)
        (Finset.single_le_sum (fun j _ => abs_nonneg (n j : ℝ)) (Finset.mem_univ i))
      have degree_formula_local_embedding_approximation := h.scaled_integer_sum_lower_bound hM n
      have unit_shift_lemma := mul_le_mul_of_nonneg_left ceiling_quotient_formula (show (0 : ℝ) ≤ 2 * g + 1 by positivity)
      rw [norm_eq_exp_neg_pi_times, symmetric_function_shift_identity sym_implies.1, hG, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ Real.pi by linarith [Real.pi_gt_three])
        (le_trans (by positivity) degree_formula_local_embedding_approximation)]
  have u4 : Real.exp (-(2 * g + 1)) * 4 ^ g ≤ 1 / 2 := by
    have k : (2 : ℝ) ^ (2 * g + 1) ≤ Real.exp 1 ^ (2 * g + 1) :=
      pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) _
    rw [Real.exp_one_pow, pow_succ, pow_mul] at k
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    norm_num at k ⊢
    linarith
  rw [hs.tsum_eq_add_tsum_ite 0] at primrec_snd_unpair
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero] at primrec_snd_unpair
  have h_snd_bound := (norm_le_add_norm_add _ _).trans (add_le_add primrec_snd_unpair (witt_vector_generator_root_height_bounds_3_2.trans
    (mul_le_mul_of_nonneg_left h2 (by positivity))))
  rw [norm_eq_exp_neg_pi_times, ← hG, mul_assoc] at h_snd_bound
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left u4 quaternion_complex_linear_matrix.le]) quaternion_complex_linear_matrix

theorem witt_polynomial_data.derivative_uniqueness_implies_zero (h : witt_polynomial_data P.1) (hM : def_factorial_power_bound g ≤ M) (hQ : Q.1.IsSymm) {c d : ℂ}
    (hc : ∀ b, HasDerivAt (fun t : ℂ => evaluation_map_matrix_quadratic_forms M (P + t • Q) (.inl b)) (c * evaluation_map_matrix_quadratic_forms M P (.inl b)) 0)
    (hd : ∀ b, HasDerivAt (fun t : ℂ => evaluation_map_matrix_quadratic_forms M (P + t • Q) (.inr b)) (d * evaluation_map_matrix_quadratic_forms M P (.inr b)) 0) :
    Q = 0 := by
  obtain ⟨Ω, z⟩ := P
  obtain ⟨D, w⟩ := Q
  have sym_implies : symmetric_positive_definite_imaginary Ω := h.symm_implies
  have phase (b : connected_decomposition_group_action (Fin g) M) : bilinear_form_evaluation_matrix_quadratic_forms b ≠ 0 := complex_exp_ne_zero_complex_exponential_fundamentals _
  obtain rfl : D = 0 := h.symmetric_perturbation_is_zero hM hQ (c := c) fun b => by
    have k : HasDerivAt (fun t : ℂ => theta_series_zero_linear_term M (Ω + t • D) b) (c * theta_series_zero_linear_term M Ω b) 0 := hc b
    simp only [fun t : ℂ => twisted_eval_symmetric_case (sym_implies.1.add (hQ.smul t)) b,
      twisted_eval_symmetric_case sym_implies.1] at k
    simpa only [mul_left_comm c, inv_mul_cancel_left₀ (phase b)] using k.const_mul (bilinear_form_evaluation_matrix_quadratic_forms b)⁻¹
  obtain ⟨E, hE⟩ := sym_implies.lift_equiv_from_images
  obtain ⟨a, rfl⟩ : ∃ a, affine_transform Ω a = z := hE ▸ E.surjective z
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := h.lattice_point_existence_with_exponential_bound hM a
  have hW : (theta_determinant Ω fun i => a + scaled_base_point (J i)) ≠ 0 := fun e => by
    rw [e, norm_zero, mul_zero] at left_kernel_of_one_minus_eps
    exact left_kernel_of_one_minus_eps.not_gt (Real.exp_pos _)
  have zero := eq_zero_of_mulVec_eq_zero hW (v := fun j => j.elim (-(d / (2 * Real.pi * I) + embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ w)) w)
    (funext fun i => mul_left_cancel₀ (complex_exp_ne_zero_complex_exponential_fundamentals (sym (scaled_base_point (J i)) a)) <| by
      have k := hd (J i)
      simp only [evaluation_map_matrix_quadratic_forms, Sum.elim_inr, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
        add_zero] at k
      have e := k.unique (theta_shift_derivative (P := (Ω, affine_transform Ω a)) sym_implies (J i) w)
      simp only [theta_series_modular_reduction (P := (Ω, affine_transform Ω a)) sym_implies, theta_inr_evaluation (P := (Ω, affine_transform Ω a)) sym_implies, Pi.smul_apply,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_left_comm _ (bilinear_form_evaluation_matrix_quadratic_forms (J i)), mul_right_inj' (phase _)] at e
      rw [mulVec, dotProduct, Finset.mul_sum]
      simp only [of_apply, ← mul_assoc, up_decomposition_additive sym_implies]
      simp only [mul_assoc, ← Finset.mul_sum, Fintype.sum_option, Option.elim_none, Option.elim_some, add_mul,
        Finset.sum_add_distrib, mul_left_comm (embed_real_to_complex_complex_exponential_fundamentals a.1 _), Pi.zero_apply, mul_zero]
      refine mul_eq_zero_of_right _ ?_
      rw [dotProduct]
      field_simp
      linear_combination -e)
  exact Prod.ext rfl (funext fun j => congrFun zero (some j))

end matrix_quadratic_forms
