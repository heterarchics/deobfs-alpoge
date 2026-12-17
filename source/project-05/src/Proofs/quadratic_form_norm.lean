import Proofs.symmetric_square_map
import Proofs.theta_series_eisenstein_bound
import Proofs.root_of_unity_sum_2

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex bounded_height_framework.gaussian_theta_transformations

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : matrix_vector_pair g}

private theorem basis_element_norm_one (b : pair_of_fin_functions (Fin g) M) : ‖phase_root_of_unity b‖ = 1 := by
  rw [phase_root_of_unity, complex_map_dot_product, norm_eq_one_matrix_quadratic_forms]

private theorem term_norm_exp_formula (b : phase_space_pair (Fin g)) (l : Fin g → ℤ) :
    ‖complex_exponential_factor (2 * (shifted_polynomial_map b l ⬝ᵥ P.2)) * term P.1 b l‖ =
    Real.exp (-(Real.pi * real_valued_function P fun i => l i + b.1 i)) := by
  rw [norm_mul, term_norm_formula, complex_exp_norm_gaussian_sum_identities, ← Real.exp_add, real_valued_function, imaginary_quadratic_form_matrix_quadratic_forms]
  simp [shifted_polynomial_map, dotProduct, im_sum, mul_add, add_comm]

private theorem operator_norm_bound_matrix_quadratic_forms (e : Bool) (x : Fin g → ℝ) (t : extended_index_type_matrix_quadratic_forms_3 g) :
    ‖basis_expansion_function e (embed_real_to_complex_gaussian_sum_identities x) t‖ ≤ Real.exp (2 * ∑ i, |x i|) := by
  have h0 : 0 ≤ ∑ i, |x i| := by positivity
  have h1 : 1 ≤ Real.exp (∑ i, |x i|) := Real.one_le_exp h0
  have h2 (j) : ‖embed_real_to_complex_gaussian_sum_identities x j‖ ≤ Real.exp (∑ i, |x i|) := option_elim_has_property (some j) x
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

private theorem bounded_below_structure.polynomial_evaluation_norm_bound {R : ℕ} (hM : M ≠ 0) (hR : R ≠ 0) (h : bounded_below_structure M R P)
    (e : Bool)
    (b : pair_of_fin_functions (Fin g) M) (t : extended_index_type_matrix_quadratic_forms_3 g) :
    ‖weighted_series_sum e P.1 P.2 (scale_lattice_point b) t‖ ≤ Real.exp ((g + 4) * R) * 4 ^ g := by
  obtain ⟨h1, h2⟩ := summable_exp_neg_abs_shift_bound (scale_lattice_point b).1
  rw [Fintype.card_fin] at h2
  refine (tsum_of_norm_bounded (h1.hasSum.mul_left (Real.exp ((g + 4) * R))) fun l => ?_).trans (by
    gcongr)
  have poly_f : (0 : ℝ) < R := by positivity
  have k := h.le fun i => M * l i + (b.1 i : ℕ)
  have e1 (i) : ((M * l i + (b.1 i : ℕ) : ℤ) : ℝ) / M = l i + (scale_lattice_point b).1 i := by
    simp only [scale_lattice_point]
    push_cast
    field_simp
  have e2 : shifted_polynomial_map (scale_lattice_point b) l = embed_real_to_complex_gaussian_sum_identities fun i =>
    l i + (scale_lattice_point b).1 i := by
    funext i
    simp [shifted_polynomial_map, embed_real_to_complex_gaussian_sum_identities]
  rw [norm_mul, term_norm_exp_formula, e2]
  refine (mul_le_mul_of_nonneg_right (operator_norm_bound_matrix_quadratic_forms e _ t) (by positivity)).trans ?_
  simp only [e1] at k
  simp only [add_comm ((scale_lattice_point b).1 _)]
  have h3 : 3 * ∑ i, |l i + (scale_lattice_point b).1 i| ≤ 3 * ((∑ i,
    (l i + (scale_lattice_point b).1 i) ^ 2) / R) + g * R := by
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, show (g : ℝ) * R = ∑ _ : Fin g, (R : ℝ) by
      simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs, ← mul_div_assoc, ← sub_le_iff_le_add, le_div_iff₀ poly_f]
    nlinarith [sq_nonneg (2 * |l i + (scale_lattice_point b).1 i| - R)]
  have h4 : 0 ≤ (∑ i, (l i + (scale_lattice_point b).1 i) ^ 2) / R := by positivity
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left k Real.pi_pos.le,
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le h4,
    mul_le_mul_of_nonneg_right Real.pi_lt_four.le poly_f.le]

theorem main_norm_bound_matrix_quadratic_forms (g : ℕ) (hM : M ≠ 0) {R : ℕ} (hR : R ≠ 0) :
    ∀ P : matrix_vector_pair g, valid_kahler_potential P.1 →
    bounded_below_structure M R P → ∀ r t, ‖witt_vector_component M P r t‖ ≤ (3 ^ ((g + 4) * R) * 4 ^ g : ℕ) := by
  refine fun P hP h r t => le_trans (b := Real.exp ((g + 4) * R) * 4 ^ g) ?_ ?_
  swap
  · rw [show ((g + 4) * R : ℝ) = ((g + 4) * R : ℕ) by push_cast; ring, ← Real.exp_one_pow]
    push_cast
    gcongr
    exact Real.exp_one_lt_three.le
  cases r with
  | inl b =>
    rw [eisenstein_series_inl hP, Pi.smul_apply, norm_smul, basis_element_norm_one, one_mul]
    refine bounded_below_structure.polynomial_evaluation_norm_bound (P := (P.1, 0)) hM hR ⟨h.imaginary_part_bound, fun l => ?_⟩ _ _ _
    have := h.imaginary_part_bound fun i => l i / M
    simp only [real_valued_function, imaginary_quadratic_form_matrix_quadratic_forms, Pi.zero_apply, zero_im, mul_zero, Finset.sum_const_zero,
      add_zero, sq]
    rw [one_div_mul_eq_div] at this
    exact (sub_le_self _ R.cast_nonneg).trans this
  | inr b =>
    rw [eisenstein_series_inr hP, Pi.smul_apply, norm_smul, basis_element_norm_one, one_mul]
    exact h.polynomial_evaluation_norm_bound hM hR _ _ _

private theorem product_decomposition_identity_matrix_quadratic_forms (h : valid_kahler_potential Ω) (a c : phase_space_pair (Fin g))
    (j : Option (Fin g)) : complex_exponential_factor (symplectic_form_gaussian_sum_identities c a) * gaussian_sum_kernel Ω (a + c) j =
    complex_exponential_factor (embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a) * (j.elim 0 (fun i =>
      weighted_series_sum true Ω (shifted_momentum Ω a) c (.inl (.inr i))) +
      j.elim 1 (embed_real_to_complex_gaussian_sum_identities a.1) * weighted_series_sum true Ω (shifted_momentum Ω a) c (.inl (.inl true))) := by
  have hs t := (theta_series_summability_3 h.2 true (shifted_momentum Ω a) c t).of_norm
  rw [series_expansion_identity, ← tsum_mul_left]
  simp only [mul_left_comm (complex_exponential_factor (symplectic_form_gaussian_sum_identities c a)), theta_function_shift_identity_matrix_quadratic_forms_3 h.1,
    mul_left_comm _ (complex_exponential_factor (embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a)), tsum_mul_left]
  congr 1
  cases j with
  | none => simp [weighted_series_sum, basis_expansion_function]
  | some i =>
    simp only [Option.elim_some, weighted_series_sum]
    rw [← tsum_mul_left, ← (hs _).tsum_add ((hs _).mul_left _)]
    refine tsum_congr fun l => ?_
    simp only [basis_expansion_function, shifted_polynomial_map, embed_real_to_complex_gaussian_sum_identities, Prod.fst_add, Pi.add_apply, ofReal_add,
      ite_true]
    ring

private theorem theta_series_expansion_matrix_quadratic_forms_6 (h : valid_kahler_potential P.1) (b : pair_of_fin_functions (Fin g) M) :
    theta_series_shifted_gaussian_theta_transformations M P.1 P.2 b = phase_root_of_unity b * weighted_series_sum true P.1 P.2 (scale_lattice_point b)
      (.inl (.inl true)) :=
  congrFun (eisenstein_series_inr h b) (.inl (.inl true))

private theorem symmetric_quadratic_form_additivity (h : Ω.IsSymm) (a : phase_space_pair (Fin g)) (x : Fin g → ℝ) :
    (imaginary_quadratic_form_matrix_quadratic_forms Ω fun i => a.1 i + x i) = imaginary_quadratic_form_matrix_quadratic_forms Ω a.1 + real_valued_function (Ω, shifted_momentum Ω a) x := by
  have e (i) : (shifted_momentum Ω a i).im = (Ω.map im *ᵥ a.1) i := by
    simp [shifted_momentum, embed_real_to_complex_gaussian_sum_identities, mulVec, dotProduct, im_sum]
  have s : a.1 ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ a.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  change imaginary_quadratic_form_matrix_quadratic_forms Ω (a.1 + x) = _
  simp only [real_valued_function, imaginary_quadratic_form_matrix_quadratic_forms, e, mulVec_add, add_dotProduct, dotProduct_add, s]
  rw [two_mul, ← dotProduct]
  ring

private theorem reduced_nonnegative_structure.sum_abs_bound_by_lattice_norm (h : reduced_nonnegative_structure M P) (hM : def_factorial_power_bound g ≤ M)
    (n : Fin g → ℤ) :
    (2 * g + 2) * ∑ i, |(n i : ℝ)| ≤ real_valued_function P fun i => M * n i := by
  have f1 : (1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have m : 16 * ((g + 2) * (g + 1).factorial : ℝ) ≤ M := by
    have : 2 ^ 4 ≤ 2 ^ (g + 4) := Nat.pow_le_pow_right two_pos (Nat.le_add_left 4 g)
    exact_mod_cast (Nat.mul_le_mul_right _ this).trans hM
  have g_at_base : (0 : ℝ) ≤ g := g.cast_nonneg
  have double_poly_map : (2 : ℝ) ≤ M := by nlinarith
  have k := h.nonneg n
  have e (c : ℝ) : (real_valued_function P fun i => c * n i) =
      c ^ 2 * imaginary_quadratic_form_matrix_quadratic_forms P.1 (fun i => n i) + 2 * (c * ∑ i, n i * (P.2 i).im) := by
    change real_valued_function P (c • fun i => (n i : ℝ)) = _
    simp only [real_valued_function, imaginary_quadratic_form_matrix_quadratic_forms, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Pi.smul_apply, mul_assoc,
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
  rw [mul_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by
    positivity), one_pow, one_mul, mul_left_comm, sq,
    mul_assoc, mul_inv_cancel_left₀ (by positivity)] at degree_formula_local_embedding_approximation
  have unit_shift_lemma := mul_le_mul_of_nonneg_left (b.trans a) (show (0 : ℝ) ≤ 2 * g + 2 by positivity)
  have pair_four_eq_neg_2 : (2 * g + 2) * (2 * (g + 1).factorial) ≤ (M : ℝ) ^ 2 - 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right pair_four_eq_neg_2 residual_vector]

theorem reduced_nonnegative_structure.existence_large_norm_shift (h : reduced_nonnegative_structure M P) (hM : def_factorial_power_bound g ≤ M) :
    ∃ b, 1 / 2 ≤ ‖theta_series_shifted_gaussian_theta_transformations M P.1 P.2 b‖ := by
  obtain ⟨Ω, z⟩ := P
  have sym_implies : valid_kahler_potential Ω := h.reduced.symmetric_implies
  have omega1_relation : M ≠ 0 := ((show 0 < def_factorial_power_bound g by unfold def_factorial_power_bound; positivity).trans_le hM).ne'
  obtain ⟨E, hE⟩ := sym_implies.hermitian_positive_definite_diagonalization
  obtain ⟨a, rfl⟩ : ∃ a, shifted_momentum Ω a = z := hE ▸ E.surjective z
  have := NeZero.mk omega1_relation
  obtain ⟨b, hb⟩ :=
    Finite.exists_max fun b : pair_of_fin_functions (Fin g) M => ‖theta_series_shifted_gaussian_theta_transformations M Ω (shifted_momentum Ω a) b‖
  refine ⟨b, ?_⟩
  obtain ⟨u, u1, hu⟩ := bounded_coefficient_matrix_approximation omega1_relation a 0
  have one : exp_growth_bound_matrix_quadratic_forms fun _ : Fin g → ℝ => 1 := option_elim_has_property none
  have e := hu Ω _ _ h.reduced.gen_set_at_j one
  have hs := h.reduced.gen_set_at_j.summable_shifted_product one omega1_relation a.2 a.1
  simp only [theta_series_sum_matrix_quadratic_forms, Pi.zero_apply, Int.cast_zero, zero_div, add_zero, one_mul] at e hs
  set G := Real.exp (-(Real.pi * imaginary_quadratic_form_matrix_quadratic_forms Ω a.1)) with hG
  have quaternion_complex_linear_matrix : 0 < G := Real.exp_pos _
  have up (c : pair_of_fin_functions (Fin g) M) :
    ‖bilinear_phase_function Ω (a + scale_lattice_point c) fun _ =>
    1‖ = G * ‖theta_series_shifted_gaussian_theta_transformations M Ω (shifted_momentum Ω a) c‖ := by
    have k := congrArg norm (product_decomposition_identity_matrix_quadratic_forms sym_implies a (scale_lattice_point c) none)
    rw [partial_theta_as, norm_mul, norm_eq_one_matrix_quadratic_forms, one_mul] at k
    rw [theta_series_expansion_matrix_quadratic_forms_6 (P := (Ω, shifted_momentum Ω a)) sym_implies, norm_mul, basis_element_norm_one, one_mul]
    refine k.trans ?_
    simp [complex_exp_norm_gaussian_sum_identities, hG, shifted_momentum, imaginary_quadratic_form_matrix_quadratic_forms, embed_real_to_complex_gaussian_sum_identities, dotProduct, mulVec, im_sum]
  have primrec_snd_unpair : ‖∑' n :
    Fin g → ℤ, quadratic_form_complex_matrix_quadratic_forms Ω a.2 fun i =>
    a.1 i + M * n i‖ ≤ G * ‖theta_series_shifted_gaussian_theta_transformations M Ω (shifted_momentum Ω a) b‖ := by
    rw [← e]
    refine (norm_sum_le_of_le _ fun c _ => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((up c).trans_le (mul_le_mul_of_nonneg_left (hb c) quaternion_complex_linear_matrix.le)) (norm_nonneg _))).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (by positivity) u1
  obtain ⟨h1, h2⟩ := summable_exp_neg_abs_shift_bound (0 : Fin g → ℝ)
  simp only [Pi.zero_apply, zero_add, Fintype.card_fin] at h1 h2
  have witt_vector_generator_root_height_bounds_3_2 := tsum_of_norm_bounded (h1.hasSum.mul_left (G * Real.exp (-(2 * g + 1))))
    (f := fun n => if n = 0 then 0 else quadratic_form_complex_matrix_quadratic_forms Ω a.2 fun i => a.1 i + M * n i) fun n => by
      split_ifs with hn
      · rw [norm_zero]
        positivity
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
      have ceiling_quotient_formula : 1 ≤ ∑ i, |(n i : ℝ)| := le_trans (by exact_mod_cast Int.one_le_abs hi)
        (Finset.single_le_sum (fun j _ => abs_nonneg (n j : ℝ)) (Finset.mem_univ i))
      have degree_formula_local_embedding_approximation := h.sum_abs_bound_by_lattice_norm hM n
      have unit_shift_lemma := mul_le_mul_of_nonneg_left ceiling_quotient_formula (show (0 : ℝ) ≤ 2 * g + 1 by positivity)
      rw [norm_of_theta_function_matrix_quadratic_forms, symmetric_quadratic_form_additivity sym_implies.1, hG, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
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
  rw [norm_of_theta_function_matrix_quadratic_forms, ← hG, mul_assoc] at h_snd_bound
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left u4 quaternion_complex_linear_matrix.le]) quaternion_complex_linear_matrix

theorem hermite_reduction_conditions.derivative_eigenvalue_implies_zero (h : hermite_reduction_conditions P.1) (hM : def_factorial_power_bound g ≤ M)
    (hQ : Q.1.IsSymm) {c d : ℂ}
    (hc : ∀ b, HasDerivAt (fun t : ℂ => evaluation_map_matrix_quadratic_forms M (P + t • Q) (.inl b))
      (c * evaluation_map_matrix_quadratic_forms M P (.inl b)) 0)
    (hd : ∀ b, HasDerivAt (fun t : ℂ => evaluation_map_matrix_quadratic_forms M (P + t • Q) (.inr b))
      (d * evaluation_map_matrix_quadratic_forms M P (.inr b)) 0) :
    Q = 0 := by
  obtain ⟨Ω, z⟩ := P
  obtain ⟨D, w⟩ := Q
  have sym_implies : valid_kahler_potential Ω := h.symmetric_implies
  have phase (b : pair_of_fin_functions (Fin g) M) : phase_root_of_unity b ≠ 0 := complex_exp_never_zero _
  obtain rfl : D = 0 := h.symmetric_matrix_is_zero hM hQ (c := c) fun b => by
    have k : HasDerivAt (fun t : ℂ => theta_series_zero_linear_term M (Ω + t • D) b) (c * theta_series_zero_linear_term M Ω b) 0 :=
      hc b
    simp only [fun t : ℂ => auxiliary_function_symm (sym_implies.1.add (hQ.smul t)) b,
      auxiliary_function_symm sym_implies.1] at k
    simpa only [mul_left_comm c, inv_mul_cancel_left₀ (phase b)] using k.const_mul (phase_root_of_unity b)⁻¹
  obtain ⟨E, hE⟩ := sym_implies.hermitian_positive_definite_diagonalization
  obtain ⟨a, rfl⟩ : ∃ a, shifted_momentum Ω a = z := hE ▸ E.surjective z
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := h.approximation_lower_bound_exp hM a
  have hW : (determinant_of_submatrix Ω fun i => a + scale_lattice_point (J i)) ≠ 0 := fun e => by
    rw [e, norm_zero, mul_zero] at left_kernel_of_one_minus_eps
    exact left_kernel_of_one_minus_eps.not_gt (Real.exp_pos _)
  have zero := eq_zero_of_mulVec_eq_zero hW (v := fun j =>
    j.elim (-(d / (2 * Real.pi * I) + embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ w)) w)
    (funext fun i => mul_left_cancel₀ (complex_exp_never_zero (symplectic_form_gaussian_sum_identities (scale_lattice_point (J i)) a))
      <| by
      have k := hd (J i)
      simp only [evaluation_map_matrix_quadratic_forms, Sum.elim_inr, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_zero,
        add_zero] at k
      have e := k.unique (has_deriv_at_shifted_sum (P := (Ω, shifted_momentum Ω a)) sym_implies (J i) w)
      simp only [theta_series_expansion_matrix_quadratic_forms_6 (P := (Ω, shifted_momentum Ω a)) sym_implies,
        eisenstein_series_inr (P := (Ω, shifted_momentum Ω a)) sym_implies, Pi.smul_apply,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_left_comm _ (phase_root_of_unity (J i)),
          mul_right_inj' (phase _)] at e
      rw [mulVec, dotProduct, Finset.mul_sum]
      simp only [of_apply, ← mul_assoc, product_decomposition_identity_matrix_quadratic_forms sym_implies]
      simp only [mul_assoc, ← Finset.mul_sum, Fintype.sum_option, Option.elim_none,
        Option.elim_some, add_mul,
        Finset.sum_add_distrib, mul_left_comm (embed_real_to_complex_gaussian_sum_identities a.1 _), Pi.zero_apply, mul_zero]
      refine mul_eq_zero_of_right _ ?_
      rw [dotProduct]
      field_simp
      linear_combination -e)
  exact Prod.ext rfl (funext fun j => congrFun zero (some j))

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex bounded_height_framework.gaussian_theta_transformations

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : matrix_vector_pair g}

theorem block_det_condition.one_2 : block_det_condition 1 (1 : Matrix (extended_index_type_matrix_quadratic_forms_3 g) (extended_index_type_matrix_quadratic_forms_3 g) ℂ) := by
  exact ⟨0, 1, 0, 1, by rw [fromBlocks_one, fromBlocks_one], by simp, by simp⟩

theorem block_det_condition.mul {c d : ℂ} {A B : Matrix (extended_index_type_matrix_quadratic_forms_3 g) (extended_index_type_matrix_quadratic_forms_3 g) ℂ}
    (hA : block_det_condition c A)
    (hB : block_det_condition d B) : block_det_condition (c * d) (A * B) := by
  obtain ⟨X, A, Y, Z, rfl, hA, morphism_evaluation_at_points⟩ := hA
  obtain ⟨X', A', Y', Z', rfl, hA', hZ'⟩ := hB
  refine ⟨X' + X * A', A * A', fromBlocks 1 X 0 A * Y' + Y * Z', Z * Z', ?_, ?_, ?_⟩
  · rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
    rfl
  · rw [det_mul, mul_pow, mul_pow, hA, hA']
  · rw [det_mul, mul_pow, mul_pow, morphism_evaluation_at_points, hZ']

private theorem matrix_vector_product_expansion_matrix_quadratic_forms (h : valid_kahler_potential Ω) (e : Bool) (z : Fin g →
    ℂ) (b : phase_space_pair (Fin g))
    (B : Matrix (extended_index_type_matrix_quadratic_forms_3 g) (extended_index_type_matrix_quadratic_forms_3 g) ℂ) (t : extended_index_type_matrix_quadratic_forms_3 g) :
      (weighted_series_sum e Ω z b ᵥ* B) t =
      ∑' l, (basis_expansion_function e (shifted_polynomial_map b l) ᵥ* B) t *
        (complex_exponential_factor (2 * (shifted_polynomial_map b l ⬝ᵥ z)) * term Ω b l) := by
  rw [vecMul, dotProduct]
  simp only [weighted_series_sum, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum fun s _ =>
    (theta_series_summability_3 h.2 e z b s).of_norm.mul_right _]
  refine tsum_congr fun l => ?_
  change _ = (∑ s, basis_expansion_function e (shifted_polynomial_map b l) s * B s t) * _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => mul_right_comm _ _ _

theorem unipotent_basis_existence (h : valid_kahler_potential Ω) (z : Fin g → ℂ) (a : phase_space_pair (Fin g)) :
    ∃ (d : ℂ) (B : Matrix _ _ ℂ), d ≠ 0 ∧
    block_det_condition 1 B ∧ ∀ b, weighted_series_sum false Ω 0 b = weighted_series_sum false Ω 0 b ᵥ* B ∧
      weighted_series_sum true Ω (z + shifted_momentum Ω a) b = (d * complex_exponential_factor (symplectic_form_gaussian_sum_identities b a)) • weighted_series_sum true
        Ω z (a + b) ᵥ* B := by
  let α := embed_real_to_complex_gaussian_sum_identities a.1
  let B : Matrix (extended_index_type_matrix_quadratic_forms_3 g) (extended_index_type_matrix_quadratic_forms_3 g) ℂ := fromBlocks
    (fromBlocks 1 (of fun e j => if e then -α j else 0) 0 1)
    (of fun r p => r.elim (fun e => if e then α p.1.1 * α p.1.2 else 0) fun j =>
      -(if j = p.1.1 then α p.1.2 else 0) - if j = p.1.2 then α p.1.1 else 0) 0 1
  have h₁ : ∀ x, basis_expansion_function false x ᵥ* B = basis_expansion_function false x := fun x => by
    funext t
    rcases t with (_ | _) | j | p <;> simp [B, vecMul, dotProduct, basis_expansion_function, one_apply]
  have h₂ : ∀ x, basis_expansion_function true (α + x) ᵥ* B = basis_expansion_function true x := fun x => by
    funext t
    rcases t with (e | j) | p
    · cases e <;> simp [B, vecMul, dotProduct, basis_expansion_function]
    · simp [B, vecMul, dotProduct, basis_expansion_function, one_apply]
    · simp [B, vecMul, dotProduct, basis_expansion_function, one_apply, mul_sub]
      ring
  refine ⟨complex_exponential_factor (-(α ⬝ᵥ shifted_momentum Ω a) - 2 * (α ⬝ᵥ z)), B, complex_exp_never_zero _, ⟨_, _, _, _, rfl, by
    simp, by simp⟩,
    fun b => ⟨funext fun t => ?_, funext fun t => ?_⟩⟩
  · simp only [matrix_vector_product_expansion_matrix_quadratic_forms h, h₁, weighted_series_sum]
  · rw [Pi.smul_apply, matrix_vector_product_expansion_matrix_quadratic_forms h, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have e₁ : shifted_polynomial_map (a + b) l = α + shifted_polynomial_map b l :=
      funext fun i => by simp [shifted_polynomial_map, embed_real_to_complex_gaussian_sum_identities, α]; ring
    have e₂ : complex_exponential_factor (2 * (shifted_polynomial_map b l ⬝ᵥ (z + shifted_momentum Ω a))) = complex_exponential_factor
      (-(α ⬝ᵥ shifted_momentum Ω a) - 2 * (α ⬝ᵥ z)) *
        complex_exponential_factor (2 * ((α + shifted_polynomial_map b l) ⬝ᵥ z)) * (complex_exponential_factor (α ⬝ᵥ shifted_momentum Ω a) * complex_exponential_factor
          (2 * (shifted_polynomial_map b l ⬝ᵥ shifted_momentum Ω a))) := by
      simp only [← is_additive_to_multiplicative, add_dotProduct, dotProduct_add]
      congr 1
      ring
    rw [e₁, h₂, e₂]
    linear_combination (-(basis_expansion_function true (shifted_polynomial_map b l) t * complex_exponential_factor (-(α ⬝ᵥ shifted_momentum Ω a) - 2 *
      (α ⬝ᵥ z)) *
      complex_exponential_factor (2 * ((α + shifted_polynomial_map b l) ⬝ᵥ z)))) * theta_function_shift_identity_matrix_quadratic_forms_3 h.1 b a l

theorem symmetry_data_matrix_quadratic_forms_3.scaled_congruence_condition.eigenvalue_unipotent_transfer {W : Matrix (Fin g) (Fin g) ℂ} {T : symmetry_data_matrix_quadratic_forms_3 (Fin g)} {κ : ℂ}
    (h : T.scaled_congruence_condition Ω W κ) (sym_implies : valid_kahler_potential Ω) (hW : valid_kahler_potential W) :
      ∃ B, block_det_condition κ B ∧ ∀ e c, weighted_series_sum e Ω 0 c =
      (κ * complex_exponential_factor (symplectic_form_gaussian_sum_identities (scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) (T.map c))) • weighted_series_sum e W 0
        (T.map c + scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  obtain ⟨Z, morphism_evaluation_at_points, hq⟩ := bilinear_factorization_existence A
  choose δ hδ using h.theta_sum_decomposition_matrix_quadratic_forms sym_implies hW hper
  refine ⟨_, ⟨0, A, of fun r p => r.elim (fun _ => δ p.1.1 p.1.2) fun _ => 0, Z, rfl, hA, ?_⟩,
    fun e c => funext fun t => ?_⟩
  · rw [morphism_evaluation_at_points, pow_right_comm, hA, pow_mul]
  have null : ∀ {U : Matrix (Fin g) (Fin g) ℂ}, valid_kahler_potential U → ∀ b, ∑' l,
    term U b l = gauss_sum_shifted U b := fun hU b => by
    simp [← theta_none_identity hU.1, series_expansion_identity]
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e' | j) | p
  · cases e <;> cases e' <;>
      simp [vecMul, dotProduct, weighted_series_sum, basis_expansion_function, complex_exp_zero, null sym_implies, null hW, h.2.2 c,
        gauss_kernel_twist, mul_assoc]
  · cases e
    · simp [vecMul, dotProduct, weighted_series_sum, basis_expansion_function]
    · simpa [vecMul, dotProduct, weighted_series_sum, basis_expansion_function, complex_exp_zero,
        series_expansion_identity] using h.theta_transformation_law_matrix_quadratic_forms sym_implies hW hper c j
  · have s₁ := (summable_product_times_term hW.2 (T.map c + scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) []).of_norm.mul_left
      (δ p.1.1 p.1.2)
    have s₂ := summable_sum (s := Finset.univ) fun (q : upper_triangle_indices g) _ =>
      (summable_product_times_term hW.2 (T.map c + scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) [q.1.1, q.1.2]).of_norm.mul_left
        (Z q p)
    have e₁ := hδ p.1.1 p.1.2 c _ rfl
    rw [← null hW, mul_comm _ (δ _ _), ← tsum_mul_left, ← Summable.tsum_add (by simpa using s₁)
      (s₂.congr fun l => by
        rw [hq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ => by
          simp only [List.map, List.prod_cons, List.prod_nil]; ring)] at e₁
    rw [matrix_vector_product_expansion_matrix_quadratic_forms hW]
    simp only [weighted_series_sum, basis_expansion_function, dotProduct_zero, mul_zero, complex_exp_zero, one_mul, e₁,
      ← add_mul, hq]
    congr 1
    refine tsum_congr fun l => ?_
    cases e <;> simp [vecMul, dotProduct, basis_expansion_function]

end matrix_quadratic_forms

end
