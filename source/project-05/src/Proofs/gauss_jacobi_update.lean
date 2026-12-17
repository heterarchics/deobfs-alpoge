import Proofs.gaussian_sum_bilinear_identities
import Proofs.quadratic_form_symmetry
import Proofs.phase_equivalence_matrices

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

noncomputable def gauss_jacobi_update_col (i : ν) (W : Matrix ν ν ℂ) : Matrix ν ν ℂ :=
  (1 : Matrix ν ν ℂ).updateCol i fun j => (if j = i then 1 else -W j i) / W i i

omit [Fintype ν] in
private theorem function_update_as_add_single_matrix_quadratic_forms_3 {R : Type} [AddCommGroup R] (x : ν → R) (i : ν) (s : R) :
    Function.update x i s = x + Pi.single i (s - x i) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private theorem update_preserves_bilinear_form (i : ν) (a b : phase_space_pair ν) :
    symplectic_form_gaussian_sum_identities (Function.update a.1 i (-a.2 i), Function.update a.2 i (a.1 i))
      (Function.update b.1 i (-b.2 i), Function.update b.2 i (b.1 i)) = symplectic_form_gaussian_sum_identities a b := by
  simp only [symplectic_form_gaussian_sum_identities, function_update_as_add_single_matrix_quadratic_forms_3, add_dotProduct, dotProduct_add,
    single_dotProduct, dotProduct_single,
    Pi.add_apply, Pi.single_eq_same]
  ring

def coordinate_swap_equiv (i : ν) : symmetry_data_matrix_quadratic_forms_3 ν where
  map :=
    { toFun a := (Function.update a.1 i (-a.2 i), Function.update a.2 i (a.1 i))
      invFun a := (Function.update a.1 i (a.2 i), Function.update a.2 i (-a.1 i))
      map_add' := fun a b => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, add_comm]
      map_smul' := fun c a => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h]
      left_inv := fun a => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h]
      right_inv := fun a => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h] }
  pair_to_index := 0
  h_energy_surjective l := ⟨(Function.update l.1 i (-l.2 i), Function.update l.2 i (l.1 i)), by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, cast_integer_to_real_pair]⟩
  sym_inv_x l := ⟨(Function.update l.1 i (l.2 i), Function.update l.2 i (-l.1 i)), by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, cast_integer_to_real_pair]⟩
  sym_map := update_preserves_bilinear_form i

omit [Fintype ν] [DecidableEq ν] in
theorem diagonal_imaginary_positive (h : valid_kahler_potential W) (i : ν) : 0 < (W i i).im := by
  simpa using h.2.diag_pos (i := i)

omit [Fintype ν] [DecidableEq ν] in
theorem positive_def_diagonal_nonzero (h : valid_kahler_potential W) (i : ν) : W i i ≠ 0 := fun h0 => by
  simpa [h0] using diagonal_imaginary_positive h i

theorem inverse_matrix_det_formula (i : ν) (W : Matrix ν ν ℂ) : (gauss_jacobi_update_col i W).det = 1 / W i i := by
  rw [gauss_jacobi_update_col, ← cramer_apply, cramer_one]
  simp

theorem inverse_matrix_matvec_entry (i : ν) (W : Matrix ν ν ℂ) (z : ν → ℂ) (j : ν) :
    (gauss_jacobi_update_col i W *ᵥ z) j = if j = i then z i / W i i else z j - W j i * z i / W i i := by
  have : (gauss_jacobi_update_col i W *ᵥ z) j =
      Function.update ((1 : Matrix ν ν ℂ) j) i ((if j = i then 1 else -W j i) / W i i) ⬝ᵥ z := rfl
  rw [this, function_update_as_add_single_matrix_quadratic_forms_3, add_dotProduct, single_dotProduct]
  have h1 : (1 : Matrix ν ν ℂ) j ⬝ᵥ z = z j := congrFun (one_mulVec z) j
  rw [h1]
  by_cases h : j = i
  · subst h; simp; ring
  · simp [h]; ring

theorem minor_schur_complement_update (W : Matrix ν ν ℂ) {i : ν} {x : ν → ℂ} (hx : x i = 0) (s : ℂ) :
    matrix_invert_step i W *ᵥ Function.update x i s =
      Function.update (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) i
        (((W *ᵥ x) i - s) / W i i) := by
  rw [function_update_as_add_single_matrix_quadratic_forms_3 x, mulVec_add, hx, sub_zero]
  funext j
  by_cases hj : j = i
  · subst hj
    have : (matrix_invert_step j W *ᵥ x) j = (W *ᵥ x) j / W j j := by
      simp only [mulVec, dotProduct, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = j
      · simp [hk, hx]
      · simp [matrix_invert_step, hk]; ring
    rw [Pi.add_apply, this]
    simp [matrix_invert_step]; ring
  · have : (matrix_invert_step i W *ᵥ x) j = (W *ᵥ x) j - W j i * (W *ᵥ x) i / W i i := by
      simp only [mulVec, dotProduct, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = i
      · simp [hk, hx]
      · simp [matrix_invert_step, hk, hj]; ring
    rw [Pi.add_apply, this]
    simp [matrix_invert_step, hj]; ring

theorem minor_map_mulvec_commute (h : valid_kahler_potential W) (i : ν) (a : phase_space_pair ν) :
    shifted_momentum (matrix_invert_step i W) ((coordinate_swap_equiv i).map a) = gauss_jacobi_update_col i W *ᵥ shifted_momentum W
      a := by
  have hτ := positive_def_diagonal_nonzero h i
  have hx : Function.update (embed_real_to_complex_gaussian_sum_identities a.1) i 0 i = 0 := Function.update_self ..
  have e1 : embed_real_to_complex_gaussian_sum_identities ((coordinate_swap_equiv i).map a).1 = Function.update
    (Function.update (embed_real_to_complex_gaussian_sum_identities a.1) i 0) i (-(a.2 i : ℂ)) := by
    funext j; by_cases hj : j = i <;> simp [hj, embed_real_to_complex_gaussian_sum_identities, coordinate_swap_equiv]
  have e2 : embed_real_to_complex_gaussian_sum_identities ((coordinate_swap_equiv i).map a).2 = Function.update (embed_real_to_complex_gaussian_sum_identities a.2) i
    (a.1 i : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, embed_real_to_complex_gaussian_sum_identities, coordinate_swap_equiv]
  have eval_rename_sum_inr_eq_aeval_map (j : ν) :
    (W *ᵥ Function.update (embed_real_to_complex_gaussian_sum_identities a.1) i 0) j = (W *ᵥ embed_real_to_complex_gaussian_sum_identities a.1) j - W j i * a.1
    i := by
    rw [function_update_as_add_single_matrix_quadratic_forms_3, mulVec_add]
    simp [embed_real_to_complex_gaussian_sum_identities]; ring
  funext j
  rw [inverse_matrix_matvec_entry, shifted_momentum, e1, e2, minor_schur_complement_update W hx]
  by_cases hj : j = i
  · subst hj
    simp only [shifted_momentum, Pi.add_apply, Function.update_self, eval_rename_sum_inr_eq_aeval_map, ite_true, embed_real_to_complex_gaussian_sum_identities]
    field_simp; ring
  · simp only [shifted_momentum, Pi.add_apply, Function.update_of_ne hj, eval_rename_sum_inr_eq_aeval_map, hj, ite_false,
      embed_real_to_complex_gaussian_sum_identities]
    field_simp; ring

omit [Fintype ν] in
private theorem minor_preserves_symmetry (h : W.IsSymm) (i : ν) : (matrix_invert_step i W).IsSymm := by
  refine IsSymm.ext fun j k => ?_
  by_cases hj : j = i <;> by_cases hk :
    k = i <;> simp [matrix_invert_step, hj, hk, h.apply i, h.apply j k, mul_comm]

theorem quadratic_form_minor_update (h : valid_kahler_potential W) {i : ν} {x : ν →
    ℂ} (hx : x i = 0) (s : ℂ) :
    Function.update x i s ⬝ᵥ matrix_invert_step i W *ᵥ Function.update x i s =
      x ⬝ᵥ W *ᵥ x - ((W *ᵥ x) i - s) ^ 2 / W i i := by
  have e : x ⬝ᵥ (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) =
      x ⬝ᵥ W *ᵥ x - (W *ᵥ x) i * ((W *ᵥ x) i - s) / W i i := by
    conv_rhs => rw [mul_div_assoc, show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, Finset.sum_mul,
      ← show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [h.1.apply i j]; ring
  rw [minor_schur_complement_update W hx, function_update_as_add_single_matrix_quadratic_forms_3 x, add_dotProduct, single_dotProduct,
    Function.update_self,
    function_update_as_add_single_matrix_quadratic_forms_3, dotProduct_add, dotProduct_single, e, hx]
  ring

theorem minor_preserves_positive_definite (h : valid_kahler_potential W) (i : ν) :
    valid_kahler_potential (matrix_invert_step i W) := by
  have hs := minor_preserves_symmetry h.1 i
  have hτ := positive_def_diagonal_nonzero h i
  have hp := diagonal_imaginary_positive h i
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx0 => ?_⟩
  · exact IsHermitian.ext fun j k => by simp [hs.apply j k]
  have form (Ω : Matrix ν ν ℂ) (y : ν → ℝ) :
    star y ⬝ᵥ Ω.map im *ᵥ y = (embed_real_to_complex_gaussian_sum_identities y ⬝ᵥ Ω *ᵥ embed_real_to_complex_gaussian_sum_identities y).im := by
    rw [dot_product_im_of_real_complex, imag_part_omega_map, star_trivial]
  set x' := Function.update x i 0 with hx'
  have hx : embed_real_to_complex_gaussian_sum_identities x' i = 0 := by simp [embed_real_to_complex_gaussian_sum_identities, hx']
  have e1 : embed_real_to_complex_gaussian_sum_identities x = Function.update (embed_real_to_complex_gaussian_sum_identities x') i (x i) := by
    funext j; by_cases hj : j = i <;> simp [hj, embed_real_to_complex_gaussian_sum_identities, hx']
  obtain ⟨s, hs'⟩ : ∃ s : ℂ, (W *ᵥ embed_real_to_complex_gaussian_sum_identities x') i = x i - s * W i i :=
    ⟨(x i - (W *ᵥ embed_real_to_complex_gaussian_sum_identities x') i) / W i i, by field_simp; ring⟩
  have e2 : embed_real_to_complex_gaussian_sum_identities (x' + Pi.single i s.re) = embed_real_to_complex_gaussian_sum_identities x' + Pi.single i (s.re : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, embed_real_to_complex_gaussian_sum_identities]
  have eval_rename_sum_inr_eq_aeval_map : embed_real_to_complex_gaussian_sum_identities x' ⬝ᵥ W *ᵥ Pi.single i (s.re : ℂ) = s.re * (W *ᵥ embed_real_to_complex_gaussian_sum_identities x') i := by
    rw [symmetric_bilinear_form_swap h.1, single_dotProduct]
  have bounded_rational_projection_from_linear_map : (W *ᵥ Pi.single i (s.re : ℂ)) i = W i i * s.re := by simp
  have key : star x ⬝ᵥ (matrix_invert_step i W).map im *ᵥ x =
      star (x' + Pi.single i s.re) ⬝ᵥ W.map im *ᵥ (x' + Pi.single i s.re) + s.im ^ 2 *
        (W i i).im := by
    rw [form, form, e1, quadratic_form_minor_update h hx, e2, mulVec_add, add_dotProduct,
      dotProduct_add, eval_rename_sum_inr_eq_aeval_map,
      single_dotProduct, Pi.add_apply, bounded_rational_projection_from_linear_map, hs',
      show ((x i : ℂ) - s * W i i - x i) ^ 2 / W i i = s * s * W i i by field_simp; ring]
    simp
    ring
  rw [key]
  by_cases hy : x' + Pi.single i s.re = 0
  · have hasFDeriv_re_of_hasDerivAt : s.re = 0 := by simpa [hx'] using congrFun hy i
    have h0 : x' = 0 := by simpa   [hasFDeriv_re_of_hasDerivAt] using hy
    have hasFDeriv_im_of_hasDerivAt : s.im ≠ 0 := fun hasFDeriv_im_of_hasDerivAt => hx0 <| funext fun j => by
      have hs0 : s = 0 := Complex.ext hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
      by_cases hj : j = i
      · have : embed_real_to_complex_gaussian_sum_identities (0          : ν → ℝ) = 0 := by funext k; simp [embed_real_to_complex_gaussian_sum_identities]
        rw [h0, this, hs0] at hs'
        simpa [hj, eq_comm] using  hs'
      · simpa [hx', hj] using congrFun h0 j
    rw [hy]
    simp only [star_zero, zero_dotProduct, zero_add]
    positivity
  · have := h.2.dotProduct_mulVec_pos hy
    positivity

omit [Fintype ν] in
theorem minor_of_minor_sign_flip {i : ν} (hτ : W i i ≠ 0) :
    matrix_invert_step i (matrix_invert_step i W) =
    of fun j k => (if j = i then -1 else 1) * (if k = i then -1 else 1) * W j k := by
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [matrix_invert_step, hj, hk] <;> field_simp
  ring

theorem minor_surjective_on_positive_definite (h : valid_kahler_potential W) (i : ν) :
    ∃ Z, valid_kahler_potential Z ∧ matrix_invert_step i Z = W := by
  have h2 := minor_preserves_positive_definite (minor_preserves_positive_definite h i) i
  refine ⟨_, minor_preserves_positive_definite h2 i, ?_⟩
  rw [minor_of_minor_sign_flip (positive_def_diagonal_nonzero h2 i), minor_of_minor_sign_flip (positive_def_diagonal_nonzero h i)]
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj, hk]

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

private def equiv_update_at_index (i : ν) : {m : ν → ℤ // m i = 0} × ℤ ≃ (ν → ℤ) where
  toFun p := Function.update p.1.1 i p.2
  invFun l := (⟨Function.update l i 0, by simp⟩, l i)
  left_inv := by
    rintro ⟨⟨m, hm⟩, n⟩
    simp [hm.symm]
  right_inv l := by simp

private theorem symmetric_bilinear_shift_expansion (h : W.IsSymm) (i : ν) (x z : ν → ℂ) (n : ℂ) :
    (x + Pi.single i n) ⬝ᵥ (W *ᵥ (x + Pi.single i n) + 2 • z) =
      x ⬝ᵥ (W *ᵥ x + 2 • z) + (2 * n * (z i + (W *ᵥ x) i) + n ^ 2 * W i i) := by
  have e : (W *ᵥ Pi.single i n) i = W i i * n := by simp
  simp only [mulVec_add, add_dotProduct, dotProduct_add,
    symmetric_bilinear_form_swap h x (Pi.single i n), single_dotProduct, e,
    two_smul]
  ring

private theorem transformed_matrix_inner_product (h : valid_kahler_potential W) (i : ν) (y z : ν → ℂ) :
    y ⬝ᵥ gauss_jacobi_update_col i W *ᵥ z = y ⬝ᵥ z + (y i - (W *ᵥ y) i) * z i / W i i := by
  have h0 := positive_def_diagonal_nonzero h i
  have e : gauss_jacobi_update_col i W *ᵥ z = z + (z i / W i i) • (Pi.single i 1 - W *ᵥ Pi.single i 1) := by
    ext j
    rw [inverse_matrix_matvec_entry]
    by_cases hj : j = i
    · subst hj
      simp
      field_simp
      ring
    · simp [hj]
      ring
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_sub, symmetric_bilinear_form_swap h.1,
    single_dotProduct, dotProduct_single,
    smul_eq_mul]
  ring

theorem theta_series_decomposition_matrix_quadratic_forms_3 (h : valid_kahler_potential W) (i : ν) (z : ν → ℂ) : gauss_sum_theta W z = ∑' m :
    {m : ν → ℤ // m i = 0},
    complex_exponential_factor ((fun j => (m.1 j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (m.1 j : ℂ)) + 2 • z)) *
      jacobiTheta₂ (z i + (W *ᵥ fun j => (m.1 j : ℂ)) i) (W i i) := by
  obtain ⟨c, c0, hc⟩ := posdef_l1_squared_bound h.2
  have hs : Summable fun l : ν → ℤ =>
    complex_exponential_factor ((fun j => (l j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (l j : ℂ)) + 2 • z)) :=
    Summable.of_norm_bounded (summable_exp_neg_abs_sum.mul_left _) fun l =>
      gaussian_sum_coefficient_bound_gaussian_sum_identities (c := c / 2) (R := ‖z‖) (half_pos c0)
      (fun y => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hc y) (fun j k => by
        simpa using (half_pos c0).le)
      (fun j => (abs_im_le_norm _).trans (norm_le_pi_norm z j)) l
  rw [gauss_sum_theta, ← (equiv_update_at_index i).tsum_eq]
  refine ((equiv_update_at_index i).summable_iff.2 hs).tsum_prod.trans (tsum_congr fun m => ?_)
  rw [jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : (fun j => ((equiv_update_at_index i (m, n)) j : ℂ)) = (fun j => (m.1 j : ℂ)) + Pi.single i
    (n : ℂ) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [equiv_update_at_index, m.2]
    · simp [equiv_update_at_index, hj]
  simp only [Function.comp_apply, e]
  rw [symmetric_bilinear_shift_expansion h.1, is_additive_to_multiplicative, jacobiTheta₂_term]
  simp only [complex_exponential_factor]
  congr 2
  ring

private theorem theta_series_recursion (h : valid_kahler_potential W) (i : ν) (z : ν → ℂ) :
    gauss_sum_theta W z =
    1 / (-I * W i i) ^ (1 / 2 : ℂ) * complex_exponential_factor (-(z i ^ 2 / W i i)) * gauss_sum_theta
      (matrix_invert_step i W) (gauss_jacobi_update_col i W *ᵥ z) := by
  have h0 := positive_def_diagonal_nonzero h i
  rw [theta_series_decomposition_matrix_quadratic_forms_3 h i, theta_series_decomposition_matrix_quadratic_forms_3 (minor_preserves_positive_definite h i) i,
    ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hx : (fun j => (m.1 j : ℂ)) i = 0 := by simp [m.2]
  generalize (fun j => (m.1 j : ℂ)) = x at hx
  have e1 : matrix_invert_step i W *ᵥ x = gauss_jacobi_update_col i W *ᵥ W *ᵥ x := by
    have e := minor_schur_complement_update W hx 0
    rw [← hx, Function.update_eq_self, hx] at e
    ext j
    rw [e, inverse_matrix_matvec_entry]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have e2 : matrix_invert_step i W i i = -1 / W i i := by simp [matrix_invert_step]
  have eval_rename_sum_inr_eq_aeval_map : cexp (-Real.pi * I * (z i + (W *ᵥ x) i) ^ 2 / W i i) = complex_exponential_factor
    (-((z i + (W *ᵥ x) i) ^ 2 / W i i)) := by
    rw [complex_exponential_factor]
    congr 1
    ring
  have bounded_rational_projection_from_linear_map : x ⬝ᵥ (W *ᵥ x + 2 • z) + -((z i + (W *ᵥ x) i) ^ 2 / W i i) =
      -(z i ^ 2 / W i i) + x ⬝ᵥ gauss_jacobi_update_col i W *ᵥ (W *ᵥ x + 2 • z) := by
    rw [transformed_matrix_inner_product h, hx]
    simp only [Pi.add_apply, two_smul]
    ring
  rw [jacobiTheta₂_functional_equation, e1, e2, eval_rename_sum_inr_eq_aeval_map, ← mulVec_smul, ← mulVec_add, inverse_matrix_matvec_entry,
    inverse_matrix_matvec_entry,
    ite_eq_left rfl, ite_eq_left rfl, ← add_div]
  have bounded_height_and_index_main_implication := congrArg complex_exponential_factor bounded_rational_projection_from_linear_map
  rw [is_additive_to_multiplicative, is_additive_to_multiplicative] at bounded_height_and_index_main_implication
  linear_combination (1 / (-I * W i i) ^ (1 / 2 : ℂ) * jacobiTheta₂ ((z i + (W *ᵥ x) i) / W i i)
    (-1 / W i i)) * bounded_height_and_index_main_implication

theorem minor_modular_transform (h : valid_kahler_potential W) (i : ν) :
    (coordinate_swap_equiv i).scaled_congruence_condition W (matrix_invert_step i W) (1 / (-I * W i i) ^ (1 / 2 : ℂ)) := by
  have h0 := positive_def_diagonal_nonzero h i
  refine ⟨one_div_ne_zero ?_, ⟨gauss_jacobi_update_col i W, ?_, minor_map_mulvec_commute h i⟩, fun a => ?_⟩
  · simp [h0]
  · rw [inverse_matrix_det_formula, show 8 = 2 * 4 from rfl, pow_mul, div_pow _ _ 2, one_div (2 : ℂ),
      cpow_ofNat_inv_pow, div_pow,
      div_pow, mul_pow, neg_pow, I_pow_four]
    norm_num
  · have e0 : scaled_lattice_vector_matrix_quadratic_forms_3 2 (coordinate_swap_equiv i).pair_to_index = 0 := by
      rw [show (coordinate_swap_equiv i).pair_to_index = 0 from rfl]
      ext j <;> simp [scaled_lattice_vector_matrix_quadratic_forms_3, cast_integer_to_real_pair]
    have e1 : embed_real_to_complex_gaussian_sum_identities ((coordinate_swap_equiv i).map a).1 = embed_real_to_complex_gaussian_sum_identities a.1 + Pi.single i
      (-(a.2 i : ℂ) - a.1 i) := by
      rw [show ((coordinate_swap_equiv i).map a).1 = Function.update a.1 i (-a.2 i) from rfl]
      ext j
      by_cases hj : j = i
      · subst hj
        simp [embed_real_to_complex_gaussian_sum_identities]
      · simp [embed_real_to_complex_gaussian_sum_identities, hj]
    have e2 : embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum W a + -(shifted_momentum W a i ^ 2 / W i i) =
        embed_real_to_complex_gaussian_sum_identities ((coordinate_swap_equiv i).map a).1 ⬝ᵥ gauss_jacobi_update_col i W *ᵥ shifted_momentum W a := by
      have eval_rename_sum_inr_eq_aeval_map : shifted_momentum W a i = (W *ᵥ embed_real_to_complex_gaussian_sum_identities a.1) i + a.2 i := rfl
      rw [transformed_matrix_inner_product h, e1, add_dotProduct, single_dotProduct, mulVec_add, mulVec_single]
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.smul_apply, col_apply, eval_rename_sum_inr_eq_aeval_map, embed_real_to_complex_gaussian_sum_identities,
        MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      field_simp
      ring
    rw [e0, gauss_kernel_twist, add_zero, gauss_sum_shifted, gauss_sum_shifted, minor_map_mulvec_commute h,
      theta_series_recursion h i, ← e2, is_additive_to_multiplicative]
    simp only [symplectic_form_gaussian_sum_identities, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, sub_self, ofReal_zero,
      mul_zero, complex_exp_zero]
    ring

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

omit [Fintype ν] [DecidableEq ν] in
theorem congruent_mod_lattice_matrix_quadratic_forms_3.Le_refl (n : ℕ) (a : phase_space_pair ν) : congruent_mod_lattice_matrix_quadratic_forms_3 n a a :=
  ⟨0, by rw [scaled_lattice_vector_matrix_quadratic_forms_3, embedding_of_zero_is_zero, smul_zero, sub_self]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem congruent_mod_lattice_matrix_quadratic_forms_3.trans {n : ℕ} {a b c : phase_space_pair ν} (h : congruent_mod_lattice_matrix_quadratic_forms_3 n a b)
    (h' : congruent_mod_lattice_matrix_quadratic_forms_3 n b c) :
    congruent_mod_lattice_matrix_quadratic_forms_3 n a c := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', hl'⟩ := h'
  exact ⟨l + l', by
    rw [← sub_add_sub_cancel a b c, hl, hl', scaled_lattice_vector_matrix_quadratic_forms_3, scaled_lattice_vector_matrix_quadratic_forms_3, scaled_lattice_vector_matrix_quadratic_forms_3, lattice_map_additive_gaussian_sum_identities,
      smul_add]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem congruent_mod_lattice_matrix_quadratic_forms_3.equiv_rel_even_doubling {n : ℕ} {a b : phase_space_pair ν} (hn : Even n) (h0 : n ≠ 0)
    (h : congruent_mod_lattice_matrix_quadratic_forms_3 2 a b) :
    congruent_mod_lattice_matrix_quadratic_forms_3 n a b := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hn
  have drop_first_var_aeval : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, scaled_lattice_vector_matrix_quadratic_forms_3, scaled_lattice_vector_matrix_quadratic_forms_3, lattice_map_smul_gaussian_sum_identities, smul_smul]
  congr 1
  push_cast
  rw [← two_mul]
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem phase_map_structure_matrix_quadratic_forms_3.map_preserves_matrix_quadratic_forms_3 (γ : phase_map_structure_matrix_quadratic_forms_3 ν) {M : ℕ} (hM : Even M) (h0 : M ≠ 0)
    (l : (ν → ℤ) × (ν → ℤ)) : ∃ l', γ.map (scaled_lattice_vector_matrix_quadratic_forms_3 M l) = scaled_lattice_vector_matrix_quadratic_forms_3 M l' := by
  obtain ⟨l', hl⟩ :=
    ((γ.congruence_iff_mapped M (scaled_lattice_vector_matrix_quadratic_forms_3 M l) 0).2 ⟨l, sub_zero _⟩).trans (γ.map_zero.equiv_rel_even_doubling hM h0)
  exact ⟨l', by rwa [sub_zero] at hl⟩

theorem phase_map_structure_matrix_quadratic_forms_3.exists_special_relation : ∃ γ : phase_map_structure_matrix_quadratic_forms_3 ν, ∀ Ω, γ.perm_preserves_agreement_sets Ω Ω :=
  ⟨⟨Equiv.refl _, fun _ => 1, fun _ _ _ => Iff.rfl, congruent_mod_lattice_matrix_quadratic_forms_3.Le_refl _ _, fun _ => norm_one,
    fun _ _ _ => one_pow _⟩, fun Ω => ⟨1, one_ne_zero, fun a => by simp, fun A => by simp⟩⟩

theorem phase_map_structure_matrix_quadratic_forms_3.special_relation_composition (γ δ : phase_map_structure_matrix_quadratic_forms_3 ν) :
    ∃ ε : phase_map_structure_matrix_quadratic_forms_3 ν, ∀ Ω W Z, γ.perm_preserves_agreement_sets Ω W → δ.perm_preserves_agreement_sets W Z → ε.perm_preserves_agreement_sets Ω Z := by
  refine ⟨⟨γ.map.trans δ.map, fun a => γ.phase a * δ.phase (γ.map a),
    fun n a a' => (δ.congruence_iff_mapped n _ _).trans (γ.congruence_iff_mapped n a a'),
    ((δ.congruence_iff_mapped 2 _ _).2 γ.map_zero).trans δ.map_zero,
    fun a => by rw [norm_mul, γ.phase_norm_one, δ.phase_norm_one, one_mul], fun M l hM => ?_⟩, ?_⟩
  · obtain rfl | h0 := eq_or_ne M 0
    · exact pow_zero _
    · obtain ⟨l', hl⟩ := γ.map_preserves_matrix_quadratic_forms_3 hM h0 l
      rw [mul_pow, hl, γ.root_of_unity_inner_product M l hM, δ.root_of_unity_inner_product M l' hM, one_mul]
  · rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
    refine ⟨c * d, mul_ne_zero c0 d0, fun a => ?_, fun A => ?_⟩
    · rw [h₁, k₁]
      simp only [Equiv.trans_apply]
      ring
    · rw [h₂, mul_pow, k₂]
      simp only [Equiv.trans_apply, Finset.prod_mul_distrib]
      ring

end matrix_quadratic_forms

end
