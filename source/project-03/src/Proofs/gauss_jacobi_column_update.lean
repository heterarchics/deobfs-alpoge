import Proofs.symplectic_interchange_condition
import Proofs.complex_exp_fundamentals

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

noncomputable def gauss_jacobi_update_col (i : ν) (W : Matrix ν ν ℂ) : Matrix ν ν ℂ :=
  (1 : Matrix ν ν ℂ).updateCol i fun j => (if j = i then 1 else -W j i) / W i i

omit [Fintype ν] in
theorem function_update_as_add_single_matrix_quadratic_forms_2 {R : Type} [AddCommGroup R] (x : ν → R) (i : ν) (s : R) :
    Function.update x i s = x + Pi.single i (s - x i) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem symmetry_of_swapped_update (i : ν) (a b : V ν) :
    sym (Function.update a.1 i (-a.2 i), Function.update a.2 i (a.1 i))
      (Function.update b.1 i (-b.2 i), Function.update b.2 i (b.1 i)) = sym a b := by
  simp only [sym, function_update_as_add_single_matrix_quadratic_forms_2, add_dotProduct, dotProduct_add, single_dotProduct, dotProduct_single,
    Pi.add_apply, Pi.single_eq_same]
  ring

def coordinate_swap_linear_equiv (i : ν) : symmetry_data_matrix_quadratic_forms_2 ν where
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
  pair_of_fin2 := 0
  h_energy_surjective l := ⟨(Function.update l.1 i (-l.2 i), Function.update l.2 i (l.1 i)), by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, energy_vector]⟩
  sym_inv_x l := ⟨(Function.update l.1 i (l.2 i), Function.update l.2 i (-l.1 i)), by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, energy_vector]⟩
  sym_map := symmetry_of_swapped_update i

omit [Fintype ν] [DecidableEq ν] in
theorem positive_diagonal_imaginary_part (h : symmetric_positive_definite_imaginary W) (i : ν) : 0 < (W i i).im := by
  simpa using h.2.diag_pos (i := i)

omit [Fintype ν] [DecidableEq ν] in
theorem diagonal_entry_nonzero_matrix_quadratic_forms (h : symmetric_positive_definite_imaginary W) (i : ν) : W i i ≠ 0 := fun h0 => by
  simpa [h0] using positive_diagonal_imaginary_part h i

theorem inverse_matrix_det_formula (i : ν) (W : Matrix ν ν ℂ) : (gauss_jacobi_update_col i W).det = 1 / W i i := by
  rw [gauss_jacobi_update_col, ← cramer_apply, cramer_one]
  simp

theorem inverse_matrix_matvec_entry (i : ν) (W : Matrix ν ν ℂ) (z : ν → ℂ) (j : ν) :
    (gauss_jacobi_update_col i W *ᵥ z) j = if j = i then z i / W i i else z j - W j i * z i / W i i := by
  have : (gauss_jacobi_update_col i W *ᵥ z) j =
      Function.update ((1 : Matrix ν ν ℂ) j) i ((if j = i then 1 else -W j i) / W i i) ⬝ᵥ z := rfl
  rw [this, function_update_as_add_single_matrix_quadratic_forms_2, add_dotProduct, single_dotProduct]
  have h1 : (1 : Matrix ν ν ℂ) j ⬝ᵥ z = z j := congrFun (one_mulVec z) j
  rw [h1]
  by_cases h : j = i
  · subst h; simp; ring
  · simp [h]; ring

theorem schur_complement_matvec_update (W : Matrix ν ν ℂ) {i : ν} {x : ν → ℂ} (hx : x i = 0) (s : ℂ) :
    matrix_invert_step i W *ᵥ Function.update x i s =
      Function.update (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) i (((W *ᵥ x) i - s) / W i i) := by
  rw [function_update_as_add_single_matrix_quadratic_forms_2 x, mulVec_add, hx, sub_zero]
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

theorem schur_complement_quadratic_form_commutes (h : symmetric_positive_definite_imaginary W) (i : ν) (a : V ν) :
    affine_transform (matrix_invert_step i W) ((coordinate_swap_linear_equiv i).map a) = gauss_jacobi_update_col i W *ᵥ affine_transform W a := by
  have hτ := diagonal_entry_nonzero_matrix_quadratic_forms h i
  have hx : Function.update (embed_real_to_complex_complex_exponential_fundamentals a.1) i 0 i = 0 := Function.update_self ..
  have e1 : embed_real_to_complex_complex_exponential_fundamentals ((coordinate_swap_linear_equiv i).map a).1 = Function.update (Function.update (embed_real_to_complex_complex_exponential_fundamentals a.1) i 0) i (-(a.2 i : ℂ)) := by
    funext j; by_cases hj : j = i <;> simp [hj, embed_real_to_complex_complex_exponential_fundamentals, coordinate_swap_linear_equiv]
  have e2 : embed_real_to_complex_complex_exponential_fundamentals ((coordinate_swap_linear_equiv i).map a).2 = Function.update (embed_real_to_complex_complex_exponential_fundamentals a.2) i (a.1 i : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, embed_real_to_complex_complex_exponential_fundamentals, coordinate_swap_linear_equiv]
  have eval_rename_sum_inr_eq_aeval_map (j : ν) : (W *ᵥ Function.update (embed_real_to_complex_complex_exponential_fundamentals a.1) i 0) j = (W *ᵥ embed_real_to_complex_complex_exponential_fundamentals a.1) j - W j i * a.1 i := by
    rw [function_update_as_add_single_matrix_quadratic_forms_2, mulVec_add]
    simp [embed_real_to_complex_complex_exponential_fundamentals]; ring
  funext j
  rw [inverse_matrix_matvec_entry, affine_transform, e1, e2, schur_complement_matvec_update W hx]
  by_cases hj : j = i
  · subst hj
    simp only [affine_transform, Pi.add_apply, Function.update_self, eval_rename_sum_inr_eq_aeval_map, ite_true, embed_real_to_complex_complex_exponential_fundamentals]
    field_simp; ring
  · simp only [affine_transform, Pi.add_apply, Function.update_of_ne hj, eval_rename_sum_inr_eq_aeval_map, hj, ite_false, embed_real_to_complex_complex_exponential_fundamentals]
    field_simp; ring

omit [Fintype ν] in
theorem symm_of_symm_map (h : W.IsSymm) (i : ν) : (matrix_invert_step i W).IsSymm := by
  refine IsSymm.ext fun j k => ?_
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [matrix_invert_step, hj, hk, h.apply i, h.apply j k, mul_comm]

theorem schur_complement_quadratic_form_identity (h : symmetric_positive_definite_imaginary W) {i : ν} {x : ν → ℂ} (hx : x i = 0) (s : ℂ) :
    Function.update x i s ⬝ᵥ matrix_invert_step i W *ᵥ Function.update x i s =
      x ⬝ᵥ W *ᵥ x - ((W *ᵥ x) i - s) ^ 2 / W i i := by
  have e : x ⬝ᵥ (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) =
      x ⬝ᵥ W *ᵥ x - (W *ᵥ x) i * ((W *ᵥ x) i - s) / W i i := by
    conv_rhs => rw [mul_div_assoc, show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, Finset.sum_mul,
      ← show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [h.1.apply i j]; ring
  rw [schur_complement_matvec_update W hx, function_update_as_add_single_matrix_quadratic_forms_2 x, add_dotProduct, single_dotProduct, Function.update_self,
    function_update_as_add_single_matrix_quadratic_forms_2, dotProduct_add, dotProduct_single, e, hx]
  ring

theorem schur_complement_preserves_property (h : symmetric_positive_definite_imaginary W) (i : ν) : symmetric_positive_definite_imaginary (matrix_invert_step i W) := by
  have hs := symm_of_symm_map h.1 i
  have hτ := diagonal_entry_nonzero_matrix_quadratic_forms h i
  have hp := positive_diagonal_imaginary_part h i
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx0 => ?_⟩
  · exact IsHermitian.ext fun j k => by simp [hs.apply j k]
  have form (Ω : Matrix ν ν ℂ) (y : ν → ℝ) : star y ⬝ᵥ Ω.map im *ᵥ y = (embed_real_to_complex_complex_exponential_fundamentals y ⬝ᵥ Ω *ᵥ embed_real_to_complex_complex_exponential_fundamentals y).im := by
    rw [dot_product_imaginary_part, matrix_imaginary_part_map, star_trivial]
  set x' := Function.update x i 0 with hx'
  have hx : embed_real_to_complex_complex_exponential_fundamentals x' i = 0 := by simp [embed_real_to_complex_complex_exponential_fundamentals, hx']
  have e1 : embed_real_to_complex_complex_exponential_fundamentals x = Function.update (embed_real_to_complex_complex_exponential_fundamentals x') i (x i) := by
    funext j; by_cases hj : j = i <;> simp [hj, embed_real_to_complex_complex_exponential_fundamentals, hx']
  obtain ⟨s, hs'⟩ : ∃ s : ℂ, (W *ᵥ embed_real_to_complex_complex_exponential_fundamentals x') i = x i - s * W i i :=
    ⟨(x i - (W *ᵥ embed_real_to_complex_complex_exponential_fundamentals x') i) / W i i, by field_simp; ring⟩
  have e2 : embed_real_to_complex_complex_exponential_fundamentals (x' + Pi.single i s.re) = embed_real_to_complex_complex_exponential_fundamentals x' + Pi.single i (s.re : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, embed_real_to_complex_complex_exponential_fundamentals]
  have eval_rename_sum_inr_eq_aeval_map : embed_real_to_complex_complex_exponential_fundamentals x' ⬝ᵥ W *ᵥ Pi.single i (s.re : ℂ) = s.re * (W *ᵥ embed_real_to_complex_complex_exponential_fundamentals x') i := by
    rw [symmetric_matrix_dot_product_comm_complex_exponential_fundamentals h.1, single_dotProduct]
  have bounded_rational_projection_from_linear_map : (W *ᵥ Pi.single i (s.re : ℂ)) i = W i i * s.re := by simp
  have key : star x ⬝ᵥ (matrix_invert_step i W).map im *ᵥ x =
      star (x' + Pi.single i s.re) ⬝ᵥ W.map im *ᵥ (x' + Pi.single i s.re) + s.im ^ 2 * (W i i).im := by
    rw [form, form, e1, schur_complement_quadratic_form_identity h hx, e2, mulVec_add, add_dotProduct, dotProduct_add, eval_rename_sum_inr_eq_aeval_map,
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
      · have : embed_real_to_complex_complex_exponential_fundamentals (0 : ν → ℝ) = 0 := by funext k; simp [embed_real_to_complex_complex_exponential_fundamentals]
        rw [h0, this, hs0] at hs'
        simpa [hj, eq_comm] using  hs'
      · simpa [hx', hj] using congrFun h0 j
    rw [hy]
    simp only [star_zero, zero_dotProduct, zero_add]
    positivity
  · have := h.2.dotProduct_mulVec_pos hy
    positivity

omit [Fintype ν] in
theorem schur_complement_involution {i : ν} (hτ : W i i ≠ 0) : matrix_invert_step i (matrix_invert_step i W) =
    of fun j k => (if j = i then -1 else 1) * (if k = i then -1 else 1) * W j k := by
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [matrix_invert_step, hj, hk] <;> field_simp
  ring

theorem schur_complement_surjective (h : symmetric_positive_definite_imaginary W) (i : ν) : ∃ Z, symmetric_positive_definite_imaginary Z ∧ matrix_invert_step i Z = W := by
  have h2 := schur_complement_preserves_property (schur_complement_preserves_property h i) i
  refine ⟨_, schur_complement_preserves_property h2 i, ?_⟩
  rw [schur_complement_involution (diagonal_entry_nonzero_matrix_quadratic_forms h2 i), schur_complement_involution (diagonal_entry_nonzero_matrix_quadratic_forms h i)]
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj, hk]

end matrix_quadratic_forms
