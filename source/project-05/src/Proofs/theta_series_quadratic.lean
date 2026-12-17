import Mathlib.LinearAlgebra.Matrix.Swap
import Proofs.complex_exp_properties

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

def gl_transform (U : GL ν ℤ) (Y : Matrix ν ν ℝ) : Matrix ν ν ℝ :=
  ((U : Matrix ν ν ℤ).map (↑))ᵀ * Y * (U : Matrix ν ν ℤ).map (↑)

noncomputable def imaginary_quadratic_form_matrix_quadratic_forms (Ω : Matrix ν ν ℂ) (x : ν → ℝ) : ℝ := x ⬝ᵥ Ω.map im *ᵥ x

noncomputable def trace_imaginary (Ω : Matrix ν ν ℂ) : ℝ := ∑ i, (Ω i i).im

def imaginary_form_dominates (K : ℕ) (Ω : Matrix ν ν ℂ) : Prop := ∀ x : ν → ℝ, ∑ i, x i ^ 2 ≤ K * imaginary_quadratic_form_matrix_quadratic_forms Ω x

def exp_growth_bound_matrix_quadratic_forms (p : (ν → ℝ) → ℂ) : Prop := ∀ x, ‖p x‖ ≤ Real.exp (∑ i, |x i|)

noncomputable def quadratic_form_complex_matrix_quadratic_forms (Ω : Matrix ν ν ℂ) (s x : ν → ℝ) : ℂ :=
  complex_exponential_factor (embed_real_to_complex_gaussian_sum_identities x ⬝ᵥ Ω *ᵥ embed_real_to_complex_gaussian_sum_identities x + 2 * (embed_real_to_complex_gaussian_sum_identities x ⬝ᵥ embed_real_to_complex_gaussian_sum_identities s))

noncomputable def theta_series_sum_matrix_quadratic_forms (N : ℕ) (Ω : Matrix ν ν ℂ) (s v : ν → ℝ) (p : (ν → ℝ) → ℂ) : ℂ :=
  ∑' n : ν → ℤ, p (fun i => v i + N * n i) * quadratic_form_complex_matrix_quadratic_forms Ω s fun i => v i + N * n i

noncomputable def bilinear_phase_function (Ω : Matrix ν ν ℂ) (a : phase_space_pair ν) (p : (ν → ℝ) → ℂ) : ℂ :=
  complex_exponential_factor (-(embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ embed_real_to_complex_gaussian_sum_identities a.2)) * theta_series_sum_matrix_quadratic_forms 1 Ω a.2 a.1 p

end

variable {g : ℕ}

noncomputable def schur_complement_cone_integer_matrix (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) :
    Matrix (Fin g) (Fin g) ℝ :=
  of fun i j => Y i.succ j.succ - Y 0 i.succ * Y 0 j.succ / Y 0 0

structure reduced_form_condition (Y : Matrix (Fin g) (Fin g) ℝ) : Prop where
  size : ∀ i j, |Y i j| ≤ g * Y j j
  form : ∀ x : Fin g → ℝ, ∑ i, Y i i * x i ^ 2 ≤ (g + 1).factorial * (x ⬝ᵥ Y *ᵥ x)

structure hermite_reduction_conditions (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop where
  symm : Ω.IsSymm
  re_bound : ∀ i j, |(Ω i j).re| ≤ 1 / 2
  half_sum_bounded_by_top : ∀ i, 1 / 2 ≤ (Ω i i).im
  hermite : reduced_form_condition (Ω.map im)

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Y : Matrix ν ν ℝ}

theorem congr_action_mul (U W : GL ν ℤ) (Y : Matrix ν ν ℝ) :
    gl_transform (U * W) Y = gl_transform W (gl_transform U Y) := by
  have h : ((U * W : GL ν ℤ) : Matrix ν ν ℤ).map ((↑) : ℤ → ℝ) =
      (U : Matrix ν ν ℤ).map (↑) * (W : Matrix ν ν ℤ).map (↑) := by
    rw [Units.val_mul]
    exact Matrix.map_mul (f := Int.castRingHom ℝ)
  simp only [gl_transform, h, transpose_mul, Matrix.mul_assoc]

theorem conjugation_preserves_posdef (h : Y.PosDef) (U : GL ν ℤ) : (gl_transform U Y).PosDef := by
  have hU : IsUnit ((U : Matrix ν ν ℤ).map ((↑) : ℤ → ℝ)) :=
    U.isUnit.map (Int.castRingHom ℝ).mapMatrix
  simpa [gl_transform, conjTranspose_eq_transpose_of_trivial] using
    h.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hU)

private theorem conjugation_diagonal_entry_formula (U : GL ν ℤ) (Y : Matrix ν ν ℝ) (i : ν) :
    gl_transform U Y i i = (fun a => (U a i : ℝ)) ⬝ᵥ Y *ᵥ fun a => (U a i : ℝ) := by
  rw [gl_transform, Matrix.mul_assoc, Matrix.mul_apply]
  simp [dotProduct, mulVec, Matrix.mul_apply]

omit [DecidableEq ν] in
private theorem sublevel_set_finite_for_posdef_matrix_quadratic_forms_3 (h : Y.PosDef) (R : ℝ) :
    {c : ν → ℤ | ((fun a => (c a : ℝ)) ⬝ᵥ Y *ᵥ fun a => (c a : ℝ)) ≤ R}.Finite := by
  obtain ⟨e, he, hY⟩ := posdef_l1_squared_bound h
  obtain ⟨N, hN⟩ := exists_nat_ge (R / e + 1)
  refine (Set.Finite.pi' fun _ : ν => Set.finite_Icc (-(N : ℤ)) N).subset fun c hc a => ?_
  have h1 : |(c a : ℝ)| ≤ ∑ i, |(c i : ℝ)| :=
    Finset.single_le_sum (f := fun i => |(c i : ℝ)|) (fun i _ => abs_nonneg _) (Finset.mem_univ a)
  have h2 : (∑ i, |(c i : ℝ)|) ^ 2 ≤ R / e := by
    rw [le_div_iff₀' he]
    exact (hY _).trans hc
  have h3 : |(c a : ℝ)| ≤ N := by
    nlinarith [sq_nonneg (∑ i, |(c i : ℝ)| - 1), sq_nonneg (∑ i, |(c i : ℝ)|)]
  exact abs_le.1 (by exact_mod_cast h3)

theorem exists_minimizing_conjugation (h : Y.PosDef) (k : ν) :
    ∃ U : GL ν ℤ, ∀ (W : GL ν ℤ) i, gl_transform U Y k k ≤ gl_transform W Y i i := by
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : GL ν ℤ, U₀ = 1 := ⟨1, rfl⟩
  set q : (ν → ℤ) → ℝ := fun c => (fun a => (c a : ℝ)) ⬝ᵥ Y *ᵥ fun a => (c a : ℝ) with hq
  have hfin : {c | (∃ W : GL ν ℤ, c = fun a => W a k) ∧ q c ≤ q fun a => U₀ a k}.Finite :=
    (sublevel_set_finite_for_posdef_matrix_quadratic_forms_3 h _).subset fun c hc => hc.2
  obtain ⟨c, ⟨⟨U, rfl⟩, hU⟩, exists_orthogonal_nilpotent_element⟩ := Set.exists_min_image _ q hfin ⟨_, ⟨U₀, rfl⟩, le_rfl⟩
  refine ⟨U, fun W i => ?_⟩
  rw [conjugation_diagonal_entry_formula, conjugation_diagonal_entry_formula]
  change q (fun a => U a k) ≤ q fun a => W a i
  by_cases hW : q (fun a => W a i) ≤ q fun a => U₀ a k
  · refine exists_orthogonal_nilpotent_element _ ⟨⟨W * GeneralLinearGroup.swap ℤ k i, funext fun a => ?_⟩, hW⟩
    exact (mul_swap_apply_left k i a (W : Matrix ν ν ℤ)).symm
  · exact hU.trans (not_le.1 hW).le

end matrix_quadratic_forms

end

namespace matrix_quadratic_forms

open Matrix Complex

variable {g : ℕ} {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ}

private theorem completing_the_square (h : Y.IsSymm) (h0 : Y 0 0 ≠ 0) (x : Fin (g + 1) → ℝ) :
    x ⬝ᵥ Y *ᵥ x = Y 0 0 * (x 0 + ∑ i : Fin g, Y 0 i.succ / Y 0 0 * x i.succ) ^ 2 +
      Fin.tail x ⬝ᵥ schur_complement_cone_integer_matrix Y *ᵥ Fin.tail x := by
  have hs : ∀ i : Fin g, Y i.succ 0 = Y 0 i.succ := fun i => h.apply 0 i.succ
  have e : Fin.tail x ⬝ᵥ schur_complement_cone_integer_matrix Y *ᵥ Fin.tail x =
      ∑ i : Fin g, x i.succ * ∑ j : Fin g, Y i.succ j.succ * x j.succ -
        (∑ i : Fin g, Y 0 i.succ * x i.succ) ^ 2 / Y 0 0 := by
    rw [sq, Finset.sum_mul_sum]
    simp only [dotProduct, mulVec, schur_complement_cone_integer_matrix, of_apply, Fin.tail, Finset.sum_div,
      Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have c : ∑ i : Fin g, Y 0 i.succ / Y 0 0 * x i.succ = (∑ i : Fin g,
    Y 0 i.succ * x i.succ) / Y 0 0 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have d : ∑ i : Fin g, x i.succ * (Y 0 i.succ * x 0) = x 0 * ∑ i : Fin g,
    Y 0 i.succ * x i.succ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, c]
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, hs, mul_add, Finset.sum_add_distrib]
  rw [d]
  field_simp
  ring

theorem tail_of_pos_def_is_pos_def (h : Y.PosDef) : (schur_complement_cone_integer_matrix Y).PosDef := by
  have hY : Y.IsSymm := by simpa using h.isHermitian
  have h0 : 0 < Y 0 0 := h.diag_pos
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    simp only [conjTranspose_apply, star_trivial, schur_complement_cone_integer_matrix, of_apply, hY.apply i.succ j.succ]
    ring
  · let y : Fin (g + 1) → ℝ := Fin.cons (-∑ i : Fin g, Y 0 i.succ / Y 0 0 * x i) x
    have hy : y ≠ 0 := fun e => hx (funext fun i => by simpa [y] using congrFun e i.succ)
    have p := h.dotProduct_mulVec_pos hy
    rw [star_trivial, completing_the_square hY h0.ne'] at p
    simpa [y] using p

theorem reduced_form_condition.reduction_step_preserves_condition (h : Y.IsSymm) (h0 : 0 < Y 0 0) (least : ∀ i,
    Y 0 0 ≤ Y i i)
    (size : ∀ i : Fin g, |Y 0 i.succ| ≤ Y 0 0 / 2) (k : reduced_form_condition (schur_complement_cone_integer_matrix Y)) :
      reduced_form_condition Y := by
  have hz : ∀ i j : Fin g,
    Y i.succ j.succ = schur_complement_cone_integer_matrix Y i j + Y 0 i.succ * Y 0 j.succ / Y 0 0 :=
    fun i j => by simp [schur_complement_cone_integer_matrix]
  have hq : ∀ i j : Fin g, |Y 0 i.succ * Y 0 j.succ / Y 0 0| ≤ Y 0 0 / 4 := fun i j => by
    rw [abs_div, abs_mul, abs_of_pos h0, div_le_iff₀ h0]
    have := mul_le_mul (size i) (size j) (abs_nonneg _) (by positivity)
    linarith
  have lo : ∀ i : Fin g, 3 * Y i.succ i.succ ≤ 4 * schur_complement_cone_integer_matrix Y i i := fun i => by
    have := le_of_abs_le (hq i i)
    have := hz i i
    have := least i.succ
    linarith
  have up : ∀ i : Fin g, schur_complement_cone_integer_matrix Y i i ≤ Y i.succ i.succ := fun i => by
    have : 0 ≤ Y 0 i.succ * Y 0 i.succ / Y 0 0 := div_nonneg (mul_self_nonneg _) h0.le
    have := hz i i
    linarith
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨fun i j => ?_, fun x => ?_⟩
  · have hj := least j
    have h_gj_eq_zero : 0 ≤ g * Y j j := mul_nonneg hg (h0.le.trans hj)
    push_cast
    refine Fin.cases ?_ (fun j => ?_) j hj h_gj_eq_zero <;> refine Fin.cases ?_ (fun i =>
      ?_) i <;> intro hj h_gj_eq_zero
    · rw [abs_of_pos h0]
      linarith
    · rw [h.apply 0 i.succ]
      linarith [size i]
    · linarith [size j]
    · have := mul_le_mul_of_nonneg_left (up j) hg
      rw [hz i j]
      linarith [abs_add_le (schur_complement_cone_integer_matrix Y i j) (Y 0 i.succ * Y 0 j.succ / Y 0 0), k.size i j,
        hq i j]
  · have form := k.form (Fin.tail x)
    rw [completing_the_square h h0.ne', Fin.sum_univ_succ]
    change ∑ i : Fin g, schur_complement_cone_integer_matrix Y i i * x i.succ ^ 2 ≤ _ at form
    set c := ∑ i : Fin g, Y 0 i.succ / Y 0 0 * x i.succ with hc
    set s := ∑ i : Fin g, schur_complement_cone_integer_matrix Y i i * x i.succ ^ 2 with hs
    set d := ∑ i : Fin g, Y i.succ i.succ * x i.succ ^ 2 with hd
    have a1 : 3 * d ≤ 4 * s := by
      rw [hd, hs, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by nlinarith [lo i, sq_nonneg (x i.succ)]
    have a2 : Y 0 0 * ∑ i : Fin g, x i.succ ^ 2 ≤ d := by
      rw [hd, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (least _) (sq_nonneg _)
    have a3 : c ^ 2 ≤ g / 4 * ∑ i : Fin g, x i.succ ^ 2 := by
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (by
        positivity))
      have b : ∀ i : Fin g, (Y 0 i.succ / Y 0 0) ^ 2 ≤ 1 / 4 := fun i => by
        rw [div_pow, div_le_iff₀ (by positivity), ← sq_abs]
        nlinarith [size i, abs_nonneg (Y 0 i.succ)]
      refine (Finset.sum_le_sum fun i _ => b i).trans (le_of_eq ?_)
      simp [div_eq_mul_inv]
    have a_le_t_minus_invR_times_J_with_Q : Y 0 0 * c ^ 2 ≤ g / 4 * d := by
      have := mul_le_mul_of_nonneg_left a3 h0.le
      have := mul_le_mul_of_nonneg_left a2 (by positivity : (0 : ℝ) ≤ g / 4)
      linarith
    have d0 : 0 ≤ d := le_trans (by positivity) a2
    have ackermann_bound_by_A : g * (3 * d) ≤ g * (4 * s) := mul_le_mul_of_nonneg_left a1 hg
    have iterate_ack_four_le_ack_six : 0 ≤ g * s := mul_nonneg hg (by linarith)
    have a7 := mul_le_mul_of_nonneg_left form (by positivity : (0 : ℝ) ≤ g + 2)
    have iterated_ackermann_bound_galois_descent_iterated_bounds : (2 : ℝ) ≤ (g + 1 + 1).factorial := by
      exact_mod_cast le_trans (by omega) (Nat.self_le_factorial (g + 1 + 1))
    have a_9_le_g_r := mul_le_mul_of_nonneg_right iterated_ackermann_bound_galois_descent_iterated_bounds (by positivity : 0 ≤ Y 0 0 * (x 0 + c) ^ 2)
    have index_three : Y 0 0 * x 0 ^ 2 ≤ 2 * (Y 0 0 * (x 0 + c) ^ 2) + 2 * (Y 0 0 * c ^ 2) := by
      nlinarith [mul_nonneg h0.le (sq_nonneg (x 0 + 2 * c))]
    have exponential_size_bound : (((g + 1 + 1).factorial : ℕ) : ℝ) = (g + 2) * (g + 1).factorial := by
      rw [Nat.factorial_succ (g + 1)]
      push_cast
      ring
    rw [mul_add]
    nth_rewrite 2 [exponential_size_bound]
    linarith

end matrix_quadratic_forms

namespace matrix_quadratic_forms

open Matrix Complex

variable {g : ℕ}

private theorem congr_entry_formula_matrix_quadratic_forms {ν : Type} [Fintype ν] [DecidableEq ν] (U : GL ν ℤ) (Y : Matrix ν ν ℝ)
    (i j : ν) :
    gl_transform U Y i j = ∑ a, ∑ b, (U : Matrix ν ν ℤ) a i * Y a b * (U : Matrix ν ν ℤ) b j := by
  rw [Finset.sum_comm]
  simp [gl_transform, mul_apply, Finset.sum_mul]

private def embed_gl_matrix (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ :=
  of (Fin.cons (Fin.cons 1 r) fun i => Fin.cons 0 (W i))

private theorem embed_gl_det_eq (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    (embed_gl_matrix r W).det = W.det := by
  have e : (embed_gl_matrix r W).submatrix Fin.succ Fin.succ = W := by
    ext i j
    simp [embed_gl_matrix]
  rw [det_succ_column_zero, Fin.sum_univ_succ, Fin.succAbove_zero, e]
  simp [embed_gl_matrix]

theorem ring_hom_factorization_derivation_valuation_restriction_tools_dup {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (h : Y.IsSymm) (h0 : 0 < Y 0 0)
    (W : GL (Fin g) ℤ) :
    ∃ U : GL (Fin (g + 1)) ℤ, gl_transform U Y 0 0 = Y 0 0 ∧
      (∀ i : Fin g, |gl_transform U Y 0 i.succ| ≤ Y 0 0 / 2) ∧
      schur_complement_cone_integer_matrix (gl_transform U Y) = gl_transform W (schur_complement_cone_integer_matrix Y) := by
  set c : Fin g → ℝ := fun j => ∑ k, Y 0 k.succ * (W : Matrix (Fin g) (Fin g) ℤ) k j with hc
  set r : Fin g → ℤ := fun j => -round (c j / Y 0 0) with hr
  have det_bound_divisibility : IsUnit (embed_gl_matrix r (W : Matrix (Fin g) (Fin g) ℤ)) := by
    rw [isUnit_iff_isUnit_det, embed_gl_det_eq, ← isUnit_iff_isUnit_det]
    exact W.isUnit
  obtain ⟨U, hU⟩ := det_bound_divisibility
  have hs : ∀ k : Fin g, Y k.succ 0 = Y 0 k.succ := fun k => h.apply _ _
  have e0 : gl_transform U Y 0 0 = Y 0 0 := by
    simp [congr_entry_formula_matrix_quadratic_forms, hU, embed_gl_matrix, Fin.sum_univ_succ]
  have e1 : ∀ j : Fin g, gl_transform U Y 0 j.succ = Y 0 0 * r j + c j := fun j => by
    simp [congr_entry_formula_matrix_quadratic_forms, hU, embed_gl_matrix, Fin.sum_univ_succ, hc]
  have e2 : ∀ i j : Fin g, gl_transform U Y i.succ j.succ = r i * (Y 0 0 * r j + c j) + c i * r j +
      ∑ a, ∑ b, (W : Matrix (Fin g) (Fin g) ℤ) a i * Y a.succ b.succ *
        (W : Matrix (Fin g) (Fin g) ℤ) b j := by
    intro i j
    have a1 : ∑ k, r i * Y 0 k.succ * (W : Matrix (Fin g) (Fin g) ℤ) k j = r i * c j := by
      simp only [hc, Finset.mul_sum, mul_assoc]
    have a2 : ∑ k, (W : Matrix (Fin g) (Fin g) ℤ) k i * Y 0 k.succ * r j = c i * r j := by
      simp only [hc, Finset.sum_mul, mul_comm (Y _ _)]
    simp only [congr_entry_formula_matrix_quadratic_forms, hU, embed_gl_matrix, Fin.sum_univ_succ, of_apply, Fin.cons_zero,
      Fin.cons_succ, hs,
      Finset.sum_add_distrib, a1, a2]
    ring
  refine ⟨U, e0, fun i => ?_, ?_⟩
  · have : Y 0 0 * r i + c i = Y 0 0 * (c i / Y 0 0 - round (c i / Y 0 0)) := by
      simp only [hr, Int.cast_neg]
      field_simp
      ring
    rw [e1, this, abs_mul, abs_of_pos h0, div_eq_mul_one_div (Y 0 0) 2]
    exact mul_le_mul_of_nonneg_left (abs_sub_round _) h0.le
  · ext i j
    have eval_rename_sum_inr_eq_aeval_map : gl_transform W (schur_complement_cone_integer_matrix Y) i j = ∑ a, ∑ b,
      (W : Matrix (Fin g) (Fin g) ℤ) a i * Y a.succ b.succ *
        (W : Matrix (Fin g) (Fin g) ℤ) b j - c i * c j / Y 0 0 := by
      simp only [congr_entry_formula_matrix_quadratic_forms, schur_complement_cone_integer_matrix, of_apply, hc, Finset.sum_mul_sum, Finset.sum_div,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [eval_rename_sum_inr_eq_aeval_map, schur_complement_cone_integer_matrix, of_apply, e0, e1, e1, e2]
    field_simp
    ring

theorem exists_gl_reduction {Y : Matrix (Fin g) (Fin g) ℝ} (h : Y.PosDef) :
    ∃ U : GL (Fin g) ℤ, reduced_form_condition (gl_transform U Y) := by
  induction g with
  | zero => exact ⟨1, fun i => i.elim0, fun x => by simp⟩
  | succ g ih =>
    obtain ⟨U, hU⟩ := exists_minimizing_conjugation h 0
    have hp := conjugation_preserves_posdef h U
    have h0 : 0 < gl_transform U Y 0 0 := hp.diag_pos
    obtain ⟨W, hW⟩ := ih (tail_of_pos_def_is_pos_def hp)
    obtain ⟨T, e0, e1, e2⟩ := ring_hom_factorization_derivation_valuation_restriction_tools_dup (isHermitian_iff_isSymm.1 hp.isHermitian) h0 W
    have hT := conjugation_preserves_posdef hp T
    refine ⟨U * T, ?_⟩
    rw [congr_action_mul]
    refine reduced_form_condition.reduction_step_preserves_condition (isHermitian_iff_isSymm.1 hT.isHermitian) hT.diag_pos
      (fun i => ?_)
      (fun i => e0 ▸ e1 i) (e2 ▸ hW)
    rw [e0, ← congr_action_mul]
    exact hU _ i

end matrix_quadratic_forms
