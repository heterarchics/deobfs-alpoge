import Proofs.hermitian_form_bounds
import Proofs.theta_two_modular

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K MvPolynomial Matrix

variable {g k N q q' r : ℕ} {ι : Type} {X : shimura_data_matrix_quadratic_forms g k ⊤} {ψ : ι → V (Fin g) → ℂ} {E : V (Fin g) → ℂ}
  {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem differentiable_at_line_map {t : ℝ} (h : structure_differentiable_at_zero Ω t E) (a v : V (Fin g)) :
    DifferentiableAt ℝ (fun s : ℝ => E (a + s • v)) 0 := by
  obtain ⟨f, hf, e⟩ := h
  have d : Differentiable ℂ fun s : ℂ =>
      ex (t * ((cast_to_complex a.1 + s • cast_to_complex v.1) ⬝ᵥ (affine_transform Ω a + s • affine_transform Ω v))) * f (affine_transform Ω a + s • affine_transform Ω v) :=
    (complex_exp_differentiable_complex_exponential_fundamentals.comp (by unfold dotProduct; fun_prop)).mul (hf.comp (by fun_prop))
  simpa only [e, omega_form_additive, omega_form_smul, Prod.fst_add, Prod.smul_fst, real_to_complex_additive, real_to_complex_smul] using
    (d ((0 : ℝ) : ℂ)).hasDerivAt.comp_ofReal.differentiableAt

private theorem determinant_scaled_matrix_transform {T T' : Matrix ι (Option (Fin g)) ℂ} {α β : ℂ} {γ : Fin g → ℂ}
    (h₀ : ∀ l, T' l none = α * T l none) (h₁ : ∀ l i, T' l (some i) = β * T l (some i) + γ i * T l none) :
    submatrix_det T' = (α * β ^ g) • submatrix_det T := by
  funext I
  have e₁ : T'.submatrix I id = of fun r j => j.elim α (fun _ => 1) *
      (of fun r j => j.elim (T (I r) none) fun i => T' (I r) (some i)) r j := by
    ext r (_ | i) <;> simp [h₀]
  have e₂ : (of fun r (j : Option (Fin g)) => j.elim (T (I r) none) fun i => T' (I r) (some i)).det =
      (of fun r (j : Option (Fin g)) => j.elim 1 (fun _ => β) * T.submatrix I id r j).det := by
    refine (det_transpose _).symm.trans
      ((det_eq_of_forall_row_eq_smul_add_const (fun j => j.elim 0 γ) none rfl ?_).trans (det_transpose _))
    rintro (_ | i) r <;> simp [h₁]
  rw [submatrix_det, e₁, det_mul_row, e₂, det_mul_row]
  simp [submatrix_det, mul_assoc]

theorem homogeneous_poly_euler_derivative_vanishes [Fintype ι] (h : ∀ l, structure_differentiable_at_zero Ω q (ψ l)) {Q : MvPolynomial ι ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n)
    (zero : ∀ a, eval (ψ · a) Q = 0) (a j) : ∑ l, eval (ψ · a) (pderiv l Q) * wronskian_like_matrix ψ a l j = 0 := by
  obtain _ | i := j
  · have e := congrArg (eval (ψ · a)) hQ.sum_X_mul_pderiv
    simpa [wronskian_like_matrix, zero, mul_comm] using e
  · have e := deriv_eval_mvPoly_zero (x := fun (s : ℝ) l => ψ l (a + s • (0, Pi.single i 1)))
      (fun l => (differentiable_at_line_map (h l) a _).hasDerivAt) Q
    simp only [zero, zero_smul, add_zero] at e
    exact e.unique (hasDerivAt_const _ _)

theorem linear_combination_matrix_quadratic_forms {α : Type} [Fintype α] {φ : α → ι → V (Fin g) → ℂ} (h : ∀ u l, structure_differentiable_at_zero Ω q (φ u l)) (w : α → ι → ℂ)
    (a l j) : wronskian_like_matrix (fun l x => ∑ u, w u l * φ u l x) a l j = ∑ u, w u l * wronskian_like_matrix (φ u) a l j := by
  obtain _ | i := j
  · rfl
  · exact (HasDerivAt.fun_sum fun u _ => (differentiable_at_line_map (h u l) a _).hasDerivAt.const_mul (w u l)).deriv

theorem determinant_with_E_factor (h : ∀ l, structure_differentiable_at_zero Ω q (ψ l)) (hE : structure_differentiable_at_zero Ω q' E) (a) :
    submatrix_det (wronskian_like_matrix (fun l x => ψ l x * E x) a) = E a ^ (g + 1) • submatrix_det (wronskian_like_matrix ψ a) := by
  rw [pow_succ']
  refine determinant_scaled_matrix_transform (γ := fun i => deriv (fun s : ℝ => E (a + s • (0, Pi.single i 1))) 0)
    (fun l => mul_comm _ _) fun l i => ?_
  refine ((differentiable_at_line_map (h l) a _).hasDerivAt.fun_mul (differentiable_at_line_map hE a _).hasDerivAt).deriv.trans ?_
  simp only [wronskian_like_matrix, of_apply, Option.elim, zero_smul, add_zero]
  ring

private theorem derivative_single_coordinate (h : symmetric_positive_definite_imaginary Ω) (a : V (Fin g)) (i : Fin g) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) :
    HasDerivAt (fun s : ℝ => evaluation_2 N Ω (a + (0, Pi.single i s)) b) (2 * Real.pi * Complex.I * extend_derivations_to_adjoin N Ω a b (some i) +
      -(Real.pi * Complex.I * a.1 i) * extend_derivations_to_adjoin N Ω a b none) 0 := by
  have d := (periodic_function_fourier.has_deriv_at_exp_composite (((hasDerivAt_id (0 : ℂ)).const_mul (-(a.1 i : ℂ))).const_add (sym (scaled_y0 b) a : ℂ))).fun_mul
    (theta_series_derivative_at_zero h (a + scaled_y0 b) i)
  rw [← Complex.ofReal_zero] at d
  convert d.comp_ofReal using 1
  · funext s
    have e : cast_to_complex (Pi.single i s) = Pi.single i (s : ℂ) := funext fun u => by
      simp only [cast_to_complex, Pi.single_apply]
      split_ifs <;> simp
    simp only [evaluation_2, extend_derivations_to_adjoin, of_apply, cons_derivations, Option.elim, one_mul, ← tsum_mul_left, ← complex_exp_add_complex_exponential_fundamentals]
    refine tsum_congr fun l => congrArg ex ?_
    simp only [sym, Prod.fst_add, Prod.snd_add, add_zero, real_to_complex_additive, e, dotProduct_add, dotProduct_single,
      Pi.add_apply, id]
    push_cast
    ring
  · simp only [extend_derivations_to_adjoin, of_apply, id, Complex.ofReal_zero, mul_zero, add_zero]
    rw [cons_derivations, cons_derivations]
    simp only [Option.elim, one_mul]
    ring

theorem scaled_proportional_to (h : symmetric_positive_definite_imaginary Ω) (N₀ : N ≠ 0) (a) : ∃ c : ℂ, c ≠ 0 ∧
    submatrix_det (wronskian_like_matrix (fun b x => evaluation_2 N Ω ((N : ℝ) • x) b) a) = c • base_to_add_hom N Ω ((N : ℝ) • a) := by
  refine ⟨1 * (N * (2 * Real.pi * Complex.I)) ^ g,
    mul_ne_zero one_ne_zero (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 N₀) Complex.two_pi_I_ne_zero)),
    determinant_scaled_matrix_transform (T := extend_derivations_to_adjoin N Ω ((N : ℝ) • a)) (γ := fun i => N * -(Real.pi * Complex.I * ((N : ℝ) • a).1 i))
      (fun b => (one_mul _).symm) fun b i => ?_⟩
  have d := HasDerivAt.scomp (0 : ℝ) (h := fun s : ℝ => (N : ℝ) * s)
    (by simpa only [mul_zero] using derivative_single_coordinate h ((N : ℝ) • a) i b) ((hasDerivAt_id (0 : ℝ)).const_mul (N : ℝ))
  have e (s : ℝ) : (N : ℝ) • (a + s • (0, Pi.single i 1)) = (N : ℝ) • a + (0, Pi.single i (N * s)) := by
    ext u <;> simp [Pi.single_apply]
  simp only [wronskian_like_matrix, of_apply, Option.elim, e]
  refine d.deriv.trans ?_
  rw [Complex.real_smul]
  push_cast
  ring

private theorem embedding_even_to_N (N₀ : N ≠ 0) (hN : Even N) : ∃ e : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2 → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N, ∀ b, scaled_y0 (e b) = scaled_y0 b := by
  obtain ⟨m, rfl⟩ := hN.two_dvd
  have m₀ : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul N₀)
  have m₁ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀.ne'
  refine ⟨fun b => (fun i => ⟨b.1 i * m, Nat.mul_lt_mul_of_pos_right (b.1 i).2 m₀⟩,
    fun i => ⟨b.2 i * m, Nat.mul_lt_mul_of_pos_right (b.2 i).2 m₀⟩), fun b => ?_⟩
  ext i <;> simp only [scaled_y0, Nat.cast_mul, mul_div_mul_right _ _ m₁]

theorem for_even_N (N₀ : N ≠ 0) (hN : Even N) : theta_determinant_nonvanishing g N := by
  intro Ω h a zero
  obtain ⟨e, he⟩ := embedding_even_to_N (g := g) N₀ hN
  refine property_holds_matrix_quadratic_forms g Ω h a (funext fun I => Eq.trans (congrArg det ?_) (congrFun zero (e ∘ I)))
  ext r j
  simp only [extend_derivations_to_adjoin, submatrix_apply, of_apply, Function.comp_apply, he]

theorem proportional_implies_lattice_shift (h : symmetric_positive_definite_imaginary Ω) (N₀ : N ≠ 0) (hN : Even N) {a a' : V (Fin g)} {c : ℂ}
    (e : evaluation_2 N Ω a = c • evaluation_2 N Ω a') : ∃ l, a = a' + lattice_span l := by
  obtain ⟨f, hf⟩ := embedding_even_to_N (g := g) N₀ hN
  have key (x : V (Fin g)) (b) : ring_automorphism_lifting.K.to_int_finsupp 2 Ω ((2 : ℝ)⁻¹ • x) b = evaluation_2 N Ω x (f b) := by
    rw [theta_shift_identity_matrix_quadratic_forms_2 h, hf, ring_automorphism_lifting.K.to_int_finsupp, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
  obtain ⟨l, hl⟩ := h.theta_level2_proportional_lattice (a := (2 : ℝ)⁻¹ • a) (a' := (2 : ℝ)⁻¹ • a') (c := c) (funext fun b => by
    rw [Pi.smul_apply, key, key, e, Pi.smul_apply])
  refine ⟨(2 : ℤ) • l, ?_⟩
  rw [approximation_hypotheses_valuation_definitions.embed_int_smul, Int.cast_ofNat, ← smul_inv_smul₀ (two_ne_zero (α := ℝ)) a, hl, smul_add, smul_inv_smul₀ two_ne_zero]

end matrix_quadratic_forms_2
