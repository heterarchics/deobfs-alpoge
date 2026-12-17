import Proofs.dual_basis_trace_forms
import Proofs.gauss_sum_kahler_potential

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open MvPolynomial Matrix

variable {g k N q q' r : ℕ} {ι : Type} {X : abelian_scheme_data g k ⊤} {ψ : ι → phase_space_pair (Fin g) →
    ℂ} {E : phase_space_pair (Fin g) → ℂ}
  {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem bounded_implies_differentiable {t : ℝ} (h : oscillatory_integrand_class Ω t E)
    (a v : phase_space_pair (Fin g)) :
    DifferentiableAt ℝ (fun s : ℝ => E (a + s • v)) 0 := by
  obtain ⟨f, hf, e⟩ := h
  have d : Differentiable ℂ fun s : ℂ =>
      complex_exponential_factor (t * ((embed_real_to_complex_gaussian_sum_identities a.1 + s • embed_real_to_complex_gaussian_sum_identities v.1) ⬝ᵥ
        (shifted_momentum Ω a + s • shifted_momentum Ω v))) * f (shifted_momentum Ω a + s • shifted_momentum Ω v) :=
    (complex_exp_differentiable_gaussian_sum_identities.comp (by unfold dotProduct; fun_prop)).mul (hf.comp (by fun_prop))
  simpa only [e, bilinear_form_additive_gaussian_sum_identities, bilinear_form_smul_gaussian_sum_identities, Prod.fst_add, Prod.smul_fst, complex_map_additive,
    complex_map_smul] using
    (d ((0 : ℝ) : ℂ)).hasDerivAt.comp_ofReal.differentiableAt

private theorem determinant_column_scaling {T T' : Matrix ι (Option (Fin g)) ℂ} {α β : ℂ} {γ : Fin g → ℂ}
    (h₀ : ∀ l, T' l none = α * T l none) (h₁ : ∀ l i,
      T' l (some i) = β * T l (some i) + γ i * T l none) :
    submatrix_determinant_matrix_quadratic_forms_2 T' = (α * β ^ g) • submatrix_determinant_matrix_quadratic_forms_2 T := by
  funext I
  have e₁ : T'.submatrix I id = of fun r j => j.elim α (fun _ => 1) *
      (of fun r j => j.elim (T (I r) none) fun i => T' (I r) (some i)) r j := by
    ext r (_ | i) <;> simp [h₀]
  have e₂ : (of fun r (j : Option (Fin g)) => j.elim (T (I r) none) fun i =>
    T' (I r) (some i)).det =
      (of fun r (j : Option (Fin g)) => j.elim 1 (fun _ => β) * T.submatrix I id r j).det := by
    refine (det_transpose _).symm.trans
      ((det_eq_of_forall_row_eq_smul_add_const (fun j => j.elim 0 γ) none rfl ?_).trans
        (det_transpose _))
    rintro (_ | i) r <;> simp [h₁]
  rw [submatrix_determinant_matrix_quadratic_forms_2, e₁, det_mul_row, e₂, det_mul_row]
  simp [submatrix_determinant_matrix_quadratic_forms_2, mul_assoc]

theorem homogeneous_polynomial_euler_identity_2 [Fintype ι] (h : ∀ l, oscillatory_integrand_class Ω q (ψ l))
    {Q : MvPolynomial ι ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n)
    (zero : ∀ a, eval (ψ · a) Q = 0) (a j) :
      ∑ l, eval (ψ · a) (pderiv l Q) * derivative_matrix ψ a l j = 0 := by
  obtain _ | i := j
  · have e := congrArg (eval (ψ · a)) hQ.sum_X_mul_pderiv
    simpa [derivative_matrix, zero, mul_comm] using e
  · have e := deriv_eval_mvPoly_zero (x := fun (s : ℝ) l => ψ l (a + s • (0, Pi.single i 1)))
      (fun l => (bounded_implies_differentiable (h l) a _).hasDerivAt) Q
    simp only [zero, zero_smul, add_zero] at e
    exact e.unique (hasDerivAt_const _ _)

theorem linear_combination_transform_distributes {α : Type} [Fintype α] {φ : α → ι → phase_space_pair (Fin g) → ℂ} (h : ∀ u l,
    oscillatory_integrand_class Ω q (φ u l)) (w : α → ι → ℂ)
    (a l j) : derivative_matrix (fun l x => ∑ u, w u l * φ u l x) a l j = ∑ u,
      w u l * derivative_matrix (φ u) a l j := by
  obtain _ | i := j
  · rfl
  · exact (HasDerivAt.fun_sum fun u _ => (bounded_implies_differentiable (h u l) a _).hasDerivAt.const_mul
      (w u l)).deriv

theorem transform_product_scaling (h : ∀ l, oscillatory_integrand_class Ω q (ψ l))
    (hE : oscillatory_integrand_class Ω q' E) (a) :
    submatrix_determinant_matrix_quadratic_forms_2 (derivative_matrix (fun l x => ψ l x * E x) a) = E a ^ (g + 1) • submatrix_determinant_matrix_quadratic_forms_2 (derivative_matrix ψ a) := by
  rw [pow_succ']
  refine determinant_column_scaling (γ := fun i => deriv (fun s : ℝ => E (a + s • (0, Pi.single i 1))) 0)
    (fun l => mul_comm _ _) fun l i => ?_
  refine ((bounded_implies_differentiable (h l) a _).hasDerivAt.fun_mul
    (bounded_implies_differentiable hE a _).hasDerivAt).deriv.trans ?_
  simp only [derivative_matrix, of_apply, Option.elim, zero_smul, add_zero]
  ring

private theorem has_deriv_at_theta_shift_matrix_quadratic_forms (h : valid_kahler_potential Ω) (a : phase_space_pair (Fin g)) (i : Fin g)
    (b : pair_of_fin_functions (Fin g) N) :
    HasDerivAt (fun s : ℝ => lift_to_away_den N Ω (a + (0, Pi.single i s)) b)
      (2 * Real.pi * Complex.I * param_matrix N Ω a b (some i) +
      -(Real.pi * Complex.I * a.1 i) * param_matrix N Ω a b none) 0 := by
  have d := (has_deriv_at_theta_composition (((hasDerivAt_id (0 : ℂ)).const_mul (-(a.1 i : ℂ))).const_add
    (symplectic_form_gaussian_sum_identities (scale_lattice_point b) a : ℂ))).fun_mul
    (has_deriv_at_theta_series h (a + scale_lattice_point b) i)
  rw [← Complex.ofReal_zero] at d
  convert d.comp_ofReal using 1
  · funext s
    have e : embed_real_to_complex_gaussian_sum_identities (Pi.single i s) = Pi.single i (s : ℂ) := funext fun u => by
      simp only [embed_real_to_complex_gaussian_sum_identities, Pi.single_apply]
      split_ifs <;> simp
    simp only [lift_to_away_den, param_matrix, of_apply, gaussian_sum_kernel, Option.elim, one_mul, ← tsum_mul_left,
      ← is_additive_to_multiplicative]
    refine tsum_congr fun l => congrArg complex_exponential_factor ?_
    simp only [symplectic_form_gaussian_sum_identities, Prod.fst_add, Prod.snd_add, add_zero, complex_map_additive, e,
      dotProduct_add, dotProduct_single,
      Pi.add_apply, id]
    push_cast
    ring
  · simp only [param_matrix, of_apply, id, Complex.ofReal_zero, mul_zero, add_zero]
    rw [gaussian_sum_kernel, gaussian_sum_kernel]
    simp only [Option.elim, one_mul]
    ring

theorem scaled_transform_proportional (h : valid_kahler_potential Ω) (N₀ : N ≠ 0) (a) : ∃ c : ℂ, c ≠ 0 ∧
    submatrix_determinant_matrix_quadratic_forms_2 (derivative_matrix (fun b x => lift_to_away_den N Ω ((N : ℝ) • x) b) a) = c • construction_of_derivation N Ω
      ((N : ℝ) • a) := by
  refine ⟨1 * (N * (2 * Real.pi * Complex.I)) ^ g,
    mul_ne_zero one_ne_zero
      (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 N₀) Complex.two_pi_I_ne_zero)),
    determinant_column_scaling (T := param_matrix N Ω ((N : ℝ) • a)) (γ := fun i =>
      N * -(Real.pi * Complex.I * ((N : ℝ) • a).1 i))
      (fun b => (one_mul _).symm) fun b i => ?_⟩
  have d := HasDerivAt.scomp (0 : ℝ) (h := fun s : ℝ => (N : ℝ) * s)
    (by simpa only [mul_zero] using has_deriv_at_theta_shift_matrix_quadratic_forms h ((N : ℝ) • a) i b)
      ((hasDerivAt_id (0 : ℝ)).const_mul (N : ℝ))
  have e (s : ℝ) :
    (N : ℝ) • (a + s • (0, Pi.single i 1)) = (N : ℝ) • a + (0, Pi.single i (N * s)) := by
    ext u <;> simp [Pi.single_apply]
  simp only [derivative_matrix, of_apply, Option.elim, e]
  refine d.deriv.trans ?_
  rw [Complex.real_smul]
  push_cast
  ring

private theorem even_n_order_preserving_embedding (N₀ : N ≠ 0) (hN : Even N) :
    ∃ e : pair_of_fin_functions (Fin g) 2 → pair_of_fin_functions (Fin g) N, ∀ b,
    scale_lattice_point (e b) = scale_lattice_point b := by
  obtain ⟨m, rfl⟩ := hN.two_dvd
  have m₀ : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul N₀)
  have m₁ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀.ne'
  refine ⟨fun b => (fun i => ⟨b.1 i * m, Nat.mul_lt_mul_of_pos_right (b.1 i).2 m₀⟩,
    fun i => ⟨b.2 i * m, Nat.mul_lt_mul_of_pos_right (b.2 i).2 m₀⟩), fun b => ?_⟩
  ext i <;> simp only [scale_lattice_point, Nat.cast_mul, mul_div_mul_right _ _ m₁]

theorem holds_for_even_n (N₀ : N ≠ 0) (hN : Even N) : nonvanishing_submatrix_det g N := by
  intro Ω h a zero
  obtain ⟨e, he⟩ := even_n_order_preserving_embedding (g := g) N₀ hN
  refine holds_for_two g Ω h a (funext fun I => Eq.trans (congrArg det ?_) (congrFun zero (e ∘ I)))
  ext r j
  simp only [param_matrix, submatrix_apply, of_apply, Function.comp_apply, he]

theorem proportional_theta_implies_lattice_shift (h : valid_kahler_potential Ω) (N₀ : N ≠ 0) (hN : Even N)
    {a a' : phase_space_pair (Fin g)} {c : ℂ}
    (e : lift_to_away_den N Ω a = c • lift_to_away_den N Ω a') : ∃ l, a = a' + cast_integer_to_real_pair l := by
  obtain ⟨f, hf⟩ := even_n_order_preserving_embedding (g := g) N₀ hN
  have key (x : phase_space_pair (Fin g)) (b) :
    gauss_sum_eval_scaled 2 Ω ((2 : ℝ)⁻¹ • x) b = lift_to_away_den N Ω x (f b) := by
    rw [equals_matrix_quadratic_forms h, hf, gauss_sum_eval_scaled, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
  obtain ⟨l, hl⟩ := h.scalar_eq_implies_lattice_shift (a := (2 : ℝ)⁻¹ • a) (a' :=
    (2 : ℝ)⁻¹ • a') (c := c) (funext fun b => by
    rw [Pi.smul_apply, key, key, e, Pi.smul_apply])
  refine ⟨(2 : ℤ) • l, ?_⟩
  rw [lattice_map_smul_gaussian_sum_identities, Int.cast_ofNat, ← smul_inv_smul₀ (two_ne_zero (α := ℝ)) a, hl, smul_add,
    smul_inv_smul₀ two_ne_zero]

end matrix_quadratic_forms
