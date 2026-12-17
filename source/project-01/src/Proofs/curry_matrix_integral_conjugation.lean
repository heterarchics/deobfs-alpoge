import Proofs.integer_matrix_props

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.matrix_congruence_and_divisibility
open Matrix almost_complex_lattice_automorphic.T_structure
open scoped Kronecker

section
variable {ι μ ν R : Type} [CommRing R]
def curry_matrix (φ : eight_dim_index → Matrix ι μ R) : Matrix (ι × eight_dim_index) μ R := of fun a c => φ a.2 a.1 c
theorem curry_matrix_mul_right [Fintype μ] (φ : eight_dim_index → Matrix ι μ R) (u : Matrix μ ν R) : curry_matrix φ * u = curry_matrix fun b => φ b * u := rfl
variable [Fintype ι]
theorem curry_matrix_kronecker_left (x : Matrix ι ι R) (φ : eight_dim_index → Matrix ι μ R) : x ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index R) * curry_matrix φ = curry_matrix fun b => x * φ b := by
  ext a c; simp only [curry_matrix, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, of_apply, one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
theorem curry_matrix_transpose_product (φ : eight_dim_index → Matrix ι μ R) (ψ : eight_dim_index → Matrix ι ν R) : (curry_matrix φ)ᵀ * curry_matrix ψ = ∑ b, (φ b)ᵀ * ψ b := by
  ext a c; simp only [curry_matrix, mul_apply, Fintype.sum_prod_type_right, transpose_apply, of_apply, Matrix.sum_apply]
variable [DecidableEq ι]
variable (ι) in
def epsilon_closure (v : eight_dim_index → R) : Matrix (ι × eight_dim_index) ι R := curry_matrix fun b => v b • 1
theorem scalar_matrix_commutes_with_kronecker (x : Matrix ι ι R) (v : eight_dim_index → R) : x ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index R) * epsilon_closure ι v = epsilon_closure ι v * x := by
  simp only [epsilon_closure, curry_matrix_kronecker_left, curry_matrix_mul_right, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
theorem column_rank_scalar_mul (x : Matrix ι ι R) (v : eight_dim_index → R) : (epsilon_closure ι v)ᵀ * x ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index R) = x * (epsilon_closure ι v)ᵀ := by
  have := congrArg transpose (scalar_matrix_commutes_with_kronecker xᵀ v)
  rwa [transpose_mul, transpose_mul, khatri_rao_transpose, transpose_transpose, transpose_one] at this
end

variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem existence_of_integral_conjugation (S S' : Matrix ι ι ℚ) (z : is_integer_matrix_integer_matrix_properties S) (h : Sᵀ = -S) (hi : S' * S = 1) :
    ∃ (G : ℕ) (Q : Matrix (ι × eight_dim_index) (Fin G ⊕ Fin G) ℚ) (Q' : Matrix (Fin G ⊕ Fin G) (ι × eight_dim_index) ℚ) (v w : eight_dim_index → ℚ),
      Q * Q' = 1 ∧ Q' * Q = 1 ∧ Qᵀ * (S ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) * Q = J (Fin G) ℚ ∧
      (∀ x : Matrix ι ι ℚ, is_integer_matrix_integer_matrix_properties x → is_integer_matrix_integer_matrix_properties (S * x * S') → is_integer_matrix_integer_matrix_properties (Q' * (x ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) * Q)) ∧
      is_integer_matrix_integer_matrix_properties Q' ∧ is_integer_matrix_integer_matrix_properties (Q' * epsilon_closure ι v) ∧ is_integer_matrix_integer_matrix_properties ((epsilon_closure ι w)ᵀ * Q) ∧ (epsilon_closure ι w)ᵀ * epsilon_closure ι v = (1 : Matrix ι ι ℚ) := by
  obtain ⟨n, hn, integer_matrix_norm_bound⟩ := exists_n_smul_is_integer_matrix S'
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p₁, p₂, q₁, q₂, ⟨term_one_x, total_scale, power_p_minus_one_in_closure, four_vector_interleave⟩, t1, t2, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en, height_decrease_and_nor_bound_conclusion, relation_implies_algebraicity_lie_lattice_entry_bounds, roundtrip, -, t9⟩ := quadratic_distance_inequality_spec s
  generalize ((s + 1 : ℕ) : ℚ) = n at integer_matrix_norm_bound relation_implies_algebraicity_lie_lattice_entry_bounds roundtrip
  have hi' : S * S' = 1 := mul_eq_one_comm.1 hi
  have a2 : S'ᵀ * S = -1 := by
    rw [← neg_eq_iff_eq_neg, ← mul_neg, ← h, ← transpose_mul, hi', transpose_one]
  have a3 : S' * Sᵀ = -1 := by rw [h, mul_neg, hi]
  obtain ⟨P, hP⟩ : ∃ P, P = S' ⊗ₖ p₁ + (1 : Matrix ι ι ℚ) ⊗ₖ p₂ := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = S ⊗ₖ q₁ + (1 : Matrix ι ι ℚ) ⊗ₖ q₂ := ⟨_, rfl⟩
  have d : ∀ x : Matrix ι ι ℚ, P' * (x ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) * P = (S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂ := fun x => by
    simp only [hP, hP', add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, t1, t2, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en, kronecker_zero,
      add_zero, zero_add]
  have d1 : P' * P = 1 := by
    have := d 1
    rwa [one_kronecker_one, mul_one, mul_one, hi', ← kronecker_add, height_decrease_and_nor_bound_conclusion, one_kronecker_one] at this
  have d2 : P * P' = 1 := mul_eq_one_comm.1 d1
  have e1 : Pᵀ * (S ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) * P = (-1 * (n • S')) ⊗ₖ q₁ + (-1 : Matrix ι ι ℚ) ⊗ₖ (p₁ᵀ * p₂) +
      (1 : Matrix ι ι ℚ) ⊗ₖ (p₂ᵀ * p₁) + S ⊗ₖ (p₂ᵀ * p₂) := by
    simp only [hP, transpose_add, khatri_rao_transpose, transpose_one, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, a2, hi', relation_implies_algebraicity_lie_lattice_entry_bounds,
      kronecker_smul, smul_kronecker, mul_smul_comm]
    abel
  have e2 : P' * (S' ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) * P'ᵀ = Sᵀ ⊗ₖ (q₁ * q₁ᵀ) + (1 : Matrix ι ι ℚ) ⊗ₖ (q₁ * q₂ᵀ) +
      (-1 : Matrix ι ι ℚ) ⊗ₖ (q₂ * q₁ᵀ) + (n • S') ⊗ₖ p₂ := by
    simp only [hP', transpose_add, khatri_rao_transpose, transpose_one, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, a3, hi', roundtrip,
      kronecker_smul, smul_kronecker]
    abel
  obtain ⟨G, R, R', r1, r2, real_inequality_convexity, zmod4_eval_ring_hom, etale_lifting_2⟩ := alternating_matrix_diagonalization (Pᵀ * (S ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) * P)
    (P' * (S' ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) * P'ᵀ)
    (by rw [e1]; exact ((((one_3.int_neg_primrec.mul integer_matrix_norm_bound).kronecker_2 power_p_minus_one_in_closure).add (one_3.int_neg_primrec.kronecker_2 (term_one_x.sqrt_eight_lambda_eta.mul total_scale))).add
      (one_3.kronecker_2 (total_scale.sqrt_eight_lambda_eta.mul term_one_x))).add (z.kronecker_2 (total_scale.sqrt_eight_lambda_eta.mul total_scale)))
    (by rw [e2]; exact (((z.sqrt_eight_lambda_eta.kronecker_2 (power_p_minus_one_in_closure.mul power_p_minus_one_in_closure.sqrt_eight_lambda_eta)).add (one_3.kronecker_2 (power_p_minus_one_in_closure.mul four_vector_interleave.sqrt_eight_lambda_eta))).add
      (one_3.int_neg_primrec.kronecker_2 (four_vector_interleave.mul power_p_minus_one_in_closure.sqrt_eight_lambda_eta))).add (integer_matrix_norm_bound.kronecker_2 total_scale))
    (by
      have : (-S) ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ) = -(S ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) := by ext i j; simp
      rw [transpose_mul, transpose_mul, transpose_transpose, khatri_rao_transpose, h, transpose_one, this, neg_mul, mul_neg, mul_assoc])
    (by
      rw [mul_assoc _ P'ᵀ, mul_assoc Pᵀ, ← mul_assoc P'ᵀ, ← transpose_mul, d2, transpose_one, one_mul, mul_assoc P',
        ← mul_assoc (S' ⊗ₖ _), ← mul_kronecker_mul, hi, mul_one, one_kronecker_one, one_mul, d1])
  have int_matrix_to_rat_bilinear_form_shift_operator : is_integer_matrix_integer_matrix_properties (R' * P') := r2.mul (hP' ▸ (z.kronecker_2 power_p_minus_one_in_closure).add (one_3.kronecker_2 four_vector_interleave))
  refine ⟨G, P * R, R' * P', fun b => p₂ b (.inr 0), q₂ (.inr 0), ?_, ?_, ?_, fun x x1 C0prime_lower_bound => ?_, int_matrix_to_rat_bilinear_form_shift_operator,
    int_matrix_to_rat_bilinear_form_shift_operator.mul fun a c => mul_mem (total_scale _ _) (one_3 _ _), ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, real_inequality_convexity, one_mul, d2]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P', d1, Matrix.one_mul, zmod4_eval_ring_hom]
  · rw [← etale_lifting_2, transpose_mul]; simp only [Matrix.mul_assoc]
  · have := (r2.mul ((C0prime_lower_bound.kronecker_2 power_p_minus_one_in_closure).add (x1.kronecker_2 total_scale))).mul r1
    rw [← d] at this; simpa only [Matrix.mul_assoc] using this
  · have e : (epsilon_closure ι (q₂ (.inr 0)))ᵀ = ((1 : Matrix ι ι ℚ) ⊗ₖ q₂).submatrix (·, .inr 0) id := by
      ext a c; simp [epsilon_closure, curry_matrix, one_apply, eq_comm]
    have f : (1 : Matrix ι ι ℚ) ⊗ₖ q₂ * P = (1 : Matrix ι ι ℚ) ⊗ₖ p₂ := by
      simp only [hP, mul_add, ← mul_kronecker_mul, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en, kronecker_zero, zero_add, one_mul]
    rw [← Matrix.mul_assoc, e]
    exact ((f ▸ one_3.kronecker_2 total_scale : is_integer_matrix_integer_matrix_properties ((1 : Matrix ι ι ℚ) ⊗ₖ q₂ * P)).sum_is_type_fn (·, .inr 0) id).mul r1
  · rw [epsilon_closure, epsilon_closure, curry_matrix_transpose_product]
    simp only [transpose_smul, transpose_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, ← Finset.sum_smul]
    rw [← symplectic_action_implies_matrix_en, mul_apply] at t9
    simp only [mul_comm (p₂ _ _), t9, one_smul]

section
variable {a b c d : Type} {D : ℕ} {n m : ℤ}
def V (D : ℕ) (n : ℤ) (A : Matrix a b ℚ) : Prop := is_integer_matrix_integer_matrix_properties ((D : ℚ) ^ n • A)
theorem val_zero_is_zero_valuation_transfer_and_valuation_properties {A : Matrix a b ℚ} : V D 0 A ↔ is_integer_matrix_integer_matrix_properties A := by rw [V, zpow_zero, one_smul]
theorem V.sub_2 {A B : Matrix a b ℚ} (h : V D n A) (k : V D n B) : V D n (A - B) := by rw [V, smul_sub]; exact is_integer_matrix_integer_matrix_properties.sub_2 h k
theorem V.sqrt_eight_lambda_eta {A : Matrix a b ℚ} (h : V D n A) : V D n Aᵀ := is_integer_matrix_integer_matrix_properties.sqrt_eight_lambda_eta h
theorem V.sum_is_type_fn {A : Matrix a b ℚ} (h : V D n A) (e : c → a) (f : d → b) : V D n (A.submatrix e f) := is_integer_matrix_integer_matrix_properties.sum_is_type_fn h e f
theorem V.mul [Fintype b] (o : 0 < D) {A : Matrix a b ℚ} {B : Matrix b c ℚ} (h : V D n A) (k : V D m B) : V D (n + m) (A * B) := by
  have := is_integer_matrix_integer_matrix_properties.mul h k
  rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← zpow_add₀ (Nat.cast_ne_zero.2 o.ne')] at this
theorem V.integer_iterate (o : 0 < D) {A : Matrix a b ℚ} (h : V D n A) (l : n ≤ 0) : is_integer_matrix_integer_matrix_properties A := by
  obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat l
  have := is_integer_matrix_integer_matrix_properties.smul h (D ^ k)
  rwa [smul_smul, Nat.cast_pow, ← zpow_natCast, ← zpow_add₀ (Nat.cast_ne_zero.2 o.ne'), add_neg_cancel, zpow_zero, one_smul] at this
theorem exists_denominator [Fintype a] [Fintype b] (A : Matrix a b ℚ) : ∃ n > 0, ∀ D, n ∣ D → V D 1 A := by
  obtain ⟨n, o, z⟩ := exists_n_smul_is_integer_matrix A
  refine ⟨n, o, ?_⟩
  rintro _ ⟨k, rfl⟩
  have := z.smul k
  rwa [V, zpow_one, Nat.cast_mul, mul_comm, ← smul_smul]
theorem valuation_unit_divisor (o : 0 < D) {N : ℕ} (h : D ^ 3 ∣ N) {A B : Matrix a b ℤ} (k : ∀ i j, (N : ℤ) ∣ (A - B) i j) : V D (-3) (int_matrix_to_rat_integer_matrix_properties A - int_matrix_to_rat_integer_matrix_properties B) := fun i j => by
  obtain ⟨t, e⟩ := (Int.natCast_dvd_natCast.2 h).trans (k i j)
  refine ⟨t, ?_⟩
  have e' := congrArg (Int.cast : ℤ → ℚ) e
  have : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 o.ne'
  simp only [Matrix.sub_apply, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Int.cast_pow] at e'
  simp only [Matrix.smul_apply, Matrix.sub_apply, int_matrix_to_rat_integer_matrix_properties, map_apply, e', smul_eq_mul, eq_intCast]
  field_simp
def frobenius_power_apply (A : Matrix a b ℚ) : Matrix a b ℝ := A.map (Rat.cast : ℚ → ℝ)
theorem product_complexity_additive [Fintype b] (A : Matrix a b ℚ) (B : Matrix b c ℚ) : frobenius_power_apply (A * B) = frobenius_power_apply A * frobenius_power_apply B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem rat_to_real_matrix_one [DecidableEq a] : frobenius_power_apply (1 : Matrix a a ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem rat_to_real_matrix_diag (v : eight_dim_index → ℚ) : frobenius_power_apply (epsilon_closure ι v) = epsilon_closure ι fun b => (v b : ℝ) := by
  ext i j; simp only [frobenius_power_apply, epsilon_closure, curry_matrix, map_apply, of_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp
end

theorem deep {μ : Type} [Fintype μ] {D : ℕ} (o : 0 < D) {S S' r r' : Matrix ι ι ℚ} {Φ : Matrix (ι × eight_dim_index) μ ℚ} {Ψ : Matrix μ (ι × eight_dim_index) ℚ} {U : Matrix μ μ ℚ} {k : ℤ}
    (i : S * S' = 1) (j : Φ * Ψ = 1) (h_mem_s : is_integer_matrix_integer_matrix_properties S) (int_matrix_to_real_approximation_roots_threshold : is_integer_matrix_integer_matrix_properties r) (h_r_prime_integer : is_integer_matrix_integer_matrix_properties r') (vS : V D 1 S') (v_d_one_psi : V D 1 Ψ) (c1 : V D (-2) (Φ * U - r ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ) * Φ))
    (c2 : V D (-3) (Uᵀ * (Φᵀ * S ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ) * Φ) * U - k • (Φᵀ * S ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ) * Φ))) (matrix_divisibility_implies_subspace_preservation : V D (-3) (r * r' - 1)) :
    V D (-1) (Φ * U * Ψ - r ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) ∧ is_integer_matrix_integer_matrix_properties (S * r * S') := by
  have y : V D (-1) (Φ * U * Ψ - r ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) := by
    have := c1.mul o v_d_one_psi
    rwa [Matrix.sub_mul, Matrix.mul_assoc _ Φ, j, Matrix.mul_one] at this
  have x : V D (-1) ((Φ * U * Ψ)ᵀ * S ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ) * (Φ * U * Ψ) - k • S ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) := by
    have : V D (-1) _ := (v_d_one_psi.sqrt_eight_lambda_eta.mul o c2).mul o v_d_one_psi
    have e : Ψᵀ * (Φᵀ * S ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ) * Φ) * Ψ = S ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, j, Matrix.mul_one, ← Matrix.mul_assoc, ← transpose_mul, j, transpose_one, Matrix.one_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, e] at this
    simpa only [transpose_mul, Matrix.mul_assoc] using this
  generalize Φ * U * Ψ = X at x y
  have int_matrix_to_real_lie_algebra_foundations := int_matrix_to_real_approximation_roots_threshold.kronecker_2 (one_3 (a := eight_dim_index))
  have growth_rate_param : is_integer_matrix_integer_matrix_properties X := sub_add_cancel X _ ▸ (y.integer_iterate o (by omega)).add int_matrix_to_real_lie_algebra_foundations
  have modular_function_lifted_from_index : V D 0 _ := val_zero_is_zero_valuation_transfer_and_valuation_properties.2 (h_mem_s.kronecker_2 (one_3 (a := eight_dim_index)))
  have w := ((x.sub_2 ((y.sqrt_eight_lambda_eta.mul o modular_function_lifted_from_index).mul o (val_zero_is_zero_valuation_transfer_and_valuation_properties.2 growth_rate_param))).sub_2 (((val_zero_is_zero_valuation_transfer_and_valuation_properties.2 int_matrix_to_real_lie_algebra_foundations.sqrt_eight_lambda_eta).mul o modular_function_lifted_from_index).mul o y)).sum_is_type_fn (·, .inr 0) (·, .inr 0)
  have e : Xᵀ * S ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ) * X - k • S ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ) - (X - r ⊗ₖ 1)ᵀ * S ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ) * X -
      (r ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ))ᵀ * S ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ) * (X - r ⊗ₖ 1) = (rᵀ * S * r) ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ) - k • S ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ) := by
    rw [show (rᵀ * S * r) ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ) = (r ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ))ᵀ * S ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ) * r ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ) by
      simp only [khatri_rao_transpose, transpose_one, ← mul_kronecker_mul, mul_one], transpose_sub]
    noncomm_ring
  rw [e, show ((rᵀ * S * r) ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ) - k • S ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)).submatrix (·, Sum.inr 0) (·, Sum.inr 0) = rᵀ * S * r - k • S by
    ext a b; simp only [submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, kroneckerMap_apply, one_apply_eq, mul_one]] at w
  have section_existence_from_universal : is_integer_matrix_integer_matrix_properties (k • r'ᵀ) := fun a b => zsmul_mem (h_r_prime_integer b a) k
  have := (((((val_zero_is_zero_valuation_transfer_and_valuation_properties.2 h_r_prime_integer.sqrt_eight_lambda_eta).mul o w).mul o vS).integer_iterate o (by omega)).add section_existence_from_universal).sub_2 ((((matrix_divisibility_implies_subspace_preservation.sqrt_eight_lambda_eta.mul o (val_zero_is_zero_valuation_transfer_and_valuation_properties.2 h_mem_s)).mul o (val_zero_is_zero_valuation_transfer_and_valuation_properties.2 int_matrix_to_real_approximation_roots_threshold)).mul o vS).integer_iterate o (by omega))
  refine ⟨y, ?_⟩
  convert this using 1
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc r'ᵀ S, i, mul_one, transpose_sub, transpose_mul, transpose_one]
  noncomm_ring

theorem index_type_constructor {E : Matrix ι ι ℚ} {h : ℕ} (hh : h = 4 * Fintype.card ι) {φ : Fin 8 → Matrix ι (Fin h ⊕ Fin h) ℤ} (hE : Eᵀ = -E) (left_kernel_of_one_minus_eps : ∑ i, (int_matrix_to_rat_integer_matrix_properties (φ i))ᵀ * E * int_matrix_to_rat_integer_matrix_properties (φ i) = J (Fin h) ℚ) :
    ∃ α ∈ symplecticGroup (Fin h) ℚ, (∃ (a : Matrix (Fin h ⊕ Fin h) ι ℤ) (b : Matrix ι (Fin h ⊕ Fin h) ℤ), b * a = 1 ∧ ∀ (j : Matrix ι ι ℝ) (x y : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℝ),
      (∀ i, frobenius_power_apply (int_matrix_to_rat_integer_matrix_properties (φ i)) * x = j * frobenius_power_apply (int_matrix_to_rat_integer_matrix_properties (φ i))) → frobenius_power_apply α * x = y * frobenius_power_apply α → frobenius_power_apply (int_matrix_to_rat_integer_matrix_properties a) * j = y * frobenius_power_apply (int_matrix_to_rat_integer_matrix_properties a) ∧ frobenius_power_apply (int_matrix_to_rat_integer_matrix_properties b) * y = j * frobenius_power_apply (int_matrix_to_rat_integer_matrix_properties b)) ∧
    ∃ N₀ > 0, ∀ N : ℕ, N₀ ∣ N → ∀ (U : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℤ) (r r' : Matrix ι ι ℤ) (c : ℤ), (∀ i a b, (N : ℤ) ∣ (φ i * U - r * φ i) a b) →
      (∀ a b, (N : ℤ) ∣ (Uᵀ * J (Fin h) ℤ * U - c • J (Fin h) ℤ) a b) → (∀ a b, (N : ℤ) ∣ (r * r' - 1) a b) → is_integer_matrix_integer_matrix_properties (α * int_matrix_to_rat_integer_matrix_properties U * α⁻¹) := by
  obtain ⟨m, m0, h_z_mem_e⟩ := exists_n_smul_is_integer_matrix E
  have m0' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
  obtain ⟨S, hS⟩ : ∃ S, S = (m : ℚ) • (m : ℚ) • E := ⟨_, rfl⟩
  have h_mem_s : is_integer_matrix_integer_matrix_properties S := hS ▸ h_z_mem_e.smul m
  obtain ⟨e⟩ : Nonempty (eight_dim_index ≃ Fin 8) := ⟨finSumFinEquiv⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = (m : ℚ)⁻¹ • int_matrix_to_rat_integer_matrix_properties (curry_matrix fun b => φ (e b)) := ⟨_, rfl⟩
  have f1 : Φᵀ * S ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ) * Φ = J _ ℚ := by
    rw [← left_kernel_of_one_minus_eps, ← e.sum_comp, hΦ, hS]
    simp only [transpose_smul, smul_kronecker, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [show int_matrix_to_rat_integer_matrix_properties (curry_matrix fun b => φ (e b)) = curry_matrix fun b => int_matrix_to_rat_integer_matrix_properties (φ (e b)) from rfl, curry_matrix_kronecker_left, curry_matrix_transpose_product]
    convert one_smul ℚ _ using 2
    field_simp
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = -J (Fin h) ℚ * Φᵀ * S ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ) := ⟨_, rfl⟩
  have f2 : Ψ * Φ = 1 := by rw [hΨ, Matrix.mul_assoc (-J _ ℚ), Matrix.mul_assoc (-J _ ℚ), f1, neg_mul, J_squared, neg_neg]
  have pair_three_eq_not : Φ * Ψ = 1 := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simp [hh]; ring))).1 f2
  obtain ⟨S', pair_four_eq_and⟩ : ∃ S' : Matrix ι ι ℚ, S' * S = 1 := ⟨(Φ * (-J (Fin h) ℚ * Φᵀ)).submatrix (·, .inr 0) (·, .inr 0), by
    rw [hΨ, ← Matrix.mul_assoc] at pair_three_eq_not
    generalize Φ * (-J (Fin h) ℚ * Φᵀ) = T at pair_three_eq_not
    ext a b
    simpa [mul_apply, Fintype.sum_prod_type, one_apply, -Fintype.sum_sum_type] using congrFun (congrFun pair_three_eq_not (a, .inr 0)) (b, .inr 0)⟩
  obtain ⟨G, Q, Q', v, w, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity, existence_of_z_v_t_pi, field_extension_rational_function_closure, pointwise_has_witness, h_mono_bound, bounded_solvability⟩ := existence_of_integral_conjugation S S' h_mem_s (by rw [hS, transpose_smul, transpose_smul, hE, smul_neg, smul_neg]) pair_four_eq_and
  obtain rfl : G = h := by
    have := trace_mul_comm Q Q'
    rw [field_extension_valuation_closure, existence_of_t_and_pi, trace_one, trace_one, Nat.cast_inj] at this
    simp at this; omega
  have term_inv : Q' * Φ * (Ψ * Q) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Φ, pair_three_eq_not, Matrix.one_mul, existence_of_t_and_pi]
  refine ⟨Q' * Φ, SymplecticGroup.mem_iff'.2 ?_, ?_, ?_⟩
  · have : Q * (Q' * Φ) = Φ := by rw [← Matrix.mul_assoc, field_extension_valuation_closure, Matrix.one_mul]
    rw [← this, transpose_mul] at f1
    conv_lhs => rw [← ev_negation_identity]
    simpa only [Matrix.mul_assoc] using f1
  · obtain ⟨a, ha⟩ := pointwise_has_witness.ex
    obtain ⟨b, hb⟩ := h_mono_bound.ex
    refine ⟨a, b, rank_injective_integer_matrix_properties (by rw [rank_mul, ha, hb, rank_one_integer_matrix_properties, Matrix.mul_assoc, ← Matrix.mul_assoc Q, field_extension_valuation_closure, Matrix.one_mul, bounded_solvability]), fun j x y hj s2 => ?_⟩
    have g1 : frobenius_power_apply Φ * x = j ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℝ) * frobenius_power_apply Φ := by
      rw [show frobenius_power_apply Φ = (m : ℝ)⁻¹ • curry_matrix fun b => frobenius_power_apply (int_matrix_to_rat_integer_matrix_properties (φ (e b))) by rw [hΦ]; ext; simp [frobenius_power_apply, int_matrix_to_rat_integer_matrix_properties, curry_matrix], Matrix.smul_mul, Matrix.mul_smul, curry_matrix_kronecker_left, curry_matrix_mul_right]
      simp only [hj]
    have g2 : y = frobenius_power_apply Q' * (j ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℝ) * frobenius_power_apply Q) := by
      rw [← mul_one y, ← rat_to_real_matrix_one, ← term_inv, product_complexity_additive, ← mul_assoc, ← s2, product_complexity_additive, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (frobenius_power_apply Φ), g1, Matrix.mul_assoc,
        ← product_complexity_additive, ← Matrix.mul_assoc Φ, pair_three_eq_not, Matrix.one_mul]
    constructor
    · rw [g2, ha, Matrix.mul_assoc, Matrix.mul_assoc, ← product_complexity_additive, ← Matrix.mul_assoc Q, field_extension_valuation_closure, Matrix.one_mul, product_complexity_additive, rat_to_real_matrix_diag, scalar_matrix_commutes_with_kronecker, Matrix.mul_assoc]
    · rw [g2, hb, ← Matrix.mul_assoc, ← product_complexity_additive, Matrix.mul_assoc _ Q, field_extension_valuation_closure, Matrix.mul_one, product_complexity_additive, show frobenius_power_apply (epsilon_closure ι w)ᵀ = (frobenius_power_apply (epsilon_closure ι w))ᵀ from rfl, rat_to_real_matrix_diag,
        ← Matrix.mul_assoc, column_rank_scalar_mul, Matrix.mul_assoc]
  obtain ⟨n1, one_le_I1, v1⟩ := exists_denominator S'
  obtain ⟨real_combined_power_bound, one_le_two_pow_nat, v2⟩ := exists_denominator Ψ
  obtain ⟨degree_triple, one_le_Co_choice_cardinality_bounds_2, v3⟩ := exists_denominator Q
  obtain ⟨square_cubic_bound, K_Co_le, bound_g_by_beta_J⟩ := exists_denominator ((m : ℚ)⁻¹ • (1 : Matrix (ι × eight_dim_index) (ι × eight_dim_index) ℚ))
  have o : 0 < n1 * real_combined_power_bound * degree_triple * square_cubic_bound := by positivity
  refine ⟨_, pow_pos o 3, fun N adjugate_times_eval U r r' c d1 d2 d3 => ?_⟩
  have c1 := (bound_g_by_beta_J _ (Dvd.intro_left _ rfl)).mul o (valuation_unit_divisor o adjugate_times_eval (A := (curry_matrix fun b => φ (e b)) * U) (B := r ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℤ) * curry_matrix fun b => φ (e b)) fun a b => by
    rw [curry_matrix_kronecker_left]; exact d1 (e a.2) a.1 b)
  rw [Matrix.smul_mul, Matrix.one_mul, smul_sub, rank_mul, rank_mul, ← Matrix.smul_mul, ← Matrix.mul_smul, ← hΦ,
    show int_matrix_to_rat_integer_matrix_properties (r ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℤ)) = int_matrix_to_rat_integer_matrix_properties r ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ) by rw [← rank_one_integer_matrix_properties]; ext; exact Int.cast_mul _ _] at c1
  have c2 := valuation_unit_divisor o adjugate_times_eval d2
  rw [rank_mul, rank_mul, show int_matrix_to_rat_integer_matrix_properties (c • J (Fin G) ℤ) = c • int_matrix_to_rat_integer_matrix_properties (J (Fin G) ℤ) by ext; exact (Int.cast_mul _ _).trans (zsmul_eq_mul _ _).symm, rank_ones_matrix, ← f1] at c2
  have matrix_divisibility_implies_subspace_preservation := valuation_unit_divisor o adjugate_times_eval d3
  rw [rank_mul, rank_one_integer_matrix_properties] at matrix_divisibility_implies_subspace_preservation
  obtain ⟨y, z⟩ := deep o (mul_eq_one_comm.1 pair_four_eq_and) pair_three_eq_not h_mem_s (int_matrix_to_rat_is_integer r) (int_matrix_to_rat_is_integer r') (v1 _ ⟨real_combined_power_bound * degree_triple * square_cubic_bound, by ring⟩) (v2 _ ⟨n1 * degree_triple * square_cubic_bound, by ring⟩) c1 c2 matrix_divisibility_implies_subspace_preservation
  have := ((((val_zero_is_zero_valuation_transfer_and_valuation_properties.2 field_extension_rational_function_closure).mul o y).mul o (v3 _ ⟨n1 * real_combined_power_bound * square_cubic_bound, by ring⟩)).integer_iterate o (by omega)).add (existence_of_z_v_t_pi _ (int_matrix_to_rat_is_integer r) z)
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_cancel] at this
  rw [inv_eq_right_inv term_inv]
  simpa only [Matrix.mul_assoc] using this
end complex_torus_lattice.P.matrix_congruence_and_divisibility
