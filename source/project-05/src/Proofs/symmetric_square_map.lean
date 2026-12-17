import Proofs.kernel_determinant_symmetry
import Proofs.bilinear_form_isomorphism_scaling

namespace matrix_quadratic_forms

open bounded_height_framework.gaussian_theta_transformations Matrix

variable {g : ℕ}

noncomputable def symm_weighted_entry (Z : Matrix (Fin g) (Fin g) ℂ) (p : upper_triangle_indices g) : ℂ :=
  Z p.1.1 p.1.2 / if p.1.1 = p.1.2 then 2 else 1

noncomputable def symmetric_square_map (A : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (upper_triangle_indices g) (upper_triangle_indices g) ℂ :=
  of fun q p => symm_weighted_entry (A * symmetric_single_entry_matrix p * Aᵀ) q

private theorem symmetric_pair_matrix_is_symmetric (p : upper_triangle_indices g) : (symmetric_single_entry_matrix p).IsSymm := by
  simp [symmetric_single_entry_matrix, Matrix.IsSymm, add_comm]

private theorem symmetric_pair_orthogonality (p q : upper_triangle_indices g) :
    symm_weighted_entry (symmetric_single_entry_matrix p) q = if p = q then 1 else 0 := by
  obtain ⟨⟨i, j⟩, h : i ≤ j⟩ := p
  obtain ⟨⟨k, l⟩, h' : k ≤ l⟩ := q
  simp only [symm_weighted_entry, symmetric_single_entry_matrix, Matrix.add_apply, single_apply, Subtype.mk.injEq,
    Prod.mk.injEq]
  split_ifs <;> first | omega | norm_num

private theorem symmetric_matrix_decomposition_matrix_quadratic_forms {Z : Matrix (Fin g) (Fin g) ℂ} (h : Z.IsSymm) :
    ∑ p, symm_weighted_entry Z p • symmetric_single_entry_matrix p = Z := by
  have key : ∀ q : upper_triangle_indices g,
    (∑ p, symm_weighted_entry Z p • symmetric_single_entry_matrix p) q.1.1 q.1.2 = Z q.1.1 q.1.2 :=
    fun q => by
      have h0 : (if q.1.1 = q.1.2 then 2 else 1 : ℂ) ≠ 0 := by split_ifs <;> norm_num
      rw [← div_left_inj' h0, Matrix.sum_apply, Finset.sum_div]
      simp only [Matrix.smul_apply, smul_eq_mul, mul_div_assoc]
      change ∑ p, symm_weighted_entry Z p * symm_weighted_entry (symmetric_single_entry_matrix p) q = symm_weighted_entry Z
        q
      simp [symmetric_pair_orthogonality]
  ext i j
  rcases le_total i j with k | k
  · exact key ⟨(i, j), k⟩
  · rw [← h.apply i j, ← key ⟨(j, i), k⟩, Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ =>
      congrArg (symm_weighted_entry Z p * ·) ((symmetric_pair_matrix_is_symmetric p).apply j i)

private theorem symmetric_square_map_column_expansion (A : Matrix (Fin g) (Fin g) ℂ) (p : upper_triangle_indices g) :
    ∑ q, symmetric_square_map A q p • symmetric_single_entry_matrix q = A * symmetric_single_entry_matrix p * Aᵀ :=
  symmetric_matrix_decomposition_matrix_quadratic_forms (by simp [Matrix.IsSymm, (symmetric_pair_matrix_is_symmetric p).eq, Matrix.mul_assoc])

private theorem symmetric_square_map_multiplicative (A B : Matrix (Fin g) (Fin g) ℂ) :
    symmetric_square_map (A * B) = symmetric_square_map A * symmetric_square_map B := by
  ext q p
  have : A * B * symmetric_single_entry_matrix p * (A * B)ᵀ = A * (B * symmetric_single_entry_matrix p * Bᵀ) * Aᵀ := by
    simp [Matrix.mul_assoc]
  rw [symmetric_square_map, of_apply, this, ← symmetric_square_map_column_expansion, Matrix.mul_sum, Matrix.sum_mul,
    symm_weighted_entry,
    Matrix.sum_apply, Finset.sum_div, mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_div_assoc, mul_comm]
  rfl

private theorem symmetric_square_map_diagonal (d : Fin g → ℂ) :
    symmetric_square_map (diagonal d) = diagonal fun p => d p.1.1 * d p.1.2 := by
  ext q p
  have : symmetric_square_map (diagonal d) q p = d q.1.1 * d q.1.2 * symm_weighted_entry
    (symmetric_single_entry_matrix p) q := by
    simp only [symmetric_square_map, of_apply, symm_weighted_entry, diagonal_transpose, mul_diagonal,
      diagonal_mul]
    ring
  simp [this, symmetric_pair_orthogonality, diagonal_apply, eq_comm]

private theorem product_diagonal_symmetric_pair (d : Fin g → ℂ) :
    ∏ p : upper_triangle_indices g, d p.1.1 * d p.1.2 = (∏ i, d i) ^ (g + 1) := by
  have h (f : Fin g × Fin g → ℂ) :
    ∏ p : upper_triangle_indices g, f p.1 = ∏ i, ∏ j, if i ≤ j then f (i, j) else 1 := by
    rw [← Fintype.prod_prod_type' fun i j => if i ≤ j then f (i, j) else 1, ← Finset.prod_filter]
    exact (Finset.prod_subtype _ (by simp) f).symm
  rw [Finset.prod_mul_distrib, h fun p => d p.1, h fun p => d p.2,
    Finset.prod_comm (f := fun i j => ite (i ≤ j) (d j) 1), ← Finset.prod_mul_distrib,
      ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  have k (j : Fin g) :
    ((if i ≤ j then d i else 1) * if j ≤ i then d i else 1) = d i * if i = j then d i else 1 := by
    split_ifs <;> first | omega | simp
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun j _ => k j, Finset.prod_mul_distrib]
  simp [pow_succ]

theorem symmetric_square_map_determinant (A : Matrix (Fin g) (Fin g) ℂ) :
    (symmetric_square_map A).det = A.det ^ (g + 1) := by
  have hd (d : Fin g → ℂ) : (symmetric_square_map (diagonal d)).det = (diagonal d).det ^ (g + 1) := by
    rw [symmetric_square_map_diagonal, det_diagonal, det_diagonal, product_diagonal_symmetric_pair]
  have hm (A B : Matrix (Fin g) (Fin g) ℂ) :
      (symmetric_square_map (A * B)).det = (symmetric_square_map A).det * (symmetric_square_map B).det := by
    rw [symmetric_square_map_multiplicative, det_mul]
  refine diagonal_transvection_induction (fun A => (symmetric_square_map A).det = A.det ^ (g + 1)) A
    (fun d _ => hd d)
    (fun t => ?_) fun A B hA hB => by rw [hm, hA, hB, det_mul, mul_pow]
  obtain ⟨i, j, h, c⟩ := t
  have e : diagonal (Function.update 1 i 2) * transvection i j c =
      transvection i j c * transvection i j c * diagonal (Function.update 1 i 2) := by
    rw [transvection_mul_transvection_same _ _ h]
    ext k l
    simp only [diagonal_mul, mul_diagonal, transvection, Matrix.add_apply, Matrix.one_apply,
      single_apply,
      Function.update_apply, Pi.one_apply]
    split_ifs <;> first | omega | ring
  have h₁ := hm (transvection i j c) (transvection i j (-c))
  rw [transvection_mul_transvection_same _ _ h, add_neg_cancel, transvection_zero, ← diagonal_one,
    hd] at h₁
  have h₂ : (symmetric_square_map (transvection i j c)).det ≠ 0 :=
    left_ne_zero_of_mul (h₁.symm.trans_ne (by simp))
  have h₃ : (symmetric_square_map (diagonal (Function.update 1 i 2))).det ≠ 0 := by
    rw [hd, det_diagonal]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun k _ => by
      rw [Function.update_apply]; split_ifs <;> simp)
  have h₄ := congrArg (fun A => (symmetric_square_map A).det) e
  simp only [hm] at h₄
  rw [mul_comm, mul_left_inj' h₃, left_eq_mul₀ h₂] at h₄
  rw [TransvectionStruct.toMatrix_mk, h₄, det_transvection_of_ne _ _ h, one_pow]

theorem card_eq_triangular (g : ℕ) : Fintype.card (upper_triangle_indices g) = g * (g + 1) / 2 := by
  have h := product_diagonal_symmetric_pair (g := g) fun _ => 2
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← sq, ← pow_mul] at h
  have h' : 2 * Fintype.card (upper_triangle_indices g) = g * (g + 1) :=
    Nat.pow_right_injective le_rfl (by exact_mod_cast h)
  omega

private theorem quadratic_form_symmetric_pair (u : Fin g → ℂ) (p : upper_triangle_indices g) :
    u ⬝ᵥ symmetric_single_entry_matrix p *ᵥ u = 2 * (u p.1.1 * u p.1.2) := by
  simp only [symmetric_single_entry_matrix, add_mulVec, single_mulVec, dotProduct_add, one_mul]
  change u ⬝ᵥ Pi.single _ _ + u ⬝ᵥ Pi.single _ _ = _
  rw [dotProduct_single, dotProduct_single]
  ring

theorem bilinear_factorization_existence (A : Matrix (Fin g) (Fin g) ℂ) :
    ∃ B : Matrix (upper_triangle_indices g) (upper_triangle_indices g) ℂ,
    B.det = A.det ^ (g + 1) ∧ ∀ (u : Fin g → ℂ) (p : upper_triangle_indices g),
      (u ᵥ* A) p.1.1 * (u ᵥ* A) p.1.2 = ∑ q : upper_triangle_indices g, u q.1.1 * u q.1.2 * B q p := by
  refine ⟨_, symmetric_square_map_determinant A, fun u p => mul_left_cancel₀ two_ne_zero ?_⟩
  rw [← quadratic_form_symmetric_pair, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    mulVec_mulVec,
    ← symmetric_square_map_column_expansion, sum_mulVec, dotProduct_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mulVec, dotProduct_smul, quadratic_form_symmetric_pair, smul_eq_mul]
  ring

end matrix_quadratic_forms

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex bounded_height_framework.gaussian_theta_transformations

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : symmetry_data_matrix_quadratic_forms_3 ν} {κ : ℂ}
    {A : Matrix ν ν ℂ}

omit [DecidableEq ν] in
theorem theta_function_shift_identity_matrix_quadratic_forms_3 (h : Ω.IsSymm) (c a : phase_space_pair ν) (l : ν → ℤ) :
    complex_exponential_factor (symplectic_form_gaussian_sum_identities c a) * term Ω (a + c) l =
    complex_exponential_factor (embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a) *
      (complex_exponential_factor (2 * (shifted_polynomial_map c l ⬝ᵥ shifted_momentum Ω a)) * term Ω c l) := by
  have e₁ : shifted_polynomial_map (a + c) l = embed_real_to_complex_gaussian_sum_identities a.1 + shifted_polynomial_map c l :=
    funext fun i => by simp [shifted_polynomial_map, embed_real_to_complex_gaussian_sum_identities]; ring
  have e₂ : ∀ b : phase_space_pair ν,
    (fun i => 2 * (l i : ℂ) + b.1 i) = 2 • shifted_polynomial_map b l - embed_real_to_complex_gaussian_sum_identities b.1 := fun b =>
    funext fun i => by simp [shifted_polynomial_map, embed_real_to_complex_gaussian_sum_identities]; ring
  rw [term, term, e₂, e₂, e₁]
  simp only [← is_additive_to_multiplicative, symplectic_form_gaussian_sum_identities, shifted_momentum, ofReal_sub, ← complex_map_dot_product,
    Prod.fst_add, Prod.snd_add, complex_map_additive, mulVec_add,
    add_dotProduct, dotProduct_add, two_smul, sub_dotProduct,
      symmetric_bilinear_form_swap h (embed_real_to_complex_gaussian_sum_identities a.1) (shifted_polynomial_map c l),
    dotProduct_comm (embed_real_to_complex_gaussian_sum_identities c.2)]
  congr 1
  ring

theorem theta_series_derivative_positive_definite (h : (Ω.map im).PosDef) (c : phase_space_pair ν) (z : ν → ℂ) (j : ν) :
    HasDerivAt (fun s : ℂ => ∑' l,
      complex_exponential_factor (s * (2 * (shifted_polynomial_map c l ⬝ᵥ z))) * (shifted_polynomial_map c l j * term Ω c l))
      (Real.pi * I * ∑' l, 2 * (shifted_polynomial_map c l ⬝ᵥ z) * (shifted_polynomial_map c l j * term Ω c l)) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := term_decay_bound h c (Real.pi * (2 * ‖z‖) + 1)
  refine series_derivative_at_zero one_pos ((summable_exp_neg_abs_sum.mul_left K).mul_left
    (Real.exp ((Real.pi * (2 * ‖z‖) + 1) * ∑ i, |c.1 i|))) fun l s hs => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK Ω (fun _ _ => by
    simpa using hε.le) l) (Real.exp_pos _).le)
  have h1 (i) : ‖shifted_polynomial_map c l i‖ ≤ |c.1 i| + |(l i : ℝ)| :=
    (norm_add_le _ _).trans (by simp [add_comm])
  have h2 : ‖shifted_polynomial_map c l ⬝ᵥ z‖ ≤ ‖z‖ * ∑ i, (|c.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul (norm_le_pi_norm z i) (h1 i) (norm_nonneg _) (norm_nonneg _)
  have h3 := Finset.single_le_sum (f := fun i => |c.1 i| + |(l i : ℝ)|) (fun _ _ => by
    positivity) (Finset.mem_univ j)
  rw [norm_mul, norm_mul, ← mul_assoc (Real.exp _), ← Real.exp_add, complex_exp_norm_gaussian_sum_identities, ← mul_add,
    ← Finset.sum_add_distrib,
    add_mul, one_mul, Real.exp_add, ← mul_assoc (Real.exp _), mul_assoc Real.pi, ← mul_neg]
  gcongr
  · refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, norm_mul, mul_assoc, Complex.norm_two]
    exact (mul_le_of_le_one_left (by positivity) (mem_ball_zero_iff.1 hs).le).trans (by gcongr)
  · linarith [h1 j, Real.add_one_le_exp (∑ i, (|c.1 i| + |(l i : ℝ)|))]

theorem theta_series_real_derivative (h : valid_kahler_potential Ω) (c a : phase_space_pair ν) (j : ν) :
    HasDerivAt (fun t : ℝ => complex_exponential_factor (symplectic_form_gaussian_sum_identities c (t • a)) * gaussian_sum_kernel Ω (t • a + c) (some j))
      (a.1 j * gauss_sum_shifted Ω c + Real.pi * I * ∑' l,
        2 * (shifted_polynomial_map c l ⬝ᵥ shifted_momentum Ω a) * (shifted_polynomial_map c l j * term Ω c l)) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => complex_exponential_factor (s * s * (embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a))) 0
    0 := by
    simpa [complex_exponential_factor] using ((((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' 0)).mul_const
      (embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a)).const_mul
      (Real.pi * I)).cexp
  have h2 := ((((hasDerivAt_id' (0 : ℝ)).mul_const (a.1 j)).ofReal_comp).mul
    (theta_real_directional_derivative h c a)).add
    (HasDerivAt.comp_ofReal (z := 0) (h1.mul (theta_series_derivative_positive_definite h.2 c (shifted_momentum Ω a) j)))
  convert h2 using 1
  · funext t
    have h3 := ((summable_single_term_times_term h.2 (t • a + c) (some j)).of_norm.hasSum.sub
      ((summable_single_term_times_term h.2 (t • a + c) none).of_norm.hasSum.mul_left
        ((t * a.1 j : ℝ) : ℂ))).mul_left
        (complex_exponential_factor (symplectic_form_gaussian_sum_identities c (t • a)))
    rw [← series_expansion_identity, ← series_expansion_identity, theta_none_identity h.1] at h3
    rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply, gauss_kernel_twist, ofReal_one, one_mul,
      mul_left_comm, ← sub_eq_iff_eq_add',
      ← mul_sub, ← h3.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have h4 := theta_function_shift_identity_matrix_quadratic_forms_3 h.1 c (t • a) l
    simp only [bilinear_form_smul_gaussian_sum_identities, Prod.smul_fst, complex_map_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul,
      mul_left_comm 2 (t : ℂ), ← mul_assoc (t : ℂ) t] at h4
    simp only [Option.elim, shifted_polynomial_map, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, ofReal_add]
    linear_combination ((l j : ℂ) + c.1 j) * h4
  · simp [complex_exponential_factor, gauss_kernel_twist, symplectic_form_gaussian_sum_identities]

theorem symmetry_data_matrix_quadratic_forms_3.scaled_congruence_condition.theta_transformation_law_matrix_quadratic_forms (h : T.scaled_congruence_condition Ω W κ) (sym_implies : valid_kahler_potential Ω)
    (hW : valid_kahler_potential W)
    (hA : ∀ a, shifted_momentum W (T.map a) = A *ᵥ shifted_momentum Ω a) (c : phase_space_pair ν) (j : ν) :
      gaussian_sum_kernel Ω c (some j) =
      κ * complex_exponential_factor (symplectic_form_gaussian_sum_identities (scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) (T.map c)) * ∑ i,
        gaussian_sum_kernel W (T.map c + scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) (some i) * A i j := by
  obtain ⟨P, hP⟩ := sym_implies.hermitian_positive_definite_diagonalization
  obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
  have h1 := theta_real_directional_derivative sym_implies c a
  simp only [h.bilinear_form_scaling_under_isomorphism c, map_smul] at h1
  have h2 := h1.unique ((theta_real_directional_derivative hW (T.map c + scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index)
    (T.map a)).const_mul _)
  rw [hA, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h2
  simp [h2, dotProduct]

theorem symmetry_data_matrix_quadratic_forms_3.scaled_congruence_condition.theta_sum_decomposition_matrix_quadratic_forms (h : T.scaled_congruence_condition Ω W κ) (sym_implies : valid_kahler_potential Ω)
    (hW : valid_kahler_potential W)
    (hA : ∀ a, shifted_momentum W (T.map a) = A *ᵥ shifted_momentum Ω a) (j k : ν) :
      ∃ δ, ∀ c d, d = T.map c + scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index →
      ∑' l, shifted_polynomial_map c l j * shifted_polynomial_map c l k * term Ω c l = κ * complex_exponential_factor
        (symplectic_form_gaussian_sum_identities (scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) (T.map c)) *
        (gauss_sum_shifted W d * δ + ∑' l, (shifted_polynomial_map d l ᵥ* A) j * (shifted_polynomial_map d l ᵥ* A) k * term W d l) := by
  obtain ⟨P, hP⟩ := sym_implies.hermitian_positive_definite_diagonalization
  obtain ⟨a, ha⟩ := P.surjective (Pi.single k 1)
  refine ⟨(∑ i, (T.map a).1 i * A i j - a.1 j) / (2 * Real.pi * I), fun c d hd => ?_⟩
  have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (theta_series_real_derivative hW d (T.map a) i).mul_const (A i j)).const_mul
      (κ * complex_exponential_factor (symplectic_form_gaussian_sum_identities (scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) (T.map c)))
  have h2 := (theta_series_real_derivative sym_implies c a j).unique (h1.congr_of_eventuallyEq (.of_forall fun t => by
    simp only [h.theta_transformation_law_matrix_quadratic_forms sym_implies hW hA, hd, map_add, map_smul, ← T.sym_map c,
      bilinear_add_left_gaussian_sum_identities, bilinear_add_right_gaussian_sum_identities,
      ofReal_add, is_additive_to_multiplicative, add_assoc, mul_assoc, ← Finset.mul_sum]
    ring))
  have h3 (i) : Summable fun l => (shifted_polynomial_map d l ᵥ* A) k * (shifted_polynomial_map d l i * term W d l) * A i j := by
    simp only [vecMul, dotProduct, Finset.sum_mul]
    exact summable_sum fun m _ =>
      (((summable_product_times_term hW.2 d [m, i]).of_norm.mul_left (A m k)).mul_right
      (A i j)).congr fun l => by simp only [List.map, List.prod_cons, List.prod_nil]; ring
  have h4 : ∑' l, (shifted_polynomial_map d l ᵥ* A) j * (shifted_polynomial_map d l ᵥ* A) k * term W d l =
      ∑ i, (∑' l, (shifted_polynomial_map d l ᵥ* A) k * (shifted_polynomial_map d l i * term W d l)) * A i j := by
    simp only [← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun i _ => h3 i]
    refine tsum_congr fun l => ?_
    rw [vecMul, dotProduct, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h5 : ∑' l, shifted_polynomial_map c l j * shifted_polynomial_map c l k * term Ω c l = ∑' l,
    shifted_polynomial_map c l k * (shifted_polynomial_map c l j * term Ω c l) :=
    tsum_congr fun l => by ring
  have reduction_coordinate_height_dichotomy : ∑ i, (T.map a).1 i * (gauss_sum_shifted W d * A i j) = gauss_sum_shifted W d * ∑ i,
    (T.map a).1 i * A i j := by
    simp only [Finset.mul_sum, mul_left_comm]
  simp only [hA, ← hP, ha, dotProduct_mulVec, dotProduct_single_one, mul_assoc, tsum_mul_left,
    add_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, h.2.2 c, gauss_kernel_twist, ofReal_one, one_mul, ← hd,
      reduction_coordinate_height_dichotomy] at h2
  have h7 := two_pi_I_ne_zero
  rw [h4, h5, ← mul_right_inj' h7, ← mul_div_assoc, mul_left_comm, mul_add, mul_div_cancel₀ _ h7]
  linear_combination h2

end

variable {g : ℕ} {Ω W : Matrix (Fin g) (Fin g) ℂ} {T : symmetry_data_matrix_quadratic_forms_3 (Fin g)} {κ : ℂ}

theorem symmetry_data_matrix_quadratic_forms_3.scaled_congruence_condition.existence_of_transform_matrix_matrix_quadratic_forms (h : T.scaled_congruence_condition Ω W κ) (sym_implies : valid_kahler_potential Ω)
    (hW : valid_kahler_potential W) :
    ∃ B : Matrix (Option (upper_triangle_indices g)) (Option (upper_triangle_indices g)) ℂ,
      B.det ^ 4 = κ ^ (8 * (g + 1)) ∧ ∀ c,
      kernel_function_matrix_quadratic_forms Ω c = (κ * complex_exponential_factor (symplectic_form_gaussian_sum_identities (scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) (T.map c))) • kernel_function_matrix_quadratic_forms W
        (T.map c + scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  obtain ⟨B, hB, hq⟩ := bilinear_factorization_existence A
  choose δ hδ using h.theta_sum_decomposition_matrix_quadratic_forms sym_implies hW hper
  refine ⟨of fun q p => q.elim (p.elim 1 fun p => δ p.1.1 p.1.2) fun q => p.elim 0 (B q), ?_,
    fun c => funext fun p => ?_⟩
  · rw [pow_mul, ← hA, pow_right_comm, ← hB, ← det_reindex_self (Equiv.optionEquivSumPUnit.{0} _)]
    congr 1
    convert det_fromBlocks_zero₁₂ B (of fun (_ : PUnit.{1}) p => δ p.1.1 p.1.2) 1 using 2
    · ext (i | i) (j | j) <;> simp
    · simp
  cases p with
  | none =>
    simp [vecMul, dotProduct, Fintype.sum_option, kernel_none_symm sym_implies.1, kernel_none_symm hW.1, h.2.2 c,
      gauss_kernel_twist, mul_assoc]
  | some p =>
    rw [kernel_series_expansion, Pi.smul_apply, vecMul, dotProduct, Fintype.sum_option, kernel_none_symm hW.1]
    refine (hδ _ _ c _ rfl).trans (congrArg₂ (· * ·) rfl (congrArg₂ (· + ·) rfl ?_))
    simp only [kernel_series_expansion, hq, Option.elim, of_apply, ← tsum_mul_right, Finset.sum_mul]
    rw [← Summable.tsum_finsetSum fun q _ => ?_]
    · exact tsum_congr fun l => Finset.sum_congr rfl fun q _ => mul_right_comm _ _ _
    · simpa using (summable_product_times_term hW.2 _ [q.1.1, q.1.2]).of_norm.mul_right (B q p)

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex bounded_height_framework.gaussian_theta_transformations

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem symmetry_data_matrix_quadratic_forms_3.phase_shift_existence (T : symmetry_data_matrix_quadratic_forms_3 (Fin g)) : ∃ γ : phase_map_structure_matrix_quadratic_forms_3 (Fin g),
    (∀ a, γ.map a = T.map a + scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) ∧ ∀ a,
      γ.phase a = complex_exponential_factor (symplectic_form_gaussian_sum_identities (scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) (T.map a)) := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (scaled_lattice_vector_matrix_quadratic_forms_3 n l) = scaled_lattice_vector_matrix_quadratic_forms_3 n l' := fun n l =>
    (T.h_energy_surjective l).imp fun l' e => by rw [scaled_lattice_vector_matrix_quadratic_forms_3, scaled_lattice_vector_matrix_quadratic_forms_3, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index)),
    fun a => complex_exponential_factor (symplectic_form_gaussian_sum_identities (scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) (T.map a)), fun n a a' => ?_, ⟨T.pair_to_index, by
      simp⟩,
    fun a => norm_eq_one_matrix_quadratic_forms _, fun M l _ => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · simp only [congruent_mod_lattice_matrix_quadratic_forms_3, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.sym_inv_x l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, scaled_lattice_vector_matrix_quadratic_forms_3, scaled_lattice_vector_matrix_quadratic_forms_3, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, scaled_lattice_vector_matrix_quadratic_forms_3, scaled_lattice_vector_matrix_quadratic_forms_3, bilinear_smul_left, bilinear_smul_right,
      bilinear_on_lattice_components, complex_exponential_factor, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.pair_to_index.1 ⬝ᵥ l'.2 - T.pair_to_index.2 ⬝ᵥ l'.1)]
    generalize T.pair_to_index.1 ⬝ᵥ l'.2 - T.pair_to_index.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring

theorem injectivity_of_b_invariant {b b' : pair_of_fin_functions (Fin g) M}
    (h : congruent_mod_lattice_matrix_quadratic_forms_3 1 (scale_lattice_point b) (scale_lattice_point b')) : b = b' := by
  obtain ⟨l, hl⟩ := h
  have key (u v : Fin M) (k : ℤ) (e : (u : ℝ) / M - (v : ℝ) / M = k) : u = v := by
    have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 u.pos.ne'
    rw [← sub_div, div_eq_iff M0] at e
    have e' : ((u : ℕ) : ℤ) - (v : ℕ) = k * M := by exact_mod_cast e
    have := Int.eq_zero_of_abs_lt_dvd (Dvd.intro_left k e'.symm) (abs_lt.2 (by omega))
    omega
  exact Prod.ext (funext fun i => key _ _ (l.1 i) (by
    simpa [scale_lattice_point, scaled_lattice_vector_matrix_quadratic_forms_3, cast_integer_to_real_pair] using congrFun (congrArg Prod.fst hl) i))
    (funext fun i => key _ _ (l.2 i) (by
      simpa [scale_lattice_point, scaled_lattice_vector_matrix_quadratic_forms_3, cast_integer_to_real_pair] using congrFun (congrArg Prod.snd hl) i))

theorem root_of_unity_condition_matrix_quadratic_forms (hM : M ≠ 0) (b : pair_of_fin_functions (Fin g) M) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    complex_exponential_factor ((l.1 ⬝ᵥ l.2 : ℤ) + symplectic_form_gaussian_sum_identities (scale_lattice_point b) (cast_integer_to_real_pair l)) ^ (2 * M) =
      1 := by
  have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [canonical_rep_formula, bilinear_smul_left,
    bilinear_on_lattice_components]
  generalize (pair_nat_to_int_cast b).1 ⬝ᵥ l.2 - (pair_nat_to_int_cast b).2 ⬝ᵥ l.1 = k
  generalize l.1 ⬝ᵥ l.2 = m
  rw [complex_exponential_factor, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (M * m + k)]
  congr 1
  push_cast
  field_simp

theorem symmetry_data_matrix_quadratic_forms_3.even_M_section_existence (T : symmetry_data_matrix_quadratic_forms_3 (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : symmetry_data_matrix_quadratic_forms_4 g M, ∀ Ω W κ, valid_kahler_potential Ω → valid_kahler_potential W → T.scaled_congruence_condition Ω W κ →
      s.perm_preserves_agreement_sets Ω W := by
  obtain ⟨γ, hγ, hφ⟩ := T.phase_shift_existence
  have h₁ (b : pair_of_fin_functions (Fin g) M) :
    ∃ (b' : pair_of_fin_functions (Fin g) M) (l : _),
    γ.map (scale_lattice_point b) = scale_lattice_point b' + cast_integer_to_real_pair l := by
    obtain ⟨b', l, e⟩ :=
      (((γ.congruence_iff_mapped M _ _).2 (of_divisor hM dvd_rfl b)).trans
      (γ.map_zero.equiv_rel_even_doubling h₂ hM)).congruence_map_shift hM
    exact ⟨b', l, by simpa [scaled_lattice_vector_matrix_quadratic_forms_3, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₁
  have h₃ (b) : congruent_mod_lattice_matrix_quadratic_forms_3 1 (γ.map (scale_lattice_point b)) (scale_lattice_point (σ b)) :=
    ⟨l b, by simp [hσ, scaled_lattice_vector_matrix_quadratic_forms_3]⟩
  have h₄ (b : pair_of_fin_functions (Fin g) M) : phase_root_of_unity b ≠ 0 := complex_exp_never_zero _
  refine ⟨⟨σ, fun b => phase_root_of_unity b * γ.phase (scale_lattice_point b) * complex_exponential_factor
    (((l b).1 ⬝ᵥ (l b).2 : ℤ) + symplectic_form_gaussian_sum_identities (scale_lattice_point (σ b)) (cast_integer_to_real_pair (l b))) /
    phase_root_of_unity (σ b), fun b => ?_, fun b => ?_, fun χ hχ q hq => ?_⟩, fun Ω W κ sym_implies hW h => ?_⟩
  · obtain ⟨b', e⟩ :=
      γ.even_congruence_lattice_image hM h₂ (of_divisor hM dvd_rfl b)
    exact ⟨b', injectivity_of_b_invariant ((h₃ b').symm.trans e)⟩
  · have k (b : pair_of_fin_functions (Fin g) M) : phase_root_of_unity b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, phase_is_root_of_unity, one_pow]
    have k' : γ.phase (scale_lattice_point b) ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 4 * M * M by
        ring, pow_mul, canonical_rep_formula, ← scaled_lattice_vector_matrix_quadratic_forms_3, γ.root_of_unity_inner_product M _ h₂,
          one_pow]
    rw [div_pow, mul_pow, mul_pow, k, k, k', show 4 * M ^ 2 = 2 * M * (2 * M) by
      ring, pow_mul, root_of_unity_condition_matrix_quadratic_forms hM]
    simp
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc⟩ :=
      hχ q ((γ.congruence_iff_mapped 4 _ _).1 (hq.trans (γ.map_zero.equiv_rel_even_doubling (by decide) four_ne_zero).symm))
    exact ⟨c, ((h₃ _).symm.congruence_divisibility_trans two_ne_zero (one_dvd 2)).trans ((γ.congruence_iff_mapped 2 _ _).2 hc)⟩
  obtain ⟨B, hB, hj⟩ := h.existence_of_transform_matrix_matrix_quadratic_forms sym_implies hW
  refine ⟨κ, h.1, funext fun b => ?_, funext fun f => ?_⟩
  · have := h₄ (σ b)
    rw [Pi.smul_apply, symmetry_data_matrix_quadratic_forms_4.null, auxiliary_function_symm sym_implies.1,
      auxiliary_function_symm hW.1,
      h.2.2, gauss_kernel_twist, ofReal_one, one_mul, ← hφ, ← hγ, hσ, ← kernel_none_symm hW.1,
        kernel_shift_identity, kernel_none_symm hW.1,
      smul_eq_mul]
    field_simp
  · have e : (of fun i j => kernel_function_matrix_quadratic_forms Ω (scale_lattice_point (f i)) j) = of (fun i j =>
      (κ * (γ.phase (scale_lattice_point (f i)) *
        complex_exponential_factor (((l (f i)).1 ⬝ᵥ (l (f i)).2 : ℤ) + symplectic_form_gaussian_sum_identities (scale_lattice_point (σ (f i)))
          (cast_integer_to_real_pair (l (f i)))))) *
          ((of fun i j => kernel_function_matrix_quadratic_forms W (scale_lattice_point (σ (f i))) j) * B) i j) := by
      ext i j
      simp only [of_apply, hj, ← hφ, ← hγ, hσ, Pi.smul_apply, vecMul, dotProduct, mul_apply,
        kernel_shift_identity,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    have k : ∏ i, phase_root_of_unity (σ (f i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h₄ _
    rw [Pi.smul_apply, symmetry_data_matrix_quadratic_forms_4.submodule_x, frame_product_decomposition sym_implies, frame_product_decomposition hW, kernel_determinant, e,
      det_mul_column,
      det_mul, kernel_determinant, smul_eq_mul]
    simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ,
      Fintype.card_option, card_eq_triangular, Function.comp_apply, dimension_formula_g]
    rw [← mul_assoc (_ / _), div_mul_cancel₀ _ k, ← mul_assoc, ← mul_assoc, mul_pow _ B.det, hB]
    ring

theorem symmetry_data_matrix_quadratic_forms_4.exists_special_relation :
    ∃ s : symmetry_data_matrix_quadratic_forms_4 g M, s.bidirectional_relation ∧ ∀ Ω, s.null Ω = theta_series_zero_linear_term M Ω ∧
    s.submodule_x Ω = fun f => determinant_via_basis M Ω f ^ 4 := by
  let s : symmetry_data_matrix_quadratic_forms_4 g M :=
    ⟨id, fun _ => 1, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩
  have h (Ω) : s.null Ω = theta_series_zero_linear_term M Ω ∧ s.submodule_x Ω = fun f => determinant_via_basis M Ω f ^ 4 :=
    ⟨funext fun b => one_mul _, funext fun f => by simp [symmetry_data_matrix_quadratic_forms_4.submodule_x, s]⟩
  have k (Ω) : s.perm_preserves_agreement_sets Ω Ω := ⟨1, one_ne_zero, by simp [h], by simp [h]⟩
  exact ⟨s, ⟨fun Ω sym_implies => ⟨Ω, sym_implies, k Ω⟩, fun Ω sym_implies => ⟨Ω, sym_implies, k Ω⟩⟩, h⟩

theorem symmetry_data_matrix_quadratic_forms_4.special_relation_composition (r s : symmetry_data_matrix_quadratic_forms_4 g M) :
    ∃ u : symmetry_data_matrix_quadratic_forms_4 g M, ∀ Ω W Z, r.perm_preserves_agreement_sets Ω W → s.perm_preserves_agreement_sets W Z → u.perm_preserves_agreement_sets Ω Z := by
  refine ⟨⟨s.map ∘ r.map, fun b => r.phase b * s.phase (r.map b), s.surjective.comp r.surjective,
    fun b => by rw [mul_pow, r.root_of_unity_inner_product, s.root_of_unity_inner_product,
      one_mul], fun χ h => s.symmetric_approximation_existence _ (r.symmetric_approximation_existence χ h)⟩, ?_⟩
  rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
  refine ⟨c * d, mul_ne_zero c0 d0, funext fun b => ?_, funext fun f => ?_⟩
  · simp only [h₁, Pi.smul_apply, symmetry_data_matrix_quadratic_forms_4.null, k₁, smul_eq_mul, Function.comp_apply]
    ring
  · have k := congrFun k₂ (r.map ∘ f)
    rw [congrFun h₂ f]
    simp only [Pi.smul_apply, symmetry_data_matrix_quadratic_forms_4.submodule_x, smul_eq_mul, Function.comp_apply, mul_pow,
      Finset.prod_mul_distrib,
      Function.comp_assoc] at k ⊢
    rw [k]
    ring

theorem matrix_reduction_step.relation_factorization {W : Matrix (Fin g) (Fin g) ℂ} (s : matrix_reduction_step Ω W) :
    ∃ (T : symmetry_data_matrix_quadratic_forms_3 (Fin g)) (f : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ), f Ω = W ∧
      ∀ Z, valid_kahler_potential Z → valid_kahler_potential (f Z) ∧ (∃ Y, valid_kahler_potential Y ∧ f Y = Z) ∧ ∃ κ,
        T.scaled_congruence_condition Z (f Z) κ := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := exists_tame_bound_symm_shift hS
    exact ⟨T, fun Z => Z + S.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨add_symm_integer_preserves_positive_definite k hS, exists_positive_definite_decomposition_symm k hS, _, hT Z k⟩⟩
  | rotate U hU =>
    obtain ⟨T, hT⟩ := exists_tame_bound_unimodular_congruence hU
    exact ⟨T, fun Z => (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨conjugate_unimodular_preserves_positive_definite k hU, exists_positive_definite_decomposition_congruence k hU, _, hT Z k⟩⟩
  | invert i =>
    exact ⟨_, matrix_invert_step i, rfl, fun Z k =>
      ⟨minor_preserves_positive_definite k i, minor_surjective_on_positive_definite k i, _, minor_modular_transform k i⟩⟩

theorem even_M_section_existence (hM : M ≠ 0) (h₂ : Even M) (h : valid_kahler_potential Ω)
    {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen matrix_reduction_step Ω W) : ∃ s : symmetry_data_matrix_quadratic_forms_4 g M, s.bidirectional_relation ∧ s.perm_preserves_agreement_sets Ω W := by
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := symmetry_data_matrix_quadratic_forms_4.exists_special_relation (g := g) (M := M)
    exact ⟨s, hs, 1, one_ne_zero, by simp [k], by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.relation_factorization
    obtain ⟨s, hs⟩ := T.even_M_section_existence hM h₂
    have k (Z) (morphism_evaluation_at_points : valid_kahler_potential Z) : s.perm_preserves_agreement_sets Z (f Z) :=
      (hf Z morphism_evaluation_at_points).2.2.elim fun κ => hs _ _ κ morphism_evaluation_at_points (hf Z morphism_evaluation_at_points).1
    obtain ⟨u, hu⟩ := r.special_relation_composition s
    refine ⟨u, ⟨fun X hX => ?_, fun Z morphism_evaluation_at_points => ?_⟩, hu _ _ _ r₂ (k _ (nondegeneracy_preserved_by_transitive_closure c h))⟩
    · obtain ⟨Y, hY, e⟩ := r₁.1 X hX
      exact ⟨_, (hf Y hY).1, hu _ _ _ e (k Y hY)⟩
    · obtain ⟨Y, hY, rfl⟩ := (hf Z morphism_evaluation_at_points).2.1
      obtain ⟨X, hX, e⟩ := r₁.2 Y hY
      exact ⟨X, hX, hu _ _ _ e (k Y hY)⟩

end matrix_quadratic_forms

end
